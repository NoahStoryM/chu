#lang racket/base

(require racket/list
         racket/match
         racket/set
         racket/string
         "ast.rkt"
         "types.rkt")

(provide check-module
         (struct-out checked-module))

(struct checked-module (definitions results) #:transparent)

(define fixed-slot-primitives '(alloc free put take swap))

(define primitive-types
  (hasheq 'alloc (normalize-scheme #'(∀ (t) (⊸ (Dest t))))
          'put   (normalize-scheme #'(∀ (t) (⊸ (Dest t) t (Box t))))
          'swap  (normalize-scheme #'(∀ (t) (⊸ (Box t) t (⊗ (Box t) t))))
          'take  (normalize-scheme #'(∀ (t) (⊸ (Box t) (⊗ (Dest t) t))))
          'free  (normalize-scheme #'(∀ (t) (⊸ (Dest t) 1)))
          'peek  (normalize-scheme #'(⊸ (Box i32) (⊗ (Box i32) i32)))
          '+     (normalize-scheme #'(⊸ i32 i32 i32))
          '-     (normalize-scheme #'(⊸ i32 i32 i32))
          '<     (normalize-scheme #'(⊸ i32 i32 i32))))

(define (check-module definitions)
  (define schemes
    (for/fold ([schemes primitive-types]) ([def (in-list definitions)])
      (define name (definition-name def))
      (when (hash-has-key? primitive-types name)
        (raise-syntax-error 'chu "cannot redefine a primitive" (definition-source def)))
      (hash-set schemes name (definition-scheme def))))
  (define results (make-hasheq))
  (for ([def (in-list definitions)])
    (check-types def schemes results)
    (check-linearity def results))
  (checked-module definitions results))

(define (check-types def schemes results)
  (match-define (definition name params scheme body _) def)
  (define-values (type-names arrow) (scheme-parts scheme))
  (define rigid-types (for/hasheq ([name (in-list type-names)])
                        (values name (rigid name))))
  (define links (make-hasheq))
  (define expressions '())
  (define instances '())

  (define (walk type)
    (define next (hash-ref links type #f))
    (if next (walk next) type))

  (define (resolve type)
    (match (walk type)
      [`(,constructor ,elements ...) `(,constructor ,@(map resolve elements))]
      [resolved resolved]))

  (define (show-type type)
    (match type
      [(? unknown?) '?]
      [(rigid name) name]
      [`(,constructor ,elements ...) `(,constructor ,@(map show-type elements))]
      [_ type]))

  (define (occurs? variable type)
    (match (walk type)
      [`(,_ ,elements ...) (ormap (lambda (element) (occurs? variable element)) elements)]
      [resolved (eq? variable resolved)]))

  (define (unify! expected actual source context)
    (define (bind! variable type)
      (when (occurs? variable type)
        (raise-syntax-error 'chu
                            (format "~a: infinite type (occurs check failed in ~s)"
                                    context (show-type (resolve type)))
                            source))
      (hash-set! links variable type))
    (let unify ([left (walk expected)] [right (walk actual)])
      (match* (left right)
        [(_ _) #:when (eq? left right) (void)]
        [((? unknown? variable) _) (bind! variable right)]
        [(_ (? unknown? variable)) (bind! variable left)]
        [(`(,constructor ,left-elements ...) `(,other ,right-elements ...))
         #:when (and (eq? constructor other) (= (length left-elements) (length right-elements)))
         (for ([left (in-list left-elements)] [right (in-list right-elements)])
           (unify (walk left) (walk right)))]
        [(_ _)
         (raise-syntax-error
          'chu
          (format "~a: expected ~s, got ~s"
                  context (show-type (resolve expected)) (show-type (resolve actual)))
          source)])))

  (define (unify-results! expected actual source context)
    (unless (= (length expected) (length actual))
      (raise-syntax-error 'chu
                          (format "~a: expected ~a value(s), got ~a"
                                  context (length expected) (length actual))
                          source))
    (for ([want (in-list expected)] [got (in-list actual)])
      (unify! want got source context)))

  (define (call-signature name source)
    (define scheme
      (hash-ref schemes name
                (lambda ()
                  (raise-syntax-error 'chu (format "unknown function: ~a" name) source))))
    (instantiate-signature
     scheme
     (lambda ()
       (define variable (unknown))
       (set! instances (cons (list name source variable) instances))
       variable)))

  (define (check-fixed-slot! callee payload source)
    (define type (resolve payload))
    (unless (and (word-type? type) (fixed-slot-layout? type))
      (raise-syntax-error 'chu
                          (format "~a: requires a Word payload with a known 4-byte fixed-slot layout, got ~s"
                                  callee (show-type type))
                          source)))

  (define (infer expr env)
    (match-define (expression form source) expr)
    (define (infer-single arg context)
      (match (infer arg env)
        [(list type) type]
        [types (raise-syntax-error 'chu
                                  (format "~a: expected 1 value, got ~a" context (length types))
                                  (expression-source arg))]))
    (define types
      (match form
        [`(const ,_) '(i32)]
        [`(var ,binder) (list (hash-ref env binder))]
        [`(call ,name ,args)
         (define-values (inputs outputs) (signature-parts (call-signature name source)))
         (unless (= (length inputs) (length args))
           (raise-syntax-error 'chu
                               (format "~a: expected ~a argument(s), got ~a"
                                       name (length inputs) (length args))
                               source))
         (for ([arg (in-list args)] [want (in-list inputs)] [index (in-naturals 1)])
           (define context (format "~a argument ~a" name index))
           (unify! want (infer-single arg context) (expression-source arg) context)
           (when (and (= index 1) (memq name fixed-slot-primitives))
             (match-define `(,_ ,payload) want)
             (check-fixed-slot! name payload source)))
         outputs]
        [`(tensor ,args)
         (for/list ([arg (in-list args)]) (infer-single arg "tensor component"))]
        [`(ann ,value ,type)
         (define annotated (substitute-type type rigid-types))
         (unify! annotated (infer-single value "ann") source "ann")
         (list annotated)]
        [`(if ,test ,yes ,no)
         (unify! 'i32 (infer-single test "if condition") (expression-source test) "if condition")
         (define expected (infer yes env))
         (unify-results! expected (infer no env) source "if branch result")
         expected]
        [`(let ,bindings ,rhs ,body)
         (define values (infer rhs env))
         (unless (= (length bindings) (length values))
           (raise-syntax-error 'chu
                               (format "let pattern: expected ~a value(s), got ~a"
                                       (length bindings) (length values))
                               source))
         (infer body
                (for/fold ([env env]) ([binder (in-list bindings)] [type (in-list values)])
                  (hash-set env binder type)))]))
    (hash-set! results expr types)
    (set! expressions (cons expr expressions))
    types)

  (define-values (inputs outputs) (signature-parts (substitute-type arrow rigid-types)))
  (define env (for/hasheq ([param (in-list params)] [type (in-list inputs)])
                (values param type)))
  (unify-results! outputs (infer body env) (expression-source body)
                  (format "~a return" name))
  ;; A variable can be inferred through a handle without ever appearing by value.
  ;; Check the original instantiations after unification has resolved their links.
  (for ([instance (in-list instances)])
    (match-define (list callee source variable) instance)
    (cond
      [(memq callee fixed-slot-primitives) (check-fixed-slot! callee variable source)]
      [else
       (define type (resolve variable))
       (unless (word-type? type)
         (raise-syntax-error 'chu
                             (format "~a: type parameter requires a Word, got ~s" callee (show-type type))
                             source))]))
  (define (unresolved? type)
    (match type
      [(? unknown?) #t]
      [`(,_ ,elements ...) (ormap unresolved? elements)]
      [_ #f]))
  ;; Check producers before expressions that consume or forward their results.
  (for ([expr (in-list (reverse expressions))])
    (define types (map resolve (hash-ref results expr)))
    (when (ormap unresolved? types)
      (define message
        (match (expression-form expr)
          [`(call alloc ())
           "alloc: cannot infer the element type for a 4-byte fixed slot; use (ann (alloc) (Dest T))"]
          [`(call ,name ,_) (format "~a: cannot infer the result type" name)]
          [_ "cannot infer the expression type"]))
      (raise-syntax-error 'chu message (expression-source expr)))
    (hash-set! results expr types)))

(define (check-linearity def results)
  (define (available-add available binders types)
    (for/fold ([available available])
              ([binder (in-list binders)] [type (in-list types)] #:unless (copyable-type? type))
      (set-add available binder)))

  (define (show-bindings binders)
    (define names (sort (map binding-name (set->list binders)) symbol<?))
    (if (null? names) "(none)" (string-join (map symbol->string names) ", ")))

  (define (check-exit available binders)
    (for ([binder (in-list binders)] #:when (set-member? available binder))
      (raise-syntax-error 'chu
                          (format "unused linear binding: ~a" (binding-name binder))
                          (binding-source binder))))

  (define (use expr available)
    (match-define (expression form source) expr)
    (match form
      [`(const ,_) available]
      [`(var ,binder)
       (cond
         [(copyable-type? (car (hash-ref results expr))) available]
         [(set-member? available binder) (set-remove available binder)]
         [else
          (raise-syntax-error 'chu
                              (format "linear binding already consumed: ~a" (binding-name binder))
                              source)])]
      [`(ann ,value ,_) (use value available)]
      [(or `(call ,_ ,args) `(tensor ,args))
       (for/fold ([available available]) ([arg (in-list args)])
         (use arg available))]
      [`(if ,test ,yes ,no)
       (define after-test (use test available))
       (define after-yes (use yes after-test))
       (define after-no (use no after-test))
       (unless (set=? after-yes after-no)
         (raise-syntax-error
          'chu
          (format "if branches consume different linear bindings; then only: ~a; else only: ~a"
                  (show-bindings (set-subtract after-no after-yes))
                  (show-bindings (set-subtract after-yes after-no)))
          source))
       after-yes]
      [`(let ,binders ,rhs ,body)
       (define after-rhs (use rhs available))
       (define after-body
         (use body (available-add after-rhs binders (hash-ref results rhs))))
       (check-exit after-body binders)
       after-body]))

  (match-define (definition _ params scheme body _) def)
  (define-values (_names arrow) (scheme-parts scheme))
  (define-values (inputs _) (signature-parts arrow))
  (check-exit (use body (available-add (seteq) params inputs)) params))
