#lang racket/base

(require racket/list
         racket/match
         racket/set
         racket/string
         "ast.rkt"
         "structs.rkt"
         "types.rkt")

(provide check-module
         (struct-out checked-module))

(struct checked-module (definitions operations match-variants results) #:transparent)

(define fixed-slot-primitives '(put take swap))

(define primitive-types
  (hasheq 'ebox  (normalize-scheme #'(∀ (t) (⊸ (EBox t))))
          'debox (normalize-scheme #'(∀ (t) (⊸ (EBox t) 1)))
          'put   (normalize-scheme #'(∀ (t) (⊸ (EBox t) t (Box t))))
          'take  (normalize-scheme #'(∀ (t) (⊸ (Box t) (⊗ (EBox t) t))))
          'swap  (normalize-scheme #'(∀ (t) (⊸ (Box t) t (⊗ (Box t) t))))
          'peek  (normalize-scheme #'(∀ ([t : Copy]) (⊸ (Box t) (⊗ (Box t) t))))
          '+     (normalize-scheme #'(⊸ i32 i32 i32))
          '-     (normalize-scheme #'(⊸ i32 i32 i32))
          '<     (normalize-scheme #'(⊸ i32 i32 i32))))

(define (check-module parsed)
  (match-define (program definitions operations match-variants) parsed)
  (define builtin-schemes
    (for/fold ([schemes primitive-types]) ([(name op) (in-hash operations)])
      (hash-set schemes name (nominal-operation-scheme op))))
  (define schemes
    (for/fold ([schemes builtin-schemes]) ([def (in-list definitions)])
      (define name (definition-name def))
      (when (hash-has-key? primitive-types name)
        (raise-syntax-error 'chu "cannot redefine a primitive" (definition-source def)))
      (hash-set schemes name (definition-scheme def))))
  (define results (make-hasheq))
  (for ([def (in-list definitions)])
    (define inputs (check-types def schemes operations match-variants results))
    (check-linearity def inputs match-variants results))
  (checked-module definitions operations match-variants results))

(define (check-types def schemes operations match-variants results)
  (match-define (definition name params scheme body _) def)
  (define-values (type-bindings arrow) (scheme-parts scheme))
  (define rigid-types (for/hasheq ([binding (in-list type-bindings)])
                        (match-define `(,name : ,kind) binding)
                        (values name (rigid name kind))))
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

  (define (occurs? variable type)
    (match (walk type)
      [`(,_ ,elements ...) (ormap (λ (element) (occurs? variable element)) elements)]
      [resolved (eq? variable resolved)]))

  (define (unify! expected actual source context)
    (define (bind! variable type)
      (when (occurs? variable type)
        (raise-syntax-error 'chu
                            (format "~a: infinite type (occurs check failed in ~s)"
                                    context (type-datum (resolve type)))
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
                  context (type-datum (resolve expected)) (type-datum (resolve actual)))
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
                (λ ()
                  (raise-syntax-error 'chu (format "unknown function: ~a" name) source))))
    (instantiate-signature
     scheme
     (λ (kind)
       (define variable (unknown))
       (set! instances (cons (list name source variable kind) instances))
       variable)))

  (define (check-fixed-slot! callee payload source)
    (define type (resolve payload))
    (unless (and (word-type? type) (fixed-slot-layout? type))
      (raise-syntax-error 'chu
                          (format "~a: requires a Word payload with a known 4-byte fixed-slot layout, got ~s; use a generated structure operation for aggregates"
                                  callee (type-datum type))
                          source)))

  (define (check-copy! callee type source)
    (unless (copyable-type? type)
      (raise-syntax-error 'chu
                          (format "~a: type parameter requires a Copy type, got ~s~a" callee (type-datum type)
                                  (if (and (eq? callee 'peek) (not (word-type? type)) (type-layout type))
                                      "; use a generated structure field operation"
                                      ""))
                          source)))

  (define (infer-match ebox-binder type arms env source)
    (define checked-type (resolve type))
    (define-values (object alternatives)
      (match checked-type
        [`(Box ,(and object (cons head _))) #:when (hash-has-key? match-variants head)
         (values object (hash-ref match-variants head))]
        [_ (raise-syntax-error 'chu (format "match requires a Box of an enum or struct, got ~s"
                                          (type-datum checked-type)) source)]))
    (define seen (mutable-seteq))
    (define inputs
      (for/list ([arm (in-list arms)])
        (match-define (match-arm name binders _ arm-source) arm)
        (define alternative (variant-ref alternatives name))
        (unless alternative
          (raise-syntax-error 'chu (format "variant ~a does not belong to ~a" name (nominal-name (car object)))
                              arm-source))
        (when (set-member? seen name)
          (raise-syntax-error 'chu (format "duplicate match variant: ~a" name) arm-source))
        (set-add! seen name)
        (define types (variant-field-types object alternative))
        (unless (= (length types) (length binders))
          (raise-syntax-error 'chu (format "variant ~a requires ~a field binding(s)"
                                           name (length types)) arm-source))
        types))
    (define missing
      (for/list ([alternative (in-list alternatives)] #:unless (set-member? seen (variant-name alternative)))
        (symbol->string (variant-name alternative))))
    (unless (null? missing)
      (raise-syntax-error 'chu (format "non-exhaustive match; missing variants: ~a" (string-join missing ", "))
                          source))
    (define match-env (hash-set env ebox-binder `(EBox ,object)))
    (for/fold ([expected #f]) ([arm (in-list arms)] [types (in-list inputs)])
      (define branch-env
        (for/fold ([env match-env]) ([binder (in-list (match-arm-binders arm))] [type (in-list types)])
          (hash-set env binder type)))
      (define actual (infer (match-arm-body arm) branch-env))
      (when expected
        (unify-results! expected actual (match-arm-source arm) "match branch result"))
      (or expected actual)))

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
           (when (= index 1)
             (cond
               [(memq name fixed-slot-primitives)
                (match-define `(,_ ,payload) want)
                (check-fixed-slot! name payload source)]
               [(eq? name 'peek)
                (match-define `(Box ,payload) (resolve want))
                (unless (unknown? payload)
                  (check-copy! name payload (expression-source arg)))])))
         outputs]
        [`(values ,args)
         (for/list ([arg (in-list args)]) (infer-single arg "values component"))]
        [`(ann ,value ,type)
         (define annotated (substitute-type type rigid-types))
         (unify! annotated (infer-single value "ann") source "ann")
         (list annotated)]
        [`(if ,test ,yes ,no)
         (unify! 'i32 (infer-single test "if condition") (expression-source test) "if condition")
         (define expected (infer yes env))
         (unify-results! expected (infer no env) source "if branch result")
         expected]
        [`(match ,ebox-binder ,scrutinee ,arms)
         (infer-match ebox-binder (infer-single scrutinee "match scrutinee") arms env source)]
        [`(let-values ,bindings ,rhs ,body)
         (define values (infer rhs env))
         (unless (= (length bindings) (length values))
           (raise-syntax-error 'chu
                               (format "let-values pattern: expected ~a value(s), got ~a"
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
          [`(call ebox ())
           "ebox: cannot infer the element type and its static layout; use (ann (ebox) (EBox T))"]
          [`(call ,name ()) #:when (let ([op (hash-ref operations name #f)])
                                    (and op (eq? (nominal-operation-action op) 'construct)))
           (match-define `((Box (,head ,args ...))) types)
           (format "~a: cannot infer enum type arguments; use an annotation such as ~s"
                   name `(ann (,name) (Box (,(nominal-name head) ,@(make-list (length args) 'i32)))))]
          [`(call ,name ,_) (format "~a: cannot infer the result type" name)]
          [_ "cannot infer the expression type"]))
      (raise-syntax-error 'chu message (expression-source expr)))
    (hash-set! results expr types))
  ;; A variable can be inferred through a handle without ever appearing by value.
  ;; Check the original instantiations after unification has resolved their links.
  (for ([instance (in-list (reverse instances))])
    (match-define (list callee source variable kind) instance)
    (define type (resolve variable))
    (cond
      [(memq callee fixed-slot-primitives) (check-fixed-slot! callee variable source)]
      ;; Allocation and release quantify over objects with a static layout.
      [(memq callee '(ebox debox))
       (unless (type-layout type)
         (raise-syntax-error 'chu (format "~a: expected an object with a static layout, got ~s"
                                          callee (type-datum type)) source))]
      [(eq? kind 'Copy) (check-copy! callee type source)]
      [else
       (unless (word-type? type)
         (raise-syntax-error 'chu
                             (format "~a: type parameter requires a Word, got ~s" callee (type-datum type))
                             source))]))
  inputs)

(define (check-linearity def inputs match-variants results)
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
      [(or `(call ,_ ,args) `(values ,args))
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
      [`(match ,ebox-binder ,scrutinee ,arms)
       (define after-scrutinee (use scrutinee available))
       (match-define `((Box ,object)) (hash-ref results scrutinee))
       (define alternatives (hash-ref match-variants (car object)))
       (for/fold ([expected #f]) ([arm (in-list arms)])
         (match-define (match-arm name binders body arm-source) arm)
         (define branch-binders (cons ebox-binder binders))
         (define branch-types
           (cons `(EBox ,object) (variant-field-types object (variant-ref alternatives name))))
         (define after-body (use body (available-add after-scrutinee branch-binders branch-types)))
         (check-exit after-body branch-binders)
         (when (and expected (not (set=? expected after-body)))
           (raise-syntax-error 'chu "match branches consume different outer linear bindings" arm-source))
         (or expected after-body))]
      [`(let-values ,binders ,rhs ,body)
       (define after-rhs (use rhs available))
       (define after-body
         (use body (available-add after-rhs binders (hash-ref results rhs))))
       (check-exit after-body binders)
       after-body]))

  (match-define (definition _ params _ body _) def)
  (check-exit (use body (available-add (seteq) params inputs)) params))
