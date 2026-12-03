#lang racket/base

(require racket/list
         racket/match
         racket/set
         racket/string
         "ast.rkt")

(provide check-module
         (struct-out checked-module))

(struct checked-module (definitions results) #:transparent)
(struct unknown ())

(define primitive-types
  '((alloc () ((Dest T)))
    (put ((Dest T) T) ((Box T)))
    (swap ((Box T) T) ((Box T) T))
    (take ((Box T)) ((Dest T) T))
    (free ((Dest T)) ())
    (peek ((Box i32)) ((Box i32) i32))
    (+ (i32 i32) (i32))
    (- (i32 i32) (i32))
    (< (i32 i32) (i32))))

(define (check-module definitions)
  (define signatures
    (for/hasheq ([def (in-list definitions)])
      (when (assq (definition-name def) primitive-types)
        (raise-syntax-error 'chu "cannot redefine a primitive" (definition-source def)))
      (values (definition-name def) (definition-signature def))))
  (define results (make-hasheq))
  (for ([def (in-list definitions)])
    (check-types def signatures results)
    (check-linearity def results))
  (checked-module definitions results))

(define (check-types def signatures results)
  (define links (make-hasheq))
  (define allocations '())
  (define expressions '())

  (define (walk type)
    (define next (hash-ref links type #f))
    (if next (walk next) type))

  (define (resolve type)
    (match (walk type)
      [`(,constructor ,element) `(,constructor ,(resolve element))]
      [resolved resolved]))

  (define (show-type type)
    (match type
      [(? unknown?) '?]
      [`(,constructor ,element) `(,constructor ,(show-type element))]
      [_ type]))

  (define (occurs? variable type)
    (match (walk type)
      [`(,_ ,element) (occurs? variable element)]
      [resolved (eq? variable resolved)]))

  (define (unify! expected actual source context)
    (let unify ([left (walk expected)] [right (walk actual)])
      (match* (left right)
        [(_ _) #:when (eq? left right) (void)]
        [((? unknown? variable) _) #:when (not (occurs? variable right))
         (hash-set! links variable right)]
        [(_ (? unknown? variable)) #:when (not (occurs? variable left))
         (hash-set! links variable left)]
        [(`(,constructor ,left-element) `(,other ,right-element)) #:when (eq? constructor other)
         (unify (walk left-element) (walk right-element))]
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
    (match (assq name primitive-types)
      [`(,_ ,inputs ,outputs)
       (define variable (unknown))
       (when (eq? name 'alloc)
         (set! allocations (cons (cons variable source) allocations)))
       (define (instantiate type)
         (match type
           ['T variable]
           [`(,constructor T) `(,constructor ,variable)]
           [_ type]))
       (signature (map instantiate inputs) (map instantiate outputs))]
      [#f (hash-ref signatures name
                    (lambda ()
                      (raise-syntax-error 'chu (format "unknown function: ~a" name) source)))]))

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
         (match-define (signature inputs outputs) (call-signature name source))
         (unless (= (length inputs) (length args))
           (raise-syntax-error 'chu
                               (format "~a: expected ~a argument(s), got ~a"
                                       name (length inputs) (length args))
                               source))
         (for ([arg (in-list args)] [want (in-list inputs)] [index (in-naturals 1)])
           (define context (format "~a argument ~a" name index))
           (unify! want (infer-single arg context) (expression-source arg) context))
         outputs]
        [`(tensor ,args)
         (for/list ([arg (in-list args)]) (infer-single arg "tensor component"))]
        [`(ann ,value ,type)
         (unify! type (infer-single value "ann") source "ann")
         (list type)]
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

  (match-define (definition name params (signature inputs outputs) body source) def)
  (define env (for/hasheq ([param (in-list params)] [type (in-list inputs)])
                (values param type)))
  (unify-results! outputs (infer body env) (expression-source body)
                  (format "~a return" name))
  (define (unresolved? type)
    (match type
      [(? unknown?) #t]
      [`(,_ ,element) (unresolved? element)]
      [_ #f]))
  (for ([allocation (in-list (reverse allocations))])
    (when (unresolved? (resolve (car allocation)))
      (raise-syntax-error 'chu
                          "alloc: cannot infer the element type; use (ann (alloc) (Dest T))"
                          (cdr allocation))))
  (for ([expr (in-list expressions)])
    (hash-set! results expr (map resolve (hash-ref results expr)))))

(define (check-linearity def results)
  (define (available-add available binders types)
    (for/fold ([available available])
              ([binder (in-list binders)] [type (in-list types)] #:unless (eq? type 'i32))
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
         [(equal? (hash-ref results expr) '(i32)) available]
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

  (match-define (definition _ params (signature inputs _) body _) def)
  (check-exit (use body (available-add (seteq) params inputs)) params))
