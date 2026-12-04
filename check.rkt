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

(struct checked-module (definitions operations match-variants results dead) #:transparent)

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
  (define dead (make-hasheq))
  (for ([def (in-list definitions)])
    (define inputs (check-types def schemes operations match-variants results dead))
    (check-linearity def inputs match-variants results))
  (checked-module definitions operations match-variants results dead))

(define (check-types def schemes operations match-variants results dead)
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

  (define (unresolved? type)
    (match type
      [(? unknown?) #t]
      [`(,_ ,elements ...) (ormap unresolved? elements)]
      [_ #f]))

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
    (unless (or (eq? expected 'dead) (eq? actual 'dead))
      (unless (= (length expected) (length actual))
        (raise-syntax-error 'chu
                            (format "~a: expected ~a value(s), got ~a"
                                    context (length expected) (length actual))
                            source))
      (for ([want (in-list expected)] [got (in-list actual)])
        (unify! want got source context))))

  (define (collect-hints expected actual)
    (define hints (make-hasheq))
    (when (and (list? expected) (list? actual) (= (length expected) (length actual)))
      (let loop-list ([es expected] [as actual])
        (for ([e (in-list es)] [a (in-list as)])
          (let loop ([left (walk e)] [right (walk a)])
            (match* (left right)
              [(_ _) #:when (eq? left right) (void)]
              [(_ (? unknown? var))
               (unless (or (unknown? left) (hash-has-key? hints var))
                 (hash-set! hints var left))]
              [(`(,c1 ,ls ...) `(,c2 ,rs ...))
               #:when (and (eq? c1 c2) (= (length ls) (length rs)))
               (loop-list ls rs)]
              [(_ _) (void)])))))
    hints)

  (define (apply-hints type hints)
    (if (hash-empty? hints)
        type
        (let subst ([t (walk type)])
          (match t
            [(? unknown? var) (hash-ref hints var t)]
            [`(,c ,elems ...) `(,c ,@(map subst elems))]
            [_ t]))))

  (define (combine-expected primary fallback)
    (cond
      [(or (not primary) (eq? primary 'dead)) fallback]
      [(or (not fallback) (eq? fallback 'dead)) primary]
      [(= (length primary) (length fallback))
       (map (λ (p f)
              (let combine ([p (walk p)] [f (walk f)])
                (cond
                  [(unknown? p) f]
                  [(and (pair? p) (pair? f) (eq? (car p) (car f)) (= (length p) (length f)))
                   (cons (car p) (map combine (cdr p) (cdr f)))]
                  [else p])))
            primary fallback)]
      [else primary]))

  (define (merge-branch-types current actual source context)
    (cond
      [(or (not current) (eq? current 'dead)) actual]
      [(eq? actual 'dead) current]
      [else
       (unify-results! current actual source context)
       current]))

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
    (unless (kind-allows? 'Copy type)
      (raise-syntax-error 'chu
                          (format "~a: type parameter requires a Copy type, got ~s~a" callee (type-datum type)
                                  (if (and (eq? callee 'peek) (not (word-type? type)) (type-layout type))
                                      "; use a generated structure field operation"
                                      ""))
                          source)))

  (define (infer-match ebox-binder type arms env source expected)
    (if (eq? type 'dead)
        'dead
        (let ()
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
    (define merged
      (for/fold ([branch-expected #f]) ([arm (in-list arms)] [types (in-list inputs)])
        (define branch-env
          (for/fold ([env match-env]) ([binder (in-list (match-arm-binders arm))] [type (in-list types)])
            (hash-set env binder type)))
        (define target (combine-expected branch-expected expected))
        (define actual (infer (match-arm-body arm) branch-env target))
        (merge-branch-types branch-expected actual (match-arm-source arm) "match branch result")))
    (or merged 'dead))))

  (define (infer-match-variant scrutinee-types arms env source expected)
    (cond
      [(eq? scrutinee-types 'dead) 'dead]
      [(and (= (length scrutinee-types) 1) (unknown? (resolve (car scrutinee-types))))
       (raise-syntax-error 'chu "match/variant: cannot infer scrutinee type; add a type annotation" source)]
      [(and (= (length scrutinee-types) 1) (eq? (resolve (car scrutinee-types)) '0))
       (unless (null? arms)
         (raise-syntax-error 'chu "match/variant on 0 requires 0 branches" source))
       'dead]
      [(and (= (length scrutinee-types) 1)
            (match (resolve (car scrutinee-types)) [`(⊕ ,sum-arms ...) sum-arms] [_ #f]))
       => (λ (sum-arms)
            (define count (length sum-arms))
            (define seen (mutable-seteq))
            (define inputs
              (for/list ([arm (in-list arms)])
                (match-define (variant-arm tag binders _ arm-source) arm)
                (unless (< tag count)
                  (raise-syntax-error 'chu
                                      (format "match/variant tag ~a out of range for ~a-arm sum ~s"
                                              tag count (type-datum (resolve (car scrutinee-types))))
                                      arm-source))
                (when (set-member? seen tag)
                  (raise-syntax-error 'chu (format "duplicate match/variant tag: ~a" tag) arm-source))
                (set-add! seen tag)
                (define types (unpack-channel-type (list-ref sum-arms tag)))
                (unless (= (length types) (length binders))
                  (raise-syntax-error 'chu
                                      (format "match/variant tag ~a requires ~a field binding(s), got ~a"
                                              tag (length types) (length binders))
                                      arm-source))
                types))
            (define missing
              (for/list ([tag (in-range count)] #:unless (set-member? seen tag))
                (number->string tag)))
            (unless (null? missing)
              (raise-syntax-error 'chu
                                  (format "non-exhaustive match/variant; missing tag(s): ~a"
                                          (string-join missing ", "))
                                  source))
            (define merged
              (for/fold ([branch-expected #f]) ([arm (in-list arms)] [types (in-list inputs)])
                (define branch-env
                  (for/fold ([env env]) ([binder (in-list (variant-arm-binders arm))] [type (in-list types)])
                    (hash-set env binder type)))
                (define target (combine-expected branch-expected expected))
                (define actual (infer (variant-arm-body arm) branch-env target))
                (merge-branch-types branch-expected actual (variant-arm-source arm) "match/variant branch result")))
            (or merged 'dead))]
      [else
       (define resolved-types (map resolve scrutinee-types))
       (when (null? arms)
         (define got
           (match resolved-types
             ['() '1]
             [(list t) (type-datum t)]
             [ts `(⊗ ,@(map type-datum ts))]))
         (raise-syntax-error 'chu
                             (format "match/variant with 0 branches requires a scrutinee of type 0, got ~s" got)
                             source))
       (unless (= (length arms) 1)
         (raise-syntax-error 'chu
                             (format "match/variant on non-sum type requires exactly 1 branch, got ~a" (length arms))
                             source))
       (match-define (variant-arm tag binders arm-body arm-source) (car arms))
       (unless (zero? tag)
         (raise-syntax-error 'chu
                             (format "match/variant tag ~a out of range for 1-arm type" tag)
                             arm-source))
       (unless (= (length binders) (length resolved-types))
         (raise-syntax-error 'chu
                             (format "match/variant tag 0 requires ~a field binding(s), got ~a"
                                     (length resolved-types) (length binders))
                             arm-source))
       (define branch-env
         (for/fold ([env env]) ([binder (in-list binders)] [type (in-list resolved-types)])
           (hash-set env binder type)))
       (infer arm-body branch-env expected)]))

  (define (infer expr env [expected #f])
    (match-define (expression form source) expr)
    (define (infer-single arg context [want #f])
      (match (infer arg env (and want (list want)))
        ['dead 'dead]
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
         (define call-hints (collect-hints expected outputs))
         (define any-dead?
           (for/fold ([dead? #f]) ([arg (in-list args)] [want (in-list inputs)] [index (in-naturals 1)])
             (define context (format "~a argument ~a" name index))
             (define got (infer-single arg context (apply-hints want call-hints)))
             (unless (eq? got 'dead)
               (unify! want got (expression-source arg) context))
             (when (= index 1)
               (cond
                 [(memq name fixed-slot-primitives)
                  (match-define `(,_ ,payload) want)
                  (check-fixed-slot! name payload source)]
                 [(eq? name 'peek)
                  (match-define `(Box ,payload) (resolve want))
                  (unless (unknown? payload)
                    (check-copy! name payload (expression-source arg)))]))
             (or dead? (eq? got 'dead))))
         (if any-dead? 'dead outputs)]
        [`(values ,args)
         (define wants (if (and (list? expected) (= (length expected) (length args)))
                           expected
                           (make-list (length args) #f)))
         (define got-list
           (for/list ([arg (in-list args)] [want (in-list wants)])
             (infer-single arg "values component" want)))
         (if (memq 'dead got-list) 'dead got-list)]
        [`(variant ,tag ,args)
         (cond
           [(not expected)
            (raise-syntax-error 'chu
                                (format "variant #:tag ~a: cannot infer sum type; use (ann (variant #:tag ~a ...) (⊕ ...))"
                                        tag tag)
                                source)]
           [(and (= (length expected) 1) (unknown? (resolve (car expected))))
            (raise-syntax-error 'chu
                                (format "variant #:tag ~a: cannot infer sum type; use (ann (variant #:tag ~a ...) (⊕ ...))"
                                        tag tag)
                                source)]
           [(and (= (length expected) 1) (eq? (resolve (car expected)) '0))
            (raise-syntax-error 'chu "cannot construct a value of uninhabited type 0" source)]
           [(and (= (length expected) 1)
                 (match (resolve (car expected)) [`(⊕ ,arms ...) arms] [_ #f]))
            => (λ (arms)
                 (define target (resolve (car expected)))
                 (unless (< tag (length arms))
                   (raise-syntax-error 'chu
                                       (format "variant tag ~a out of range for ~a-arm sum ~s"
                                               tag (length arms) (type-datum target))
                                       source))
                 (define arm-types (unpack-channel-type (list-ref arms tag)))
                 (unless (= (length args) (length arm-types))
                   (raise-syntax-error 'chu
                                       (format "variant #:tag ~a: expected ~a payload value(s), got ~a"
                                               tag (length arm-types) (length args))
                                       source))
                 (define any-dead?
                   (for/fold ([dead? #f]) ([arg (in-list args)] [want (in-list arm-types)] [index (in-naturals 1)])
                     (define context (format "variant #:tag ~a payload ~a" tag index))
                     (define got (infer-single arg context want))
                     (unless (eq? got 'dead)
                       (unify! want got (expression-source arg) context))
                     (or dead? (eq? got 'dead))))
                 (if any-dead? 'dead (list target)))]
           [else
            (define target-types (map resolve expected))
            (unless (zero? tag)
              (define target-datum
                (match target-types
                  ['() '1]
                  [(list t) (type-datum t)]
                  [ts `(⊗ ,@(map type-datum ts))]))
              (raise-syntax-error 'chu
                                  (format "variant tag ~a out of range for 1-arm type ~s"
                                          tag target-datum)
                                  source))
            (unless (= (length args) (length target-types))
              (raise-syntax-error 'chu
                                  (format "variant #:tag 0: expected ~a payload value(s), got ~a"
                                          (length target-types) (length args))
                                  source))
            (define any-dead?
              (for/fold ([dead? #f]) ([arg (in-list args)] [want (in-list target-types)] [index (in-naturals 1)])
                (define context (format "variant #:tag 0 payload ~a" index))
                (define got (infer-single arg context want))
                (unless (eq? got 'dead)
                  (unify! want got (expression-source arg) context))
                (or dead? (eq? got 'dead))))
            (if any-dead? 'dead target-types)])]
        [`(ann ,value ,type)
         (define annotated (substitute-type type rigid-types))
         (define want-types (unpack-channel-type annotated))
         (define got-types (infer value env want-types))
         (cond
           [(eq? got-types 'dead) 'dead]
           [else
            (unify-results! want-types got-types source "ann")
            want-types])]
        [`(if ,test ,yes ,no)
         (define cond-type (infer-single test "if condition" 'i32))
         (unless (eq? cond-type 'dead)
           (unify! 'i32 cond-type (expression-source test) "if condition"))
         (define yes-types (infer yes env expected))
         (define no-expected (combine-expected yes-types expected))
         (define no-types (infer no env no-expected))
         (if (eq? cond-type 'dead)
             'dead
             (merge-branch-types yes-types no-types source "if branch result"))]
        [`(match ,ebox-binder ,scrutinee ,arms)
         (infer-match ebox-binder (infer-single scrutinee "match scrutinee") arms env source expected)]
        [`(match/variant ,scrutinee ,arms)
         (infer-match-variant (infer scrutinee env) arms env source expected)]
        [`(let-values ,bindings ,rhs ,body)
         (define rhs-values (infer rhs env))
         (cond
           [(eq? rhs-values 'dead)
            (define dead-env
              (for/fold ([env env]) ([binder (in-list bindings)])
                (hash-set env binder (unknown))))
            (infer body dead-env expected)
            'dead]
           [else
            (unless (= (length bindings) (length rhs-values))
              (raise-syntax-error 'chu
                                  (format "let-values pattern: expected ~a value(s), got ~a"
                                          (length bindings) (length rhs-values))
                                  source))
            (infer body
                   (for/fold ([env env]) ([binder (in-list bindings)] [type (in-list rhs-values)])
                     (hash-set env binder type))
                   expected)])]))
    (when (eq? types 'dead)
      (hash-set! dead expr #t))
    (hash-set! results expr (if (and (eq? types 'dead) expected) expected types))
    (set! expressions (cons expr expressions))
    types)

  (define-values (inputs outputs) (signature-parts (substitute-type arrow rigid-types)))
  (define env (for/hasheq ([param (in-list params)] [type (in-list inputs)])
                (values param type)))
  (unify-results! outputs (infer body env outputs) (expression-source body)
                  (format "~a return" name))
  ;; Check producers before expressions that consume or forward their results.
  (for ([expr (in-list (reverse expressions))])
    (define raw (hash-ref results expr))
    (unless (eq? raw 'dead)
      (define types (map resolve raw))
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
      (hash-set! results expr types)))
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
  (define (dead? state) (eq? state 'dead))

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

  (define (merge-arms states error-message)
    (for/fold ([expected 'dead]) ([entry (in-list states)])
      (match-define (cons state arm-source) entry)
      (cond
        [(dead? state) expected]
        [(dead? expected) state]
        [(set=? expected state) expected]
        [else (raise-syntax-error 'chu error-message arm-source)])))

  (define (use expr state)
    (if (dead? state)
        'dead
        (let ()
          (match-define (expression form source) expr)
          (match form
            [`(const ,_) state]
            [`(var ,binder)
             (cond
               [(copyable-type? (car (hash-ref results expr))) state]
               [(set-member? state binder) (set-remove state binder)]
               [else
                (raise-syntax-error 'chu
                                    (format "linear binding already consumed: ~a" (binding-name binder))
                                    source)])]
            [`(ann ,value ,_) (use value state)]
            [(or `(call ,_ ,args) `(values ,args) `(variant ,_ ,args))
             (for/fold ([state state]) ([arg (in-list args)])
               (use arg state))]
            [`(if ,test ,yes ,no)
             (define after-test (use test state))
             (cond
               [(dead? after-test) 'dead]
               [else
                (define after-yes (use yes after-test))
                (define after-no (use no after-test))
                (cond
                  [(dead? after-yes) after-no]
                  [(dead? after-no) after-yes]
                  [(set=? after-yes after-no) after-yes]
                  [else
                   (raise-syntax-error
                    'chu
                    (format "if branches consume different linear bindings; then only: ~a; else only: ~a"
                            (show-bindings (set-subtract after-no after-yes))
                            (show-bindings (set-subtract after-yes after-no)))
                    source)])])]
            [`(match ,ebox-binder ,scrutinee ,arms)
             (define after-scrutinee (use scrutinee state))
             (cond
               [(dead? after-scrutinee) 'dead]
               [else
                (match-define `((Box ,object)) (hash-ref results scrutinee))
                (define alternatives (hash-ref match-variants (car object)))
                (define arm-states
                  (for/list ([arm (in-list arms)])
                    (match-define (match-arm name binders body arm-source) arm)
                    (define branch-binders (cons ebox-binder binders))
                    (define branch-types
                      (cons `(EBox ,object) (variant-field-types object (variant-ref alternatives name))))
                    (define after-body (use body (available-add after-scrutinee branch-binders branch-types)))
                    (unless (dead? after-body)
                      (check-exit after-body branch-binders))
                    (cons after-body arm-source)))
                (merge-arms arm-states "match branches consume different outer linear bindings")])]
            [`(match/variant ,scrutinee ,arms)
             (define after-scrutinee (use scrutinee state))
             (cond
               [(dead? after-scrutinee) 'dead]
               [(null? arms) 'dead]
               [else
                (define scrutinee-types (hash-ref results scrutinee))
                (define arm-states
                  (for/list ([arm (in-list arms)])
                    (match-define (variant-arm tag binders body arm-source) arm)
                    (define field-types
                      (match scrutinee-types
                        [`((⊕ ,sum-arms ...)) (unpack-channel-type (list-ref sum-arms tag))]
                        [ts ts]))
                    (define after-body (use body (available-add after-scrutinee binders field-types)))
                    (unless (dead? after-body)
                      (check-exit after-body binders))
                    (cons after-body arm-source)))
                (merge-arms arm-states "match/variant branches consume different outer linear bindings")])]
            [`(let-values ,binders ,rhs ,body)
             (define after-rhs (use rhs state))
             (cond
               [(dead? after-rhs) 'dead]
               [else
                (define after-body
                  (use body (available-add after-rhs binders (hash-ref results rhs))))
                (cond
                  [(dead? after-body) 'dead]
                  [else
                   (check-exit after-body binders)
                   after-body])])]))))

  (match-define (definition _ params _ body _) def)
  (define final-state (use body (available-add (seteq) params inputs)))
  (unless (dead? final-state)
    (check-exit final-state params)))
