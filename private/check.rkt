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

(struct checked-module (definitions operations match-variants results dead resolved-matches) #:transparent)

(define fixed-slot-primitives '(put take swap))

(define primitive-types
  (let ([bin-i32  (normalize-scheme #'(→ i32 i32 i32))]
        [cmp-i32  (normalize-scheme #'(→ i32 i32 Boolean))])
    (hasheq 'ebox   (normalize-scheme #'(∀ (t) (→ (EBox t))))
            'debox  (normalize-scheme #'(∀ (t) (→ (EBox t) 1)))
            'put    (normalize-scheme #'(∀ (t) (→ (EBox t) t (Box t))))
            'take   (normalize-scheme #'(∀ (t) (→ (Box t) (⊗ (EBox t) t))))
            'swap   (normalize-scheme #'(∀ (t) (→ (Box t) t (⊗ (Box t) t))))
            'peek   (normalize-scheme #'(∀ ([t : Copy]) (→ (Box t) (⊗ (Box t) t))))
            'box-ref (normalize-scheme #'(∀ (t) (→ (View (Box t)) (View t))))
            'void   (normalize-scheme #'(→ Void))
            'not    (normalize-scheme #'(→ Boolean Boolean))
            'i32+   bin-i32
            'i32-   bin-i32
            'i32*   bin-i32
            'i32and bin-i32
            'i32or  bin-i32
            'i32xor bin-i32
            'i32shl bin-i32
            'i32=   cmp-i32
            'i32!=  cmp-i32
            's32shr bin-i32
            's32<   cmp-i32
            's32<=  cmp-i32
            's32>   cmp-i32
            's32>=  cmp-i32
            'u32shr bin-i32
            'u32<   cmp-i32
            'u32<=  cmp-i32
            'u32>   cmp-i32
            'u32>=  cmp-i32)))

(define (check-module parsed #:tier [tier (current-pre-racket-tier)])
  (parameterize ([current-pre-racket-tier tier])
  (match-define (program definitions operations match-variants) parsed)
  (define builtin-schemes
    (for/fold ([schemes primitive-types]) ([(name op) (in-hash operations)])
      (hash-set schemes name (nominal-operation-scheme op))))
  (define schemes
    (for/fold ([schemes builtin-schemes]) ([def (in-list definitions)])
      (define name (definition-name def))
      (when (hash-has-key? primitive-types name)
        (raise-syntax-error 'pre-racket "cannot redefine a primitive" (definition-source def)))
      (hash-set schemes name (definition-scheme def))))
  (define results (make-hasheq))
  (define dead (make-hasheq))
  (define resolved-matches (make-hasheq))
  (for ([def (in-list definitions)])
    (define inputs (check-types def schemes operations match-variants results dead resolved-matches))
    (check-linearity def inputs match-variants results resolved-matches))
  (checked-module definitions operations match-variants results dead resolved-matches)))

(define (check-types def schemes operations match-variants results dead resolved-matches)
  (match-define (definition name params scheme body _) def)
  (define-values (type-bindings arrow) (scheme-parts scheme))
  (define rigid-types (for/hasheq ([binding (in-list type-bindings)])
                        (match-define `(,name : ,kind) binding)
                        (values name (rigid name kind))))
  (define links (make-hasheq))
  (define expressions '())
  (define instances '())
  (define fallbacks '())
  (define view-exits '())
  (define current-frozen (make-parameter (seteq)))

  (define (walk type)
    (define next (hash-ref links type #f))
    (if next (walk next) type))

  (define (resolve type)
    (match (walk type)
      [`(View ,inner) (view-project (resolve inner))]
      [`(,constructor ,elements ...) `(,constructor ,@(map resolve elements))]
      [resolved resolved]))

  ;; Chase unification links and normalize a leading View once its operand resolves.
  (define (walk-norm type)
    (match (walk type)
      [`(View ,inner) (view-project (resolve inner))]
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
        (raise-syntax-error 'pre-racket
                            (format "~a: infinite type (occurs check failed in ~s)"
                                    context (type-datum (resolve type)))
                            source))
      (hash-set! links variable type))
    (let unify ([left (walk-norm expected)] [right (walk-norm actual)])
      (match* (left right)
        [(_ _) #:when (or (eq? left right) (and (exact-integer? left) (equal? left right))) (void)]
        [((? unknown? variable) _) (bind! variable right)]
        [(_ (? unknown? variable)) (bind! variable left)]
        [(`(,constructor ,left-elements ...) `(,other ,right-elements ...))
         #:when (and (eq? constructor other) (= (length left-elements) (length right-elements)))
         (for ([left (in-list left-elements)] [right (in-list right-elements)])
           (unify (walk-norm left) (walk-norm right)))]
        [(_ _)
         (raise-syntax-error
          'pre-racket
          (format "~a: expected ~s, got ~s"
                  context (type-datum (resolve expected)) (type-datum (resolve actual)))
          source)])))

  (define (unify-results! expected actual source context)
    (unless (or (eq? expected 'dead) (eq? actual 'dead))
      (unless (= (length expected) (length actual))
        (raise-syntax-error 'pre-racket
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
          (let loop ([left (walk-norm e)] [right (walk-norm a)])
            (match* (left right)
              [(_ _) #:when (or (eq? left right) (and (exact-integer? left) (equal? left right))) (void)]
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
            [`(View ,inner) (view-project (subst inner))]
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

  (define (collect-fallback-candidates! candidates actual expected)
    (when expected
      (let loop ([a (walk actual)] [e (resolve expected)])
        (match* (a e)
          [(_ _) #:when (eq? a e) (void)]
          [((? unknown? var) _)
           (unless (or (unknown? e) (occurs? var e))
             (cond
               [(not (hash-has-key? candidates var))
                (hash-set! candidates var e)]
               [(equal? (hash-ref candidates var) e)
                (void)]
               [else
                (hash-set! candidates var 'conflict)]))]
          [(`(,c1 ,as ...) `(,c2 ,es ...))
           #:when (and (eq? c1 c2) (= (length as) (length es)))
           (for ([a (in-list as)] [e (in-list es)])
             (loop (walk a) e))]
          [(_ _) (void)]))))

  (define (merge-branch-types current actual source context)
    (cond
      [(or (not current) (eq? current 'dead)) actual]
      [(eq? actual 'dead) current]
      [else
       (unify-results! current actual source context)
       current]))

  (define (dead-expr? expr)
    (hash-has-key? dead expr))

  (define (call-signature expr name source reachable? [insts '()])
    (when (and (eq? (current-pre-racket-tier) 'kernel) (memq name '(void not)))
      (raise-syntax-error 'pre-racket
                          (format "~a is not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket" name)
                          source))
    (define op (hash-ref operations name #f))
    (when (and op
               (eq? (current-pre-racket-tier) 'kernel)
               (not (memq (nominal-operation-action op) '(pack unpack))))
      (raise-syntax-error 'pre-racket
                          (format "~a is not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket" name)
                          source))
    (define scheme
      (hash-ref schemes name
                (λ ()
                  (raise-syntax-error 'pre-racket (format "unknown function: ~a" name) source))))
    (define-values (bindings arrow) (scheme-parts scheme))
    (define-values (remaining explicit-subs)
      (for/fold ([rem bindings] [subs (hasheq)]) ([inst (in-list insts)])
        (match-define (list idx raw-type inst-source) inst)
        (when (null? rem)
          (raise-syntax-error 'pre-racket (format "inst-at: ~a has no remaining type parameters" name) inst-source))
        (unless (< idx (length rem))
          (raise-syntax-error 'pre-racket
                              (format "inst-at: type parameter index ~a out of range for ~a (~a remaining)"
                                      idx name (length rem))
                              inst-source))
        (match-define `(,param-name : ,kind) (list-ref rem idx))
        (define inst-type (substitute-type raw-type rigid-types))
        (cond
          [(memq name '(ebox debox))
           (unless (type-layout inst-type)
             (raise-syntax-error 'pre-racket
                                 (format "~a: expected an object with a static layout, got ~s"
                                         name (type-datum inst-type))
                                 inst-source))]
          [(eq? kind 'Copy) (check-copy! name inst-type inst-source)]
          [else
           (unless (word-type? inst-type)
             (raise-syntax-error 'pre-racket
                                 (format "~a: type parameter requires a Word, got ~s"
                                         name (type-datum inst-type))
                                 inst-source))])
        (values (append (take rem idx) (drop rem (add1 idx)))
                (hash-set subs param-name inst-type))))
    (define all-subs
      (for/fold ([subs explicit-subs]) ([binding (in-list remaining)])
        (match-define `(,param-name : ,kind) binding)
        (define variable (unknown))
        (set! instances (cons (list expr name source variable kind reachable?) instances))
        (hash-set subs param-name variable)))
    (substitute-type arrow all-subs))

  (define (check-stack-payload! callee payload source)
    (define type (resolve payload))
    (when (contains-view? type)
      (raise-syntax-error 'pre-racket
                          (format "~a: cannot store View type ~s in a box"
                                  callee (type-datum type))
                          source))
    (unless (stack-type? type)
      (raise-syntax-error 'pre-racket
                          (format "~a: requires a Word, 1, ⊗, or ⊕ payload, got ~s; use a generated structure operation for aggregates"
                                  callee (type-datum type))
                          source)))

  (define (check-box-ref-payload! payload source)
    (define type (resolve payload))
    (unless (stack-type? type)
      (raise-syntax-error 'pre-racket
                          (format "box-ref: unsupported box payload ~s (legacy enum boxes are not supported)"
                                  (type-datum type))
                          source)))

  (define (check-peek-payload! type source)
    (unless (and (stack-type? type) (copyable-type? type))
      (raise-syntax-error 'pre-racket
                          (format "peek: type parameter requires a Copy type, got ~s~a" (type-datum type)
                                  (if (and (not (word-type? type)) (not (stack-type? type)) (type-layout type))
                                      "; use a generated structure field operation"
                                      ""))
                          source)))

  (define (check-copy! callee type source)
    (unless (kind-allows? 'Copy type)
      (raise-syntax-error 'pre-racket
                          (format "~a: type parameter requires a Copy type, got ~s" callee (type-datum type))
                          source)))

  (define (infer-match expr ebox-binder scrutinee type arms env source expected reachable?)
    (if (or (eq? type 'dead) (dead-expr? scrutinee))
        (begin (hash-set! dead expr #t) 'dead)
        (let ()
    (define checked-type (resolve type))
    (define-values (object alternatives)
      (match checked-type
        [`(Box ,(and object (cons head _))) #:when (hash-has-key? match-variants head)
         (values object (hash-ref match-variants head))]
        [_ (raise-syntax-error 'pre-racket (format "match/enum requires a Box of an enum or struct, got ~s"
                                          (type-datum checked-type)) source)]))
    (define seen (mutable-seteq))
    (define inputs
      (for/list ([arm (in-list arms)])
        (match-define (match-arm name binders _ arm-source) arm)
        (define alternative (variant-ref alternatives name))
        (unless alternative
          (raise-syntax-error 'pre-racket (format "variant ~a does not belong to ~a" name (nominal-name (car object)))
                              arm-source))
        (when (set-member? seen name)
          (raise-syntax-error 'pre-racket (format "duplicate match/enum variant: ~a" name) arm-source))
        (set-add! seen name)
        (define types (variant-field-types object alternative))
        (unless (= (length types) (length binders))
          (raise-syntax-error 'pre-racket (format "variant ~a requires ~a field binding(s)"
                                           name (length types)) arm-source))
        types))
    (define missing
      (for/list ([alternative (in-list alternatives)] #:unless (set-member? seen (variant-name alternative)))
        (symbol->string (variant-name alternative))))
    (unless (null? missing)
      (raise-syntax-error 'pre-racket (format "non-exhaustive match/enum; missing variants: ~a" (string-join missing ", "))
                          source))
    (define match-env (hash-set env ebox-binder `(EBox ,object)))
    (define merged
      (for/fold ([branch-expected #f]) ([arm (in-list arms)] [types (in-list inputs)])
        (define branch-env
          (for/fold ([env match-env]) ([binder (in-list (match-arm-binders arm))] [type (in-list types)])
            (hash-set env binder type)))
        (define arm-body (match-arm-body arm))
        (define target (combine-expected branch-expected expected))
        (define actual (infer arm-body branch-env target reachable?))
        (define actual-live (if (dead-expr? arm-body) 'dead actual))
        (merge-branch-types branch-expected actual-live (match-arm-source arm) "match/enum branch result")))
    (when (or (not merged) (eq? merged 'dead))
      (hash-set! dead expr #t))
    (or merged 'dead))))

  (define (infer-match-variant expr scrutinee scrutinee-types arms env source expected reachable? [tagged? #t])
    (define form-name (if tagged? "match/values-at" "match/values"))
    (define (bind-pattern pat type env)
      (match pat
        [(? binding?) (hash-set env pat type)]
        [(struct-pattern ctor sub-pats pat-source)
         (define op (hash-ref operations ctor #f))
         (unless (and op (eq? (nominal-operation-action op) 'pack))
           (raise-syntax-error 'pre-racket
                               (format "match/values-at pattern ~a is not a declared struct constructor" ctor)
                               pat-source))
         (define-values (bindings arrow) (scheme-parts (nominal-operation-scheme op)))
         (define subs
           (for/hasheq ([binding (in-list bindings)])
             (match-define `(,param-name : ,kind) binding)
             (define var (unknown))
             (set! instances (cons (list expr ctor pat-source var kind reachable?) instances))
             (values param-name var)))
         (define-values (field-types outs) (signature-parts (substitute-type arrow subs)))
         (define expected-type (car outs))
         (define resolved-type (resolve type))
         (define-values (viewing? target-type)
           (match resolved-type
             [`(View ,inner) (values #t inner)]
             [_ (values #f type)]))
         (unify! expected-type target-type pat-source (format "match/values-at pattern ~a" ctor))
         (unless (= (length sub-pats) (length field-types))
           (raise-syntax-error 'pre-racket
                               (format "struct pattern ~a requires ~a field(s), got ~a"
                                       ctor (length field-types) (length sub-pats))
                               pat-source))
         (for/fold ([env env]) ([sp (in-list sub-pats)] [ft (in-list field-types)])
           (bind-pattern sp (if viewing? (view-project (resolve ft)) ft) env))]))
    (cond
      [(or (eq? scrutinee-types 'dead) (dead-expr? scrutinee))
       (hash-set! dead expr #t)
       (hash-set! resolved-matches expr '())
       'dead]
      [(and (= (length scrutinee-types) 1) (unknown? (resolve (car scrutinee-types))))
       (raise-syntax-error 'pre-racket
                           (format "~a: cannot infer scrutinee type; add a type annotation" form-name)
                           source)]
      [(and (= (length scrutinee-types) 1) (eq? (resolve (car scrutinee-types)) '0))
       (unless (null? arms)
         (raise-syntax-error 'pre-racket (format "~a on 0 requires 0 branches" form-name) source))
       (hash-set! dead expr #t)
       (hash-set! resolved-matches expr '())
       'dead]
      [(and (= (length scrutinee-types) 1)
            (let ([t (resolve (car scrutinee-types))])
              (and (exact-nonnegative-integer? t) (>= t 2) t)))
       => (λ (count)
            (define resolved-arms
              (cond
                [tagged?
                 (define seen (mutable-seteqv))
                 (for ([arm (in-list arms)])
                   (match-define (variant-arm tag binders _ arm-source) arm)
                   (unless (< tag count)
                     (raise-syntax-error 'pre-racket
                                         (format "match/values-at tag ~a out of range for ~a-arm sum ~s"
                                                 tag count count)
                                         arm-source))
                   (when (set-member? seen tag)
                     (raise-syntax-error 'pre-racket (format "duplicate match/values-at tag: ~a" tag) arm-source))
                   (set-add! seen tag)
                   (unless (null? binders)
                     (raise-syntax-error 'pre-racket
                                         (format "match/values-at tag ~a requires 0 field binding(s), got ~a"
                                                 tag (length binders))
                                         arm-source)))
                 (unless (= (set-count seen) count)
                   (define missing
                     (for/list ([tag (in-range (min count 10))] #:unless (set-member? seen tag))
                       (number->string tag)))
                   (define suffix (if (> (- count (set-count seen)) (length missing)) ", ..." ""))
                   (raise-syntax-error 'pre-racket
                                       (format "non-exhaustive match/values-at; missing tag(s): ~a~a"
                                               (string-join missing ", ") suffix)
                                       source))
                 arms]
                [else
                 (unless (= (length arms) count)
                   (raise-syntax-error 'pre-racket
                                       (format "non-exhaustive match/values: ~a-arm sum ~s requires ~a branch(es), got ~a"
                                               count count count (length arms))
                                       source))
                 (for/list ([arm (in-list arms)] [tag (in-naturals)])
                   (match-define (variant-arm _ binders _ arm-source) arm)
                   (unless (null? binders)
                     (raise-syntax-error 'pre-racket
                                         (format "match/values tag ~a requires 0 field binding(s), got ~a"
                                                 tag (length binders))
                                         arm-source))
                   (struct-copy variant-arm arm [tag tag]))]))
            (hash-set! resolved-matches expr resolved-arms)
            (define merged
              (for/fold ([branch-expected #f]) ([arm (in-list resolved-arms)])
                (define arm-body (variant-arm-body arm))
                (define target (combine-expected branch-expected expected))
                (define actual (infer arm-body env target reachable?))
                (define actual-live (if (dead-expr? arm-body) 'dead actual))
                (merge-branch-types branch-expected actual-live (variant-arm-source arm)
                                    (format "~a branch result" form-name))))
            (when (or (not merged) (eq? merged 'dead))
              (hash-set! dead expr #t))
            (or merged 'dead))]
      [(and (= (length scrutinee-types) 1)
            (match (resolve (car scrutinee-types)) [`(⊕ ,sum-arms ...) sum-arms] [_ #f]))
       => (λ (sum-arms)
            (define sum-type (resolve (car scrutinee-types)))
            (define count (length sum-arms))
            (define inhabited-tags
              (for/list ([arm-type (in-list sum-arms)]
                         [tag (in-naturals)]
                         #:unless (uninhabited-type? arm-type))
                tag))
            (define inhabited-count (length inhabited-tags))
            (define-values (resolved-arms inputs)
              (cond
                [tagged?
                 (define seen (mutable-seteq))
                 (define arm-inputs
                   (for/list ([arm (in-list arms)])
                     (match-define (variant-arm tag binders _ arm-source) arm)
                     (unless (< tag count)
                       (raise-syntax-error 'pre-racket
                                           (format "match/values-at tag ~a out of range for ~a-arm sum ~s"
                                                   tag count (type-datum sum-type))
                                           arm-source))
                     (when (set-member? seen tag)
                       (raise-syntax-error 'pre-racket (format "duplicate match/values-at tag: ~a" tag) arm-source))
                     (set-add! seen tag)
                     (define types (unpack-channel-type (list-ref sum-arms tag)))
                     (unless (= (length types) (length binders))
                       (raise-syntax-error 'pre-racket
                                           (format "match/values-at tag ~a requires ~a field binding(s), got ~a"
                                                   tag (length types) (length binders))
                                           arm-source))
                     types))
                 (define missing
                   (for/list ([tag (in-list inhabited-tags)] #:unless (set-member? seen tag))
                     (number->string tag)))
                 (unless (null? missing)
                   (raise-syntax-error 'pre-racket
                                       (format "non-exhaustive match/values-at; missing tag(s): ~a"
                                               (string-join missing ", "))
                                       source))
                 (values arms arm-inputs)]
                [else
                 (define arm-count (length arms))
                 (define assigned-tags
                   (cond
                     [(= arm-count inhabited-count) inhabited-tags]
                     [(and (< inhabited-count count) (= arm-count count)) (range count)]
                     [(< inhabited-count count)
                      (raise-syntax-error 'pre-racket
                                          (format "match/values on ~a-arm sum ~s requires ~a inhabited branch(es) (or all ~a), got ~a"
                                                  count (type-datum sum-type) inhabited-count count arm-count)
                                          source)]
                     [else
                      (raise-syntax-error 'pre-racket
                                          (format "non-exhaustive match/values: ~a-arm sum ~s requires ~a branch(es), got ~a"
                                                  count (type-datum sum-type) count arm-count)
                                          source)]))
                 (define resolved
                   (for/list ([arm (in-list arms)] [tag (in-list assigned-tags)])
                     (struct-copy variant-arm arm [tag tag])))
                 (define arm-inputs
                   (for/list ([arm (in-list resolved)])
                     (match-define (variant-arm tag binders _ arm-source) arm)
                     (define types (unpack-channel-type (list-ref sum-arms tag)))
                     (unless (= (length types) (length binders))
                       (raise-syntax-error 'pre-racket
                                           (format "match/values-at tag ~a requires ~a field binding(s), got ~a"
                                                   tag (length types) (length binders))
                                           arm-source))
                     types))
                 (values resolved arm-inputs)]))
            (hash-set! resolved-matches expr resolved-arms)
            (define merged
              (for/fold ([branch-expected #f]) ([arm (in-list resolved-arms)] [types (in-list inputs)])
                (define branch-env
                  (for/fold ([env env]) ([pat (in-list (variant-arm-binders arm))] [type (in-list types)])
                    (bind-pattern pat type env)))
                (define arm-body (variant-arm-body arm))
                (define target (combine-expected branch-expected expected))
                (define actual (infer arm-body branch-env target reachable?))
                (define actual-live (if (dead-expr? arm-body) 'dead actual))
                (merge-branch-types branch-expected actual-live (variant-arm-source arm)
                                    (format "~a branch result" form-name))))
            (when (or (not merged) (eq? merged 'dead))
              (hash-set! dead expr #t))
            (or merged 'dead))]
      [else
       (define resolved-types (map resolve scrutinee-types))
       (when (null? arms)
         (define got
           (match resolved-types
             ['() '1]
             [(list t) (type-datum t)]
             [ts `(⊗ ,@(map type-datum ts))]))
         (raise-syntax-error 'pre-racket
                             (format "~a with 0 branches requires a scrutinee of type 0, got ~s" form-name got)
                             source))
       (unless (= (length arms) 1)
         (raise-syntax-error 'pre-racket
                             (format "~a on non-sum type requires exactly 1 branch, got ~a" form-name (length arms))
                             source))
       (match-define (variant-arm tag binders arm-body arm-source) (car arms))
       (when tagged?
         (unless (zero? tag)
           (raise-syntax-error 'pre-racket
                               (format "match/values-at tag ~a out of range for 1-arm type" tag)
                               arm-source)))
       (unless (= (length binders) (length resolved-types))
         (raise-syntax-error 'pre-racket
                             (format "match/values-at tag 0 requires ~a field binding(s), got ~a"
                                     (length resolved-types) (length binders))
                             arm-source))
       (define resolved-arm (if tagged? (car arms) (struct-copy variant-arm (car arms) [tag 0])))
       (hash-set! resolved-matches expr (list resolved-arm))
       (define branch-env
         (for/fold ([env env]) ([pat (in-list binders)] [type (in-list resolved-types)])
           (bind-pattern pat type env)))
       (define res (infer arm-body branch-env expected reachable?))
       (cond
         [(dead-expr? arm-body)
          (hash-set! dead expr #t)
          'dead]
         [else res])]))

  (define (infer expr env [expected #f] [reachable? #t])
    (match-define (expression form source) expr)
    (define (infer-single arg context [want #f] [arg-reachable? reachable?])
      (match (infer arg env (and want (list want)) arg-reachable?)
        ['dead 'dead]
        [(list type) type]
        [types (raise-syntax-error 'pre-racket
                                   (format "~a: expected 1 value, got ~a" context (length types))
                                   (expression-source arg))]))
    (define types
      (match form
        [`(const ,_) '(i32)]
        [`(bool ,_) '(Boolean)]
        [`(var ,binder)
         (when (set-member? (current-frozen) binder)
           (raise-syntax-error 'pre-racket
                               (format "cannot access frozen binding inside view: ~a" (binding-name binder))
                               source))
         (list (hash-ref env binder))]
        [`(call box-ref ,args)
         (infer-box-ref expr args env source expected reachable? '())]
        [`(inst-call box-ref ,insts ,args)
         (infer-box-ref expr args env source expected reachable? insts)]
        [`(call ,name ,args) #:when (memq name '(put take swap peek))
         (infer-heap-op expr name args env source expected reachable? '())]
        [`(inst-call ,name ,insts ,args) #:when (memq name '(put take swap peek))
         (infer-heap-op expr name args env source expected reachable? insts)]
        [(or `(call ,name ,args) `(inst-call ,name ,_ ,args))
         (define call-insts (match form [`(inst-call ,_ ,is ,_) is] [_ '()]))
         (define-values (inputs outputs) (signature-parts (call-signature expr name source reachable? call-insts)))
         (unless (= (length inputs) (length args))
           (raise-syntax-error 'pre-racket
                               (format "~a: expected ~a argument(s), got ~a"
                                       name (length inputs) (length args))
                               source))
         (define op (hash-ref operations name #f))
         (define unpack-op? (and op (eq? (nominal-operation-action op) 'unpack)))
         (cond
           [(and unpack-op? (= (length args) 1) (= (length inputs) 1))
            (define arg (car args))
            (define context (format "~a argument 1" name))
            (define got (infer-single arg context #f reachable?))
            (cond
              [(or (eq? got 'dead) (dead-expr? arg))
               (hash-set! dead expr #t)
               'dead]
              [else
               (define resolved-got (resolve got))
               (match resolved-got
                 [`(View ,inner)
                  (unify! (car inputs) inner (expression-source arg) context)
                  (map (λ (o) (view-project (resolve o))) outputs)]
                 [_
                  (unify! (car inputs) got (expression-source arg) context)
                  outputs])])]
           [else
            (define call-hints (collect-hints expected outputs))
            (define any-dead?
              (for/fold ([dead? #f]) ([arg (in-list args)] [want (in-list inputs)] [index (in-naturals 1)])
                (define context (format "~a argument ~a" name index))
                (define got (infer-single arg context (apply-hints want call-hints) (and reachable? (not dead?))))
                (unless (eq? got 'dead)
                  (unify! want got (expression-source arg) context))
                (or dead? (dead-expr? arg))))
            (cond
              [any-dead?
               (hash-set! dead expr #t)
               'dead]
              [else outputs])])]
        [`(values ,args)
         (define wants (if (and (list? expected) (= (length expected) (length args)))
                           expected
                           (make-list (length args) #f)))
         (define-values (got-rev any-dead?)
           (for/fold ([acc '()] [dead? #f]) ([arg (in-list args)] [want (in-list wants)])
             (define got (infer-single arg "values component" want (and reachable? (not dead?))))
             (values (cons got acc) (or dead? (dead-expr? arg)))))
         (define got-list (reverse got-rev))
         (when any-dead?
           (hash-set! dead expr #t))
         (if (or any-dead? (memq 'dead got-list)) 'dead got-list)]
        [`(values-at ,tag ,args)
         (cond
           [(not expected)
            (raise-syntax-error 'pre-racket
                                (format "values-at ~a: cannot infer sum type; use (ann (values-at ~a ...) (⊕ ...))"
                                        tag tag)
                                source)]
           [(and (= (length expected) 1) (unknown? (resolve (car expected))))
            (raise-syntax-error 'pre-racket
                                (format "values-at ~a: cannot infer sum type; use (ann (values-at ~a ...) (⊕ ...))"
                                        tag tag)
                                source)]
           [(and (= (length expected) 1) (eq? (resolve (car expected)) '0))
            (raise-syntax-error 'pre-racket "cannot construct a value of uninhabited type 0" source)]
           [(and (= (length expected) 1)
                 (let ([t (resolve (car expected))])
                   (and (exact-nonnegative-integer? t) (>= t 2) t)))
            => (λ (n)
                 (unless (< tag n)
                   (raise-syntax-error 'pre-racket
                                       (format "values-at tag ~a out of range for ~a-arm sum ~s"
                                               tag n n)
                                       source))
                 (unless (null? args)
                   (raise-syntax-error 'pre-racket
                                       (format "values-at ~a: expected 0 payload value(s), got ~a"
                                               tag (length args))
                                       source))
                 (list n))]
           [(and (= (length expected) 1)
                 (match (resolve (car expected)) [`(⊕ ,arms ...) arms] [_ #f]))
            => (λ (arms)
                 (define target (resolve (car expected)))
                 (unless (< tag (length arms))
                   (raise-syntax-error 'pre-racket
                                       (format "values-at tag ~a out of range for ~a-arm sum ~s"
                                               tag (length arms) (type-datum target))
                                       source))
                 (define arm-types (unpack-channel-type (list-ref arms tag)))
                 (unless (= (length args) (length arm-types))
                   (raise-syntax-error 'pre-racket
                                       (format "values-at ~a: expected ~a payload value(s), got ~a"
                                               tag (length arm-types) (length args))
                                       source))
                 (define any-dead?
                   (for/fold ([dead? #f]) ([arg (in-list args)] [want (in-list arm-types)] [index (in-naturals 1)])
                     (define context (format "values-at ~a payload ~a" tag index))
                     (define got (infer-single arg context want (and reachable? (not dead?))))
                     (unless (eq? got 'dead)
                       (unify! want got (expression-source arg) context))
                     (or dead? (dead-expr? arg))))
                 (cond
                   [any-dead?
                    (hash-set! dead expr #t)
                    'dead]
                   [else (list target)]))]
           [else
            (define target-types (map resolve expected))
            (unless (zero? tag)
              (define target-datum
                (match target-types
                  ['() '1]
                  [(list t) (type-datum t)]
                  [ts `(⊗ ,@(map type-datum ts))]))
              (raise-syntax-error 'pre-racket
                                  (format "values-at tag ~a out of range for 1-arm type ~s"
                                          tag target-datum)
                                  source))
            (unless (= (length args) (length target-types))
              (raise-syntax-error 'pre-racket
                                  (format "values-at 0: expected ~a payload value(s), got ~a"
                                          (length target-types) (length args))
                                  source))
            (define any-dead?
              (for/fold ([dead? #f]) ([arg (in-list args)] [want (in-list target-types)] [index (in-naturals 1)])
                (define context (format "values-at 0 payload ~a" index))
                (define got (infer-single arg context want (and reachable? (not dead?))))
                (unless (eq? got 'dead)
                  (unify! want got (expression-source arg) context))
                (or dead? (dead-expr? arg))))
            (cond
              [any-dead?
               (hash-set! dead expr #t)
               'dead]
              [else target-types])])]
        [`(ann ,value ,type)
         (define annotated (substitute-type type rigid-types))
         (define want-types (unpack-channel-type annotated))
         (define got-types (infer value env want-types reachable?))
         (unless (or (eq? got-types 'dead) (dead-expr? value))
           (unify-results! want-types got-types source "ann"))
         (when (dead-expr? value)
           (hash-set! dead expr #t))
         want-types]
        [`(view ,frozen-pairs ,body)
         (define-values (body-env next-frozen)
           (for/fold ([e env] [f (current-frozen)]) ([pair (in-list frozen-pairs)])
             (match-define (cons inner outer) pair)
             (when (set-member? f outer)
               (raise-syntax-error 'pre-racket
                                   (format "cannot access frozen binding inside view: ~a" (binding-name outer))
                                   (binding-source outer)))
             (define outer-ty (resolve (hash-ref env outer)))
             (when (contains-view? outer-ty)
               (raise-syntax-error 'pre-racket
                                   (format "view: cannot re-view binding ~a of View type ~s"
                                           (binding-name outer) (type-datum outer-ty))
                                   (binding-source outer)))
             (values (hash-set (hash-remove e outer) inner (view-project outer-ty))
                     (set-add f outer))))
         (define body-types
           (parameterize ([current-frozen next-frozen])
             (infer body body-env expected reachable?)))
         (cond
           [(or (eq? body-types 'dead) (dead-expr? body))
            (hash-set! dead expr #t)
            'dead]
           [else
            (set! view-exits (cons (list expr body-types source reachable?) view-exits))
            (for ([t (in-list body-types)])
              (define rt (resolve t))
              (when (contains-view? rt)
                (raise-syntax-error 'pre-racket
                                    (format "view: result type cannot contain View, got ~s" (type-datum rt))
                                    source)))
            body-types])]
        [`(if ,test ,yes ,no)
         (define cond-type (infer-single test "if condition" 'Boolean reachable?))
         (unless (eq? cond-type 'dead)
           (unify! 'Boolean cond-type (expression-source test) "if condition"))
         (define branch-reachable? (and reachable? (not (dead-expr? test))))
         (define yes-types (infer yes env expected branch-reachable?))
         (define yes-live (if (dead-expr? yes) 'dead yes-types))
         (define no-expected (combine-expected yes-live expected))
         (define no-types (infer no env no-expected branch-reachable?))
         (define no-live (if (dead-expr? no) 'dead no-types))
         (cond
           [(dead-expr? test)
            (hash-set! dead expr #t)
            'dead]
           [else
            (when (and (dead-expr? yes) (dead-expr? no))
              (hash-set! dead expr #t))
            (merge-branch-types yes-live no-live source "if branch result")])]
        [`(match/enum ,ebox-binder ,scrutinee ,arms)
         (define scrutinee-type (infer-single scrutinee "match/enum scrutinee" #f reachable?))
         (infer-match expr ebox-binder scrutinee scrutinee-type arms env source expected reachable?)]
        [`(match/values-at ,scrutinee ,arms)
         (define scrutinee-types (infer scrutinee env #f reachable?))
         (infer-match-variant expr scrutinee scrutinee-types arms env source expected reachable? #t)]
        [`(match/values ,scrutinee ,arms)
         (define scrutinee-types (infer scrutinee env #f reachable?))
         (infer-match-variant expr scrutinee scrutinee-types arms env source expected reachable? #f)]
        [`(let-values ,bindings ,rhs ,body)
         (define rhs-values (infer rhs env #f reachable?))
         (cond
           [(or (eq? rhs-values 'dead) (dead-expr? rhs))
            (hash-set! dead expr #t)
            (define dead-env
              (if (and (list? rhs-values) (= (length bindings) (length rhs-values)))
                  (for/fold ([env env]) ([binder (in-list bindings)] [type (in-list rhs-values)])
                    (hash-set env binder type))
                  (for/fold ([env env]) ([binder (in-list bindings)])
                    (hash-set env binder (unknown)))))
            (infer body dead-env expected #f)
            'dead]
           [else
            (unless (= (length bindings) (length rhs-values))
              (raise-syntax-error 'pre-racket
                                  (format "let-values pattern: expected ~a value(s), got ~a"
                                          (length bindings) (length rhs-values))
                                  source))
            (define body-types
              (infer body
                     (for/fold ([env env]) ([binder (in-list bindings)] [type (in-list rhs-values)])
                       (hash-set env binder type))
                     expected reachable?))
            (when (dead-expr? body)
              (hash-set! dead expr #t))
            body-types])]))
    (when (eq? types 'dead)
      (hash-set! dead expr #t))
    (hash-set! results expr (if (and (eq? types 'dead) expected) expected types))
    (when reachable?
      (set! expressions (cons expr expressions)))
    types)

  (define (infer-box-ref expr args env source expected reachable? [insts '()])
    (define (infer-single arg context [want #f] [arg-reachable? reachable?])
      (match (infer arg env (and want (list want)) arg-reachable?)
        ['dead 'dead]
        [(list type) type]
        [types (raise-syntax-error 'pre-racket
                                   (format "~a: expected 1 value, got ~a" context (length types))
                                   (expression-source arg))]))
    (unless (= (length args) 1)
      (raise-syntax-error 'pre-racket (format "box-ref: expected 1 argument(s), got ~a" (length args)) source))
    (define elem-var (unknown))
    (define remaining-params 1)
    (for ([inst (in-list insts)])
      (match-define (list idx raw-type inst-source) inst)
      (when (zero? remaining-params)
        (raise-syntax-error 'pre-racket "inst-at: box-ref has no remaining type parameters" inst-source))
      (unless (< idx remaining-params)
        (raise-syntax-error 'pre-racket
                            (format "inst-at: type parameter index ~a out of range for box-ref (~a remaining)"
                                    idx remaining-params)
                            inst-source))
      (define inst-type (substitute-type raw-type rigid-types))
      (check-box-ref-payload! inst-type inst-source)
      (unify! elem-var inst-type inst-source "box-ref inst-at")
      (set! remaining-params (sub1 remaining-params)))
    (define handle-arg (car args))
    (define handle-type (infer-single handle-arg "box-ref argument 1" #f reachable?))
    (define handle-dead? (dead-expr? handle-arg))
    (unless (eq? handle-type 'dead)
      (define resolved-handle (resolve handle-type))
      (match resolved-handle
        [`(View (EBox ,_))
         (raise-syntax-error 'pre-racket
                             (format "box-ref: cannot dereference View of Empty-Boxof ~s"
                                     (type-datum resolved-handle))
                             (expression-source handle-arg))]
        [_ (void)])
      (unify! `(View (Box ,elem-var)) handle-type (expression-source handle-arg) "box-ref argument 1"))
    (define resolved-elem (resolve elem-var))
    (when (and (not handle-dead?) (not (unknown? resolved-elem)))
      (check-box-ref-payload! resolved-elem source))
    (set! instances (cons (list expr 'box-ref source elem-var 'BoxRef reachable?) instances))
    (cond
      [handle-dead?
       (hash-set! dead expr #t)
       'dead]
      [else
       (unpack-channel-type (view-project resolved-elem))]))

  (define (infer-heap-op expr name args env source expected reachable? [insts '()])
    (when (and (eq? (current-pre-racket-tier) 'kernel) (memq name '(swap peek)))
      (raise-syntax-error 'pre-racket
                          (format "~a is not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket" name)
                          source))
    (define (infer-single arg context [want #f] [arg-reachable? reachable?])
      (match (infer arg env (and want (list want)) arg-reachable?)
        ['dead 'dead]
        [(list type) type]
        [types (raise-syntax-error 'pre-racket
                                   (format "~a: expected 1 value, got ~a" context (length types))
                                   (expression-source arg))]))
    (define (channel-from-list ts)
      (match ts
        ['() '1]
        [(list single) single]
        [_ `(⊗ ,@ts)]))
    (define elem-var (unknown))
    (define remaining-params 1)
    (for ([inst (in-list insts)])
      (match-define (list idx raw-type inst-source) inst)
      (when (zero? remaining-params)
        (raise-syntax-error 'pre-racket (format "inst-at: ~a has no remaining type parameters" name) inst-source))
      (unless (< idx remaining-params)
        (raise-syntax-error 'pre-racket
                            (format "inst-at: type parameter index ~a out of range for ~a (~a remaining)"
                                    idx name remaining-params)
                            inst-source))
      (define inst-type (substitute-type raw-type rigid-types))
      (if (eq? name 'peek)
          (check-peek-payload! inst-type inst-source)
          (check-stack-payload! name inst-type inst-source))
      (unify! elem-var inst-type inst-source (format "~a inst-at" name))
      (set! remaining-params (sub1 remaining-params)))
    (define (record-heap-instance! kind)
      (set! instances (cons (list expr name source elem-var kind reachable?) instances)))
    (case name
      [(put swap)
       (define handle-ctor (if (eq? name 'put) 'EBox 'Box))
       (when (null? args)
         (raise-syntax-error 'pre-racket (format "~a: expected at least 1 argument, got 0" name) source))
       (define expected-elem
         (match expected
           [(cons `(Box ,t) _) (resolve t)]
           [_ #f]))
       (define handle-arg (car args))
       (define handle-hint (and expected-elem `(,handle-ctor ,expected-elem)))
       (define handle-type (infer-single handle-arg (format "~a argument 1" name) handle-hint reachable?))
       (define handle-dead? (dead-expr? handle-arg))
       (unless (eq? handle-type 'dead)
         (unify! `(,handle-ctor ,elem-var) handle-type (expression-source handle-arg)
                 (format "~a argument 1" name)))
       (define resolved-elem (resolve elem-var))
       (when (and (not handle-dead?) (not (unknown? resolved-elem)))
         (check-stack-payload! name resolved-elem source))
       (define payload-args (cdr args))
       (define any-dead?
         (cond
           [(not (unknown? resolved-elem))
            (define want-payloads (unpack-channel-type resolved-elem))
            (unless (= (length payload-args) (length want-payloads))
              (raise-syntax-error 'pre-racket
                                  (format "~a: expected ~a argument(s), got ~a"
                                          name (add1 (length want-payloads)) (length args))
                                  source))
            (define expected-payloads
              (and expected-elem (not (unknown? expected-elem)) (stack-type? expected-elem)
                   (unpack-channel-type expected-elem)))
            (define hint-payloads (combine-expected want-payloads expected-payloads))
            (for/fold ([d handle-dead?]) ([arg (in-list payload-args)]
                                          [want (in-list want-payloads)]
                                          [hint (in-list hint-payloads)]
                                          [index (in-naturals 2)])
              (define context (format "~a argument ~a" name index))
              (define got (infer-single arg context hint (and reachable? (not d))))
              (unless (eq? got 'dead)
                (unify! want got (expression-source arg) context))
              (or d (dead-expr? arg)))]
           [else
            (define hint-payloads
              (if (and expected-elem (not (unknown? expected-elem)) (stack-type? expected-elem))
                  (let ([ps (unpack-channel-type expected-elem)])
                    (if (= (length ps) (length payload-args))
                        ps
                        (make-list (length payload-args) #f)))
                  (make-list (length payload-args) #f)))
            (define-values (got-rev dead?)
              (for/fold ([acc '()] [d handle-dead?])
                        ([arg (in-list payload-args)]
                         [hint (in-list hint-payloads)]
                         [index (in-naturals 2)])
                (define context (format "~a argument ~a" name index))
                (define got (infer-single arg context hint (and reachable? (not d))))
                (values (cons got acc) (or d (dead-expr? arg)))))
            (unless (memq 'dead got-rev)
              (define inferred (channel-from-list (reverse got-rev)))
              (unify! elem-var inferred
                      (if (pair? payload-args) (expression-source (car payload-args)) source)
                      (format "~a argument 2" name)))
            dead?]))
       (when (and any-dead? (not handle-dead?)
                  expected-elem (not (unknown? expected-elem)) (stack-type? expected-elem))
         (set! fallbacks (cons (cons elem-var expected-elem) fallbacks)))
       (record-heap-instance! 'Stack)
       (cond
         [any-dead?
          (hash-set! dead expr #t)
          'dead]
         [(eq? name 'put)
          (list `(Box ,elem-var))]
         [else
          (cons `(Box ,elem-var) (unpack-channel-type (resolve elem-var)))])]
      [(take peek)
       (unless (= (length args) 1)
         (raise-syntax-error 'pre-racket (format "~a: expected 1 argument(s), got ~a" name (length args)) source))
       (define handle-arg (car args))
       (define expected-elem
         (match expected
           [(cons `(,(? (λ (c) (eq? c (if (eq? name 'take) 'EBox 'Box)))) ,t) _) (resolve t)]
           [_ #f]))
       (define handle-type
         (infer-single handle-arg (format "~a argument 1" name)
                       (and expected-elem `(Box ,expected-elem)) reachable?))
       (define handle-dead? (dead-expr? handle-arg))
       (unless (eq? handle-type 'dead)
         (unify! `(Box ,elem-var) handle-type (expression-source handle-arg)
                 (format "~a argument 1" name)))
       (define resolved-elem (resolve elem-var))
       (when (and (not handle-dead?) (not (unknown? resolved-elem)))
         (cond
           [(eq? name 'peek)
            (when (or (not (stack-type? resolved-elem)) (not (unresolved? resolved-elem)))
              (check-peek-payload! resolved-elem (expression-source handle-arg)))]
           [else
            (check-stack-payload! name resolved-elem source)]))
       (record-heap-instance! (if (eq? name 'peek) 'Peek 'Stack))
       (cond
         [handle-dead?
          (hash-set! dead expr #t)
          'dead]
         [else
          (define out-handle (if (eq? name 'take) `(EBox ,elem-var) `(Box ,elem-var)))
          (cons out-handle (unpack-channel-type resolved-elem))])]))

  (define-values (inputs outputs) (signature-parts (substitute-type arrow rigid-types)))
  (define env (for/hasheq ([param (in-list params)] [type (in-list inputs)])
                (values param type)))
  (define body-types (infer body env outputs #t))
  (unless (dead-expr? body)
    (unify-results! outputs body-types (expression-source body) (format "~a return" name)))
  ;; Apply dead-path contextual layout fallbacks only to holes left unresolved by live constraints,
  ;; leaving any hole with conflicting dead-path hints unresolved so an explicit annotation is required.
  (define fallback-candidates (make-hasheq))
  (for ([fallback (in-list (reverse fallbacks))])
    (collect-fallback-candidates! fallback-candidates (car fallback) (cdr fallback)))
  (for ([(var candidate) (in-hash fallback-candidates)]
        #:unless (or (eq? candidate 'conflict) (occurs? var candidate)))
    (hash-set! links var candidate))
  ;; Check producers before expressions that consume or forward their results.
  (for ([expr (in-list (reverse expressions))])
    (define raw (hash-ref results expr))
    (unless (eq? raw 'dead)
      (define types (map resolve raw))
      (when (and (not (dead-expr? expr)) (ormap unresolved? types))
        (define message
          (match (expression-form expr)
            [(or `(call ebox ()) `(inst-call ebox ,_ ()))
             "ebox: cannot infer the element type and its static layout; use (ann (ebox) (EBox T))"]
            [(or `(call ,name ()) `(inst-call ,name ,_ ()))
             #:when (let ([op (hash-ref operations name #f)])
                      (and op (eq? (nominal-operation-action op) 'construct)))
             (match-define `((Box (,head ,args ...))) types)
             (format "~a: cannot infer enum type arguments; use an annotation such as ~s"
                     name `(ann (,name) (Box (,(nominal-name head) ,@(make-list (length args) 'i32)))))]
            [(or `(call ,name ,_) `(inst-call ,name ,_ ,_)) (format "~a: cannot infer the result type" name)]
            [_ "cannot infer the expression type"]))
        (raise-syntax-error 'pre-racket message (expression-source expr)))
      (hash-set! results expr types)))
  ;; Re-verify all reachable view exit types after full unification.
  (for ([exit (in-list (reverse view-exits))])
    (match-define (list view-expr body-types view-source view-reachable?) exit)
    (when (and view-reachable? (not (dead-expr? view-expr)))
      (for ([t (in-list body-types)])
        (define rt (resolve t))
        (when (contains-view? rt)
          (raise-syntax-error 'pre-racket
                              (format "view: result type cannot contain View, got ~s" (type-datum rt))
                              view-source)))))
  ;; A variable can be inferred through a handle without ever appearing by value.
  ;; Check the original instantiations after unification has resolved their links.
  (for ([instance (in-list (reverse instances))])
    (match-define (list call-expr callee source variable kind inst-reachable?) instance)
    (define type (resolve variable))
    (unless (and (or (not inst-reachable?) (dead-expr? call-expr))
                 (unknown? type))
      (cond
        [(eq? kind 'Stack) (check-stack-payload! callee variable source)]
        [(eq? kind 'BoxRef) (check-box-ref-payload! type source)]
        [(eq? kind 'Peek) (check-peek-payload! type source)]
        ;; Allocation and release quantify over objects with a static layout.
        [(memq callee '(ebox debox))
         (unless (type-layout type)
           (raise-syntax-error 'pre-racket (format "~a: expected an object with a static layout, got ~s"
                                            callee (type-datum type)) source))]
        [(eq? kind 'Copy) (check-copy! callee type source)]
        [else
         (unless (word-type? type)
           (raise-syntax-error 'pre-racket
                               (format "~a: type parameter requires a Word, got ~s" callee (type-datum type))
                               source))])))
  inputs)

(define (check-linearity def inputs match-variants results resolved-matches)
  (define (dead? state) (eq? state 'dead))
  (define linear-binders (mutable-seteq))

  (define (available-add available binders types)
    (for/fold ([available available])
              ([binder (in-list binders)] [type (in-list types)] #:unless (unrestricted-type? type))
      (set-add! linear-binders binder)
      (set-add available binder)))

  (define (show-bindings binders)
    (define names (sort (map binding-name (set->list binders)) symbol<?))
    (if (null? names) "(none)" (string-join (map symbol->string names) ", ")))

  (define (check-exit available binders)
    (for ([binder (in-list binders)] #:when (set-member? available binder))
      (raise-syntax-error 'pre-racket
                          (format "unused linear binding: ~a" (binding-name binder))
                          (binding-source binder))))

  (define (merge-arms states error-message)
    (for/fold ([expected 'dead]) ([entry (in-list states)])
      (match-define (cons state arm-source) entry)
      (cond
        [(dead? state) expected]
        [(dead? expected) state]
        [(set=? expected state) expected]
        [else (raise-syntax-error 'pre-racket error-message arm-source)])))

  (define (use expr state)
    (if (dead? state)
        'dead
        (let ()
          (match-define (expression form source) expr)
          (match form
            [(or `(const ,_) `(bool ,_)) state]
            [`(var ,binder)
             (cond
               [(unrestricted-type? (car (hash-ref results expr))) state]
               [(set-member? state binder) (set-remove state binder)]
               [else
                (raise-syntax-error 'pre-racket
                                    (format "linear binding already consumed: ~a" (binding-name binder))
                                    source)])]
            [`(ann ,value ,_) (use value state)]
            [`(view ,frozen-pairs ,body)
             (define-values (inner-state frozen-linear)
               (for/fold ([st state] [fl (seteq)]) ([pair (in-list frozen-pairs)])
                 (match-define (cons _inner outer) pair)
                 (cond
                   [(not (set-member? linear-binders outer))
                    (values st fl)]
                   [(set-member? st outer)
                    (values (set-remove st outer) (set-add fl outer))]
                   [else
                    (raise-syntax-error 'pre-racket
                                        (format "linear binding already consumed: ~a" (binding-name outer))
                                        (binding-source outer))])))
             (define after-body (use body inner-state))
             (if (dead? after-body)
                 'dead
                 (set-union after-body frozen-linear))]
            [(or `(call ,_ ,args) `(inst-call ,_ ,_ ,args) `(values ,args) `(values-at ,_ ,args))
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
                    'pre-racket
                    (format "if branches consume different linear bindings; then only: ~a; else only: ~a"
                            (show-bindings (set-subtract after-no after-yes))
                            (show-bindings (set-subtract after-yes after-no)))
                    source)])])]
            [`(match/enum ,ebox-binder ,scrutinee ,arms)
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
                (merge-arms arm-states "match/enum branches consume different outer linear bindings")])]
            [(or `(match/values-at ,scrutinee ,arms) `(match/values ,scrutinee ,arms))
             (define after-scrutinee (use scrutinee state))
             (define resolved-arms (hash-ref resolved-matches expr arms))
             (cond
               [(dead? after-scrutinee) 'dead]
               [(null? resolved-arms) 'dead]
               [else
                (define scrutinee-types (hash-ref results scrutinee))
                (define arm-states
                  (for/list ([arm (in-list resolved-arms)])
                    (match-define (variant-arm tag binders body arm-source) arm)
                    (define field-types
                      (match scrutinee-types
                        [`((⊕ ,sum-arms ...)) (unpack-channel-type (list-ref sum-arms tag))]
                        [(list (? exact-nonnegative-integer?)) '()]
                        [ts ts]))
                    (define (flatten-pattern-leaves pats types)
                      (append*
                       (for/list ([pat (in-list pats)] [type (in-list types)])
                         (match pat
                           [(? binding?) (list (cons pat type))]
                           [(struct-pattern _ sub-pats _)
                            (define-values (viewing? inner)
                              (match type
                                [`(View ,inner) (values #t inner)]
                                [_ (values #f type)]))
                            (define raw-sub-types (nominal-instantiated-fields (car inner) (cdr inner)))
                            (define sub-types (if viewing? (map view-project raw-sub-types) raw-sub-types))
                            (flatten-pattern-leaves sub-pats sub-types)]))))
                    (define leaf-pairs (flatten-pattern-leaves binders field-types))
                    (define leaf-binders (map car leaf-pairs))
                    (define leaf-types (map cdr leaf-pairs))
                    (define after-body (use body (available-add after-scrutinee leaf-binders leaf-types)))
                    (unless (dead? after-body)
                      (check-exit after-body leaf-binders))
                    (cons after-body arm-source)))
                (merge-arms arm-states "match/values-at branches consume different outer linear bindings")])]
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
