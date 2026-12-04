#lang racket/base

(require racket/list racket/match)

(provide normalize-type normalize-stack-type normalize-signature normalize-scheme normalize-binders
         scheme-parts signature-parts substitute-type instantiate-signature
         (struct-out unknown) (struct-out rigid) (struct-out layout)
         (struct-out nominal) reserved-forms reserved-name?
         word-type? copyable-type? scalar-type? kind-allows?
         type-layout fixed-slot-layout? type-slots unpack-channel-type type-datum)

;; Both forms of type variable range over Word types.
(struct unknown ())
(struct rigid (name kind))
(struct layout (size align offsets) #:transparent)

;; A nominal application is a list headed by its module-local descriptor.
;; Keeping fields out of the descriptor makes recursive types finite terms.
(struct nominal (name bindings layout))

(define reserved-forms
  '(let let* let-values let*-values values begin if ann ⊗ ⊕ : define define-syntax syntax-rules
        struct enum match variant match/variant absurd))

(define (reserved-name? name)
  (or (memq name reserved-forms)
      (memq name '(i32 Box EBox Struct ⊸ ∀ Type Word Copy ebox debox put take swap peek + - <))))

(define (kind? kind)
  (memq kind '(Type Word Copy)))

;; A handle's representation is independent of its pointee's layout.
;; Additive zero 0 and multi-branch sums (⊕ ...) are not Word types.
(define (word-type? type [names '()])
  (match type
    [(or 'i32 `(Box ,_) `(EBox ,_) (? unknown?) (rigid _ (? kind?))) #t]
    [(? symbol? name) (and (memq name names) #t)]
    [_ #f]))

;; Concrete copyability is separate from the Word-sized [t : Copy] quantifier.
(define (copyable-type? type)
  (match type
    [(or 'i32 '0 '1 (rigid _ 'Copy)) #t]
    [`(⊗ ,parts ...) (andmap copyable-type? parts)]
    [`(⊕ ,arms ...) (andmap copyable-type? arms)]
    [_ #f]))

(define (scalar-type? type)
  (eq? type 'i32))

;; Quantifier [t : Copy] means copyable AND 1 Word; Type/Word mean 1 Word.
(define (kind-allows? kind type)
  (if (eq? kind 'Copy)
      (and (word-type? type) (copyable-type? type))
      (word-type? type)))

(define (type-datum type)
  (match type
    [(rigid name _) name]
    [(? unknown?) '?]
    [`(,(? nominal? head)) (nominal-name head)]
    [`(,(? nominal? head) ,args ...) `(,(nominal-name head) ,@(map type-datum args))]
    [`(,head ,args ...) `(,head ,@(map type-datum args))]
    [_ type]))

(define (type-layout type [names '()])
  (match type
    [`(,(? nominal? head) ,_ ...) (nominal-layout head)]
    [_ (and (word-type? type names) (layout 4 4 '()))]))

(define (fixed-slot-layout? type)
  (match (type-layout type)
    [(layout 4 4 _) #t]
    [_ #f]))

(define (type-slots type [names '()])
  (match type
    [(or '0 '1) 0]
    [`(⊗ ,parts ...) (for/sum ([part (in-list parts)]) (type-slots part names))]
    [`(⊕ ,arms ...)
     (add1 (for/fold ([m 0]) ([arm (in-list arms)]) (max m (type-slots arm names))))]
    [_
     (unless (word-type? type names)
       (raise-argument-error 'type-slots "stack-passable type" type))
     1]))

(define (unpack-channel-type type)
  (match type
    ['1 '()]
    [`(⊗ ,parts ...) parts]
    [_ (list type)]))

(define (make-signature inputs outputs)
  `(⊸ (⊗ ,@inputs) (⊗ ,@outputs)))

(define (normalize-value-type datum bindings nominals source)
  (define (normalize datum) (normalize-value-type datum bindings nominals source))
  (define (nominal-instance head args)
    (define parameters (nominal-bindings head))
    (unless (= (length parameters) (length args))
      (raise-syntax-error 'chu
                          (format "~a expects ~a type argument(s), got ~a"
                                  (nominal-name head) (length parameters) (length args)) source))
    (for ([arg (in-list args)] [parameter (in-list parameters)])
      (match-define `(,_ : ,kind) parameter)
      (define abstract (and (symbol? arg) (assq arg bindings)))
      (define kind-type (if abstract (rigid arg (caddr abstract)) arg))
      (unless (kind-allows? kind kind-type)
        (raise-syntax-error 'chu
                            (format "~a requires a ~a type argument, got ~s"
                                    (nominal-name head) (if (eq? kind 'Type) 'Word kind) (type-datum arg))
                            source)))
    (cons head args))
  (match datum
    ['i32 'i32]
    [(? symbol? name) #:when (assq name bindings) name]
    [`(,constructor ,element) #:when (memq constructor '(Box EBox))
     `(,constructor ,(normalize element))]
    [(? symbol? name) #:when (hash-has-key? nominals name)
     (nominal-instance (hash-ref nominals name) '())]
    [`(,name ,args ...) #:when (hash-has-key? nominals name)
     (define head (hash-ref nominals name))
     (when (null? (nominal-bindings head))
       (raise-syntax-error 'chu (format "write the monomorphic type ~a without parentheses" name) source))
     (nominal-instance head (map normalize args))]
    [_ (raise-syntax-error 'chu "expected i32, (Box T), (EBox T), a declared structure type, or a bound type variable"
                           source)]))

(define (normalize-word-type datum bindings nominals source)
  (define type (normalize-value-type datum bindings nominals source))
  (unless (word-type? type (map car bindings))
    (raise-syntax-error 'chu (format "expected a Word type, got ~s; pass aggregates by handle" (type-datum type))
                        source))
  type)

(define (normalize-arm-datum datum bindings nominals source)
  (match datum
    ['1 '1]
    [`(⊗) '1]
    [`(⊗ ,single) (normalize-arm-datum single bindings nominals source)]
    [`(⊗ ,parts ...)
     `(⊗ ,@(map (λ (part) (normalize-stack-datum part bindings nominals source)) parts))]
    [_ (normalize-stack-datum datum bindings nominals source)]))

(define (normalize-stack-datum datum bindings nominals source)
  (match datum
    ['0 '0]
    [`(⊕) '0]
    [`(⊕ ,single) (normalize-arm-datum single bindings nominals source)]
    [`(⊕ ,arms ...)
     `(⊕ ,@(map (λ (arm) (normalize-arm-datum arm bindings nominals source)) arms))]
    [_ (normalize-word-type datum bindings nominals source)]))

(define (normalize-type source [bindings '()] [nominals (hasheq)])
  (normalize-word-type (syntax->datum source) bindings nominals source))

(define (normalize-stack-type source [bindings '()] [nominals (hasheq)])
  (normalize-stack-datum (syntax->datum source) bindings nominals source))

(define (normalize-signature source [bindings '()] [nominals (hasheq)])
  (define (normalize-value datum) (normalize-stack-datum datum bindings nominals source))
  (match (syntax->datum source)
    [`(⊸ ,args ... ,result)
     (define inputs
       (match args
         ['(1) '()]
         [`((⊗ ,parts ...)) parts]
         [_ args]))
     (define outputs
       (match result
         ['1 '()]
         [`(⊗ ,parts ...) parts]
         [_ (list result)]))
     (make-signature (map normalize-value inputs) (map normalize-value outputs))]
    [_ (raise-syntax-error 'chu "expected (⊸ Arg ... Ret)" source)]))

(define (normalize-binders parameters)
  (define binders (syntax->list parameters))
  (unless binders (raise-syntax-error 'chu "expected a list of type parameters" parameters))
  (define bindings
    (for/list ([binder (in-list binders)])
      (match (syntax->datum binder)
        [(? symbol? name) `(,name : Type)]
        [(and binding `(,(? symbol?) : ,(? kind?))) binding]
        [_ (raise-syntax-error 'chu "expected a type variable or a Type, Word, or Copy binding" binder)])))
  (define names (map car bindings))
  (define duplicate (check-duplicates names))
  (when duplicate
    (raise-syntax-error 'chu (format "duplicate type variable: ~a" duplicate) parameters))
  (for ([name (in-list names)] #:when (reserved-name? name))
    (raise-syntax-error 'chu (format "reserved type name: ~a" name) parameters))
  bindings)

(define (normalize-scheme source [nominals (hasheq)])
  (match (syntax->list source)
    [`(,head ,parameters ,arrow) #:when (eq? (syntax-e head) '∀)
     (define bindings (normalize-binders parameters))
     `(∀ ,bindings ,(normalize-signature arrow bindings nominals))]
    [_ `(∀ () ,(normalize-signature source '() nominals))]))

(define (signature-parts type)
  (match type
    [`(⊸ (⊗ ,inputs ...) (⊗ ,outputs ...)) (values inputs outputs)]
    [_ (raise-argument-error 'signature-parts "(⊸ (⊗ ...) (⊗ ...))" type)]))

(define (scheme-parts scheme)
  (match scheme
    [`(∀ ,(and bindings (list `(,(? symbol?) : ,(? kind?)) ...)) ,arrow)
     (values bindings arrow)]
    [_ (raise-argument-error 'scheme-parts
                             "(∀ ([variable : kind] ...) (⊸ (⊗ ...) (⊗ ...)))" scheme)]))

(define (substitute-type type substitutions)
  (let substitute ([type type])
    (match type
      [(or 'i32 '0 '1) type]
      [(? symbol? name)
       (hash-ref substitutions name
                 (λ ()
                   (raise-arguments-error 'substitute-type "unbound type variable"
                                          "variable" name)))]
      [`(,constructor ,types ...) `(,constructor ,@(map substitute types))])))

(define (instantiate-signature scheme fresh-type)
  (define-values (bindings arrow) (scheme-parts scheme))
  (define-values (_inputs _outputs) (signature-parts arrow))
  (substitute-type arrow (for/hasheq ([binding (in-list bindings)])
                           (match-define `(,name : ,kind) binding)
                           (values name (fresh-type kind)))))
