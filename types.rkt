#lang racket/base

(require racket/list racket/match)

(provide normalize-type normalize-stack-type normalize-signature normalize-scheme normalize-binders
         scheme-parts signature-parts substitute-type instantiate-signature
         (struct-out unknown) (struct-out rigid) (struct-out layout)
         (struct-out nominal) reserved-forms reserved-name?
         word-type? stack-type? copyable-type? scalar-type? kind-allows?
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

;; Valid stack channel types (Word, 0, 1, ⊗, ⊕; excludes nominal aggregates).
(define (channel-type? type [names '()])
  (match type
    [(or '0 '1) #t]
    [`(⊗ ,parts ...) (andmap (λ (part) (channel-type? part names)) parts)]
    [`(⊕ ,arms ...) (andmap (λ (arm) (channel-type? arm names)) arms)]
    [_ (word-type? type names)]))

(define (zero-factor? type)
  (match type
    ['0 #t]
    [`(⊗ ,parts ...) (ormap zero-factor? parts)]
    [_ #f]))

;; Stack-passable types valid for generalized Box/EBox value operations
;; (excludes 0, 0-factor products, and nominal aggregates).
(define (stack-type? type [names '()])
  (and (channel-type? type names)
       (not (zero-factor? type))))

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
    ['0 #f]
    ['1 (layout 4 4 '())]
    [`(⊗ ,_ ...)
     (and (stack-type? type names)
          (let ([slots (type-slots type names)])
            (layout (max 4 (* 4 slots)) 4 (for/list ([i (in-range slots)]) (* 4 i)))))]
    [`(⊕ ,_ ...)
     (and (stack-type? type names)
          (let ([slots (type-slots type names)])
            (layout (* 4 slots) 4 (for/list ([i (in-range slots)]) (* 4 i)))))]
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
     `(,constructor ,(normalize-object-datum element bindings nominals source))]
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

(define (normalize-channel-datum datum bindings nominals source)
  (match datum
    ['1 '1]
    [`(⊗) '1]
    [`(⊗ ,single) (normalize-channel-datum single bindings nominals source)]
    [`(⊗ ,parts ...)
     (define flat
       (append-map (λ (part)
                     (unpack-channel-type (normalize-channel-datum part bindings nominals source)))
                   parts))
     (match flat
       ['() '1]
       [(list single) single]
       [_ `(⊗ ,@flat)])]
    ['0 '0]
    [`(⊕) '0]
    [`(⊕ ,single) (normalize-channel-datum single bindings nominals source)]
    [`(⊕ ,arms ...)
     `(⊕ ,@(map (λ (arm) (normalize-channel-datum arm bindings nominals source)) arms))]
    [_ (normalize-word-type datum bindings nominals source)]))

(define (normalize-object-datum datum bindings nominals source)
  (define normalized
    (match datum
      [(? symbol? name) #:when (hash-has-key? nominals name)
       (normalize-value-type datum bindings nominals source)]
      [`(,name ,_ ...) #:when (hash-has-key? nominals name)
       (normalize-value-type datum bindings nominals source)]
      [_ (normalize-channel-datum datum bindings nominals source)]))
  (when (zero-factor? normalized)
    (raise-syntax-error 'chu
                        (format "Box and EBox cannot contain uninhabited type ~s" (type-datum normalized))
                        source))
  normalized)

(define (normalize-type source [bindings '()] [nominals (hasheq)])
  (normalize-word-type (syntax->datum source) bindings nominals source))

(define (normalize-stack-type source [bindings '()] [nominals (hasheq)])
  (normalize-channel-datum (syntax->datum source) bindings nominals source))

(define (normalize-signature source [bindings '()] [nominals (hasheq)])
  (define (normalize-channel datum) (normalize-channel-datum datum bindings nominals source))
  (match (syntax->datum source)
    [`(⊸ ,args ... ,result)
     (define inputs
       (append-map (λ (arg) (unpack-channel-type (normalize-channel arg))) args))
     (define outputs
       (unpack-channel-type (normalize-channel result)))
     (make-signature inputs outputs)]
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
