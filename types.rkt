#lang racket/base

(require racket/list racket/match)

(provide normalize-type normalize-signature normalize-scheme
         scheme-parts signature-parts substitute-type instantiate-signature
         (struct-out unknown) (struct-out rigid) (struct-out layout)
         word-type? copyable-type? type-layout fixed-slot-layout?)

;; Both forms of type variable range over Word types.
(struct unknown ())
(struct rigid (name kind))
(struct layout (size align offsets) #:transparent)

(define (kind? kind)
  (memq kind '(Type Word Copy)))

;; A handle's representation is independent of its pointee's layout.
(define (word-type? type [names '()])
  (match type
    [(or 'i32 `(Box ,_) `(Dest ,_) (? unknown?) (rigid _ (? kind?))) #t]
    [(? symbol? name) (and (memq name names) #t)]
    [_ #f]))

(define (copyable-type? type)
  (match type
    [(or 'i32 (rigid _ 'Copy)) #t]
    [_ #f]))

(define (type-layout type [names '()])
  (define (align-up offset alignment)
    (+ offset (modulo (- offset) alignment)))
  (match type
    [`(Struct ,left ,right)
     (define a (type-layout left names))
     (define b (type-layout right names))
     (and a b
          (let* ([alignment (max (layout-align a) (layout-align b))]
                 [second (align-up (layout-size a) (layout-align b))]
                 [size (align-up (+ second (layout-size b)) alignment)])
            (layout size alignment (list 0 second))))]
    [_ (and (word-type? type names) (layout 4 4 '()))]))

(define (fixed-slot-layout? type)
  (match (type-layout type)
    [(layout 4 4 _) #t]
    [_ #f]))

(define (make-signature inputs outputs)
  `(⊸ (⊗ ,@inputs) (⊗ ,@outputs)))

(define (normalize-value-type datum names source)
  (match datum
    ['i32 'i32]
    [(? symbol? name) #:when (memq name names) name]
    [`(,constructor ,element) #:when (memq constructor '(Box Dest))
     `(,constructor ,(normalize-value-type element names source))]
    [`(Struct ,left ,right)
     `(Struct ,(normalize-value-type left '() source) ,(normalize-value-type right '() source))]
    [_ (raise-syntax-error 'chu "expected i32, (Box T), (Dest T), (Struct T T), or a bound type variable"
                           source)]))

(define (normalize-word-type datum names source)
  (define type (normalize-value-type datum names source))
  (unless (word-type? type names)
    (raise-syntax-error 'chu (format "expected a Word type, got ~s; pass aggregates by handle" type)
                        source))
  type)

(define (normalize-type source [names '()])
  (normalize-word-type (syntax->datum source) names source))

(define (normalize-signature source [names '()])
  (define (normalize-value datum) (normalize-word-type datum names source))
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

(define (normalize-scheme source)
  (match (syntax->list source)
    [`(,head ,parameters ,arrow) #:when (eq? (syntax-e head) '∀)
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
     (for ([name (in-list names)] #:when (memq name '(i32 Box Dest Struct ⊗ ⊸ ∀ Type Word Copy)))
       (raise-syntax-error 'chu (format "reserved type name: ~a" name) parameters))
     `(∀ ,bindings ,(normalize-signature arrow names))]
    [_ `(∀ () ,(normalize-signature source))]))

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
      ['i32 'i32]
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
