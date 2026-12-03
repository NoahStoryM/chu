#lang racket/base

(require racket/list racket/match)

(provide normalize-type normalize-signature normalize-scheme
         scheme-parts signature-parts substitute-type instantiate-signature)

(define (make-signature inputs outputs)
  `(⊸ (⊗ ,@inputs) (⊗ ,@outputs)))

(define (normalize-value-type datum names source)
  (match datum
    ['i32 'i32]
    [(? symbol? name) #:when (memq name names) name]
    [`(,constructor ,element) #:when (memq constructor '(Box Dest))
     `(,constructor ,(normalize-value-type element names source))]
    [_ (raise-syntax-error 'chu "expected i32, (Box T), (Dest T), or a bound type variable"
                           source)]))

(define (normalize-type source [names '()])
  (normalize-value-type (syntax->datum source) names source))

(define (normalize-signature source [names '()])
  (define (normalize-value datum) (normalize-value-type datum names source))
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
     (define names
       (for/list ([binder (in-list binders)])
         (match (syntax->datum binder)
           [(? symbol? name) name]
           [`(,(? symbol? name) : Type) name]
           [_ (raise-syntax-error 'chu "expected a type variable or [variable : Type]" binder)])))
     (define duplicate (check-duplicates names))
     (when duplicate
       (raise-syntax-error 'chu (format "duplicate type variable: ~a" duplicate) parameters))
     (when (memq 'i32 names)
       (raise-syntax-error 'chu "reserved type name: i32" parameters))
     `(∀ ,(for/list ([name (in-list names)]) `(,name : Type))
        ,(normalize-signature arrow names))]
    [_ `(∀ () ,(normalize-signature source))]))

(define (signature-parts type)
  (match type
    [`(⊸ (⊗ ,inputs ...) (⊗ ,outputs ...)) (values inputs outputs)]))

(define (scheme-parts scheme)
  (match scheme
    [`(∀ ([,(? symbol? names) : Type] ...) ,arrow) (values names arrow)]
    [_ (raise-argument-error 'scheme-parts
                             "(∀ ([variable : Type] ...) (⊸ (⊗ ...) (⊗ ...)))" scheme)]))

(define (substitute-type type substitutions)
  (let substitute ([type type])
    (match type
      ['i32 'i32]
      [(? symbol? name) (hash-ref substitutions name)]
      [`(,constructor ,types ...) `(,constructor ,@(map substitute types))])))

(define (instantiate-signature scheme fresh-type)
  (define-values (names arrow) (scheme-parts scheme))
  (substitute-type arrow (for/hasheq ([name (in-list names)])
                           (values name (fresh-type)))))
