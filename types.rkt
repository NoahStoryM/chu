#lang racket/base

(require racket/list racket/match)

(provide normalize-type normalize-signature normalize-scheme
         signature-parts instantiate-signature)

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

(define (normalize-type source)
  (normalize-value-type (syntax->datum source) '() source))

(define (normalize-signature source [names '()])
  (define (normalize-value datum) (normalize-value-type datum names source))
  (match (syntax->datum source)
    [`(⊸ ,args ... ,result)
     (define inputs
       (match args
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

(define (instantiate-signature scheme fresh-type)
  (match scheme
    [`(∀ ([,(? symbol? names) : Type] ...) ,arrow)
     (define substitutions
       (for/hasheq ([name (in-list names)])
         (values name (fresh-type))))
     (define (substitute type)
       (match type
         ['i32 'i32]
         [(? symbol? name)
          (hash-ref substitutions name
                    (lambda ()
                      (raise-arguments-error 'instantiate-signature "unbound type variable"
                                             "variable" name)))]
         [`(,constructor ,types ...)
          `(,constructor ,@(map substitute types))]))
     (define-values (inputs outputs) (signature-parts arrow))
     (make-signature (map substitute inputs) (map substitute outputs))]
    [_ (raise-argument-error 'instantiate-signature
                             "(∀ ([variable : Type] ...) (⊸ (⊗ ...) (⊗ ...)))" scheme)]))
