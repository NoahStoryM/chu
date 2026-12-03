#lang racket/base

(require racket/list racket/match)

(provide make-signature signature-parts instantiate-signature)

(define (make-signature inputs outputs)
  `(⊸ (⊗ ,@inputs) (⊗ ,@outputs)))

(define (signature-parts type)
  (match type
    [`(⊸ (⊗ ,inputs ...) (⊗ ,outputs ...)) (values inputs outputs)]))

(define (type-parameter-name binder)
  (match binder
    [(? symbol? name) name]
    [`(,(? symbol? name) : Type) name]
    [_ (raise-argument-error 'instantiate-signature
                             "a type variable or [variable : Type]" binder)]))

(define (instantiate-signature scheme fresh-type)
  (match scheme
    [`(∀ (,binders ...) ,arrow)
     (define names (map type-parameter-name binders))
     (define duplicate (check-duplicates names))
     (when duplicate
       (raise-arguments-error 'instantiate-signature "duplicate type variable"
                              "variable" duplicate))
     (when (memq 'i32 names)
       (raise-arguments-error 'instantiate-signature "reserved type name"
                              "variable" 'i32))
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
    [_ scheme]))
