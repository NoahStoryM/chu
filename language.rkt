#lang racket/base

(require (for-syntax racket/base
                     syntax/parse
                     "ast.rkt"
                     "check.rkt"
                     "expand.rkt"
                     "types.rkt"
                     "wat.rkt"))

(provide (rename-out [chu-module-begin #%module-begin])
         begin let let* let*-values absurd
         (for-syntax ... _))

(define-syntax begin
  (chu-rule
   (syntax-rules ()
     [(_ e) e]
     [(_ e1 e2 ...)
      (let-values ([() e1]) (begin e2 ...))])))

(define-syntax let
  (chu-rule
   (syntax-rules ()
     [(_ ([id rhs]) body)
      (let-values ([(id) rhs]) body)])))

(define-syntax let*
  (chu-rule
   (syntax-rules ()
     [(_ () body1 body ...)
      (begin body1 body ...)]
     [(_ ([id rhs] rest ...) body1 body ...)
      (let-values ([(id) rhs])
        (let* (rest ...) body1 body ...))])))

(define-syntax let*-values
  (chu-rule
   (syntax-rules ()
     [(_ () body1 body ...)
      (begin body1 body ...)]
     [(_ ([(id ...) rhs] rest ...) body1 body ...)
      (let-values ([(id ...) rhs])
        (let*-values (rest ...) body1 body ...))])))

(define-syntax absurd
  (chu-rule
   (syntax-rules ()
     [(_ e) (match/values-at e)])))

(define-syntax (chu-compile-forms stx)
  (syntax-parse stx
    [(_ form ...)
     (define expanded (expand-module (syntax->list #'(form ...))))
     (define compiled (emit-wat (check-module (parse-module expanded))))
     #`(quote #,compiled)]))

(define-syntax (chu-module-begin stx)
  (syntax-parse stx
    #:datum-literals (define-syntax syntax-rules)
    [(_ (~alt (define-syntax macro:id (syntax-rules . rules))
              form) ...)
     (for ([f (in-list (syntax->list #'(form ...)))])
       (syntax-parse f
         #:datum-literals (define-syntax)
         [(define-syntax . _)
          (raise-syntax-error 'chu
                              "expected (define-syntax name (syntax-rules (literal ...) clause ...))"
                              f)]
         [_ (void)]))
     (for ([m (in-list (syntax->list #'(macro ...)))])
       (when (reserved-name? (syntax-e m))
         (raise-syntax-error 'chu (format "reserved macro name: ~a" (syntax-e m)) m)))
     (with-syntax ([wat-id (datum->syntax stx 'wat)])
       #'(#%plain-module-begin
          (define-syntax macro (chu-rule (syntax-rules . rules))) ...
          (define result (chu-compile-forms form ...))
          (provide (rename-out [result wat-id]))
          (module+ main (display result))))]))
