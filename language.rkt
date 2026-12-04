#lang racket/base

(require (only-in racket/base [begin rkt:begin])
         "wasm-ir.rkt"
         (for-syntax racket/base
                     racket/match
                     syntax/parse
                     "ast.rkt"
                     "check.rkt"
                     "expand.rkt"
                     "lower.rkt"
                     "types.rkt"
                     "wasm-ir.rkt"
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

(define-for-syntax (wasm-module->expr mod)
  (match-define (wasm-module (wasm-memory min-pages max-pages) globals functions exports) mod)
  #`(wasm-module
     (wasm-memory '#,min-pages '#,max-pages)
     (list #,@(for/list ([g (in-list globals)])
                (match-define (wasm-global id mutable? type init) g)
                #`(wasm-global '#,id '#,mutable? '#,type '#,init)))
     (list #,@(for/list ([f (in-list functions)])
                (match-define (wasm-func id params results locals body) f)
                #`(wasm-func '#,id '#,params '#,results '#,locals '#,body)))
     (list #,@(for/list ([e (in-list exports)])
                (match-define (wasm-export name kind id) e)
                #`(wasm-export '#,name '#,kind '#,id)))))

(define-syntax (chu-compile-module stx)
  (syntax-parse stx
    [(_ wat-id form ...)
     (define expanded (expand-module (syntax->list #'(form ...))))
     (define lowered (lower-to-wasm (check-module (parse-module expanded))))
     (define wat-str (wasm-module->wat lowered))
     #`(rkt:begin
         (define result '#,wat-str)
         (provide (rename-out [result wat-id]))
         (module+ chu-wasm
           (define wasm #,(wasm-module->expr lowered))
           (provide wasm))
         (module+ chu-expanded
           (define expanded-forms (list #,@(for/list ([f (in-list expanded)])
                                             #`(quote-syntax #,f))))
           (provide expanded-forms))
         (module+ main (display result)))]))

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
          (chu-compile-module wat-id form ...)))]))
