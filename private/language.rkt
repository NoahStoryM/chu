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
         kernel-module-begin
         base-module-begin
         begin let let* let*-values absurd match match/box match-let* match-let*-values cond else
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

(define-syntax match
  (chu-rule
   (syntax-rules ()
     [(_ expr [pat body1 body ...] ...)
      (match/values expr [(pat) body1 body ...] ...)])))

(define-syntax match/box
  (chu-rule
   (syntax-rules ()
     [(_ [eb expr] [pat body1 body ...] ...)
      (let-values ([(eb val) (take expr)])
        (match val [pat body1 body ...] ...))])))

(define-syntax match-let*
  (chu-rule
   (syntax-rules ()
     [(_ () body1 body ...)
      (begin body1 body ...)]
     [(_ ([pat rhs] rest ...) body1 body ...)
      (match rhs
        [pat (match-let* (rest ...) body1 body ...)])])))

(define-syntax match-let*-values
  (chu-rule
   (syntax-rules ()
     [(_ () body1 body ...)
      (begin body1 body ...)]
     [(_ ([(pat ...) rhs] rest ...) body1 body ...)
      (match/values rhs
        [(pat ...) (match-let*-values (rest ...) body1 body ...)])])))

(define-syntax cond
  (chu-rule
   (syntax-rules (else)
     [(_ [else body1 body ...])
      (begin body1 body ...)]
     [(_ [test body1 body ...] rest ...)
      (if test (begin body1 body ...) (cond rest ...))])))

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

(define-for-syntax (parse-chu-module-forms stx [tier 'main])
  (cond
    [(eq? tier 'kernel)
     (syntax-parse stx
       [(_ form ...)
        (define forms (syntax->list #'(form ...)))
        (for ([f (in-list forms)])
          (syntax-parse f
            #:datum-literals (define-syntax syntax-rules)
            [(define-syntax . _)
             (raise-syntax-error 'chu
                                 "define-syntax is not available in chu/kernel; use #lang chu/base or #lang chu"
                                 f)]
            [(syntax-rules . _)
             (raise-syntax-error 'chu
                                 "syntax-rules is not available in chu/kernel; use #lang chu/base or #lang chu"
                                 f)]
            [_ (void)]))
        (values '() forms)])]
    [else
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
        (values (syntax->list #'((macro . rules) ...)) (syntax->list #'(form ...)))])]))

(define-syntax (chu-compile-module stx)
  (syntax-parse stx
    [(_ tier:id wat-id form ...)
     (define tier-sym (syntax-e #'tier))
     (define expanded (expand-module (syntax->list #'(form ...)) #:tier tier-sym))
     (define parsed (parse-module expanded #:tier tier-sym))
     (define checked (check-module parsed #:tier tier-sym))
     (define lowered (lower-to-wasm checked))
     (define wat-str (wasm-module->wat lowered))
     #`(rkt:begin
         (define result '#,wat-str)
         (provide (rename-out [result wat-id]))
         (module+ chu-wasm
           (define wasm #,(wasm-module->expr lowered))
           (provide wasm))
         (module+ main (display result)))]))

(define-syntax (chu-expand-only-module stx)
  (syntax-parse stx
    [(_ tier:id form ...)
     (define tier-sym (syntax-e #'tier))
     (define expanded (expand-module (syntax->list #'(form ...)) #:tier tier-sym))
     #`(rkt:begin
         (define expanded-forms (list #,@(for/list ([f (in-list expanded)])
                                           #`(quote-syntax #,f))))
         (provide expanded-forms))]))

(define-for-syntax (make-tier-module-begin stx tier)
  (define-values (macros forms) (parse-chu-module-forms stx tier))
  (with-syntax ([tier-id (datum->syntax stx tier)]
                [wat-id (datum->syntax stx 'wat)]
                [((macro . rules) ...) macros]
                [(form ...) forms])
    #'(#%plain-module-begin
       (define-syntax macro (chu-rule (syntax-rules . rules))) ...
       (chu-compile-module tier-id wat-id form ...))))

(define-for-syntax (make-tier-expand-module-begin stx tier)
  (define-values (macros forms) (parse-chu-module-forms stx tier))
  (with-syntax ([tier-id (datum->syntax stx tier)]
                [((macro . rules) ...) macros]
                [(form ...) forms])
    #'(#%plain-module-begin
       (define-syntax macro (chu-rule (syntax-rules . rules))) ...
       (chu-expand-only-module tier-id form ...))))

(define-syntax (kernel-module-begin stx) (make-tier-module-begin stx 'kernel))
(define-syntax (base-module-begin stx) (make-tier-module-begin stx 'base))
(define-syntax (chu-module-begin stx) (make-tier-module-begin stx 'main))

(define-syntax (kernel-expand-module-begin stx) (make-tier-expand-module-begin stx 'kernel))
(define-syntax (base-expand-module-begin stx) (make-tier-expand-module-begin stx 'base))
(define-syntax (chu-expand-module-begin stx) (make-tier-expand-module-begin stx 'main))

;; Front-end-only module languages sharing the exact same prelude macros and
;; define-syntax/syntax-rules expansion as #lang chu/kernel, chu/base, and chu.
(module+ expand-kernel-lang
  (provide (rename-out [kernel-expand-module-begin #%module-begin])))

(module+ expand-base-lang
  (provide (rename-out [base-expand-module-begin #%module-begin])
           begin let let* let*-values absurd match match/box match-let* match-let*-values cond else
           (for-syntax ... _)))

(module+ expand-lang
  (provide (rename-out [chu-expand-module-begin #%module-begin])
           begin let let* let*-values absurd match match/box match-let* match-let*-values cond else
           (for-syntax ... _)))
