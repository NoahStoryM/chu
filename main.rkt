#lang racket/base

(require racket/runtime-path
         syntax/strip-context
         "ast.rkt"
         "check.rkt"
         (only-in "language.rkt")
         (only-in "wasm-ir.rkt"))

(provide compile-chu compile-chu-wasm compile-chu-checked)

(define-runtime-path language-path "language.rkt")
(define-runtime-path wasm-ir-path "wasm-ir.rkt")

(define base-namespace (current-namespace))

(define compile-namespace
  (let ([ns (make-base-empty-namespace)])
    (namespace-attach-module base-namespace 'racket/base ns)
    (namespace-attach-module base-namespace wasm-ir-path ns)
    (namespace-attach-module base-namespace language-path ns)
    ns))

(define (eval-chu-module forms)
  (define mod-name (gensym 'chu-program))
  (define stripped (map strip-context forms))
  (eval (datum->syntax #f
                       (list* #'module mod-name `(file ,(path->string language-path)) stripped)))
  mod-name)

;; Compile a list of Chu source forms represented by syntax objects through
;; the same hygienic macro expander and compiler pipeline as #lang chu.
(define (compile-chu forms)
  (parameterize ([current-namespace compile-namespace])
    (define mod-name (eval-chu-module forms))
    (dynamic-require `',mod-name 'wat)))

;; Lower a list of Chu source forms through the same #lang chu front-end
;; pipeline and return the structured wasm-module IR directly.
(define (compile-chu-wasm forms)
  (parameterize ([current-namespace compile-namespace])
    (define mod-name (eval-chu-module forms))
    (dynamic-require `(submod ',mod-name chu-wasm) 'wasm)))

;; Expand, parse, and check a list of Chu source forms through the exact same
;; #lang chu front-end pipeline and return the checked-module directly.
(define (compile-chu-checked forms)
  (define expanded
    (parameterize ([current-namespace compile-namespace])
      (define mod-name (eval-chu-module forms))
      (dynamic-require `(submod ',mod-name chu-expanded) 'expanded-forms)))
  (check-module (parse-module expanded)))
