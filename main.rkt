#lang racket/base

(require racket/runtime-path
         syntax/strip-context
         (only-in "language.rkt"))

(provide compile-chu)

(define-runtime-path language-path "language.rkt")

(define base-namespace (current-namespace))

(define compile-namespace
  (let ([ns (make-base-empty-namespace)])
    (namespace-attach-module base-namespace 'racket/base ns)
    (namespace-attach-module base-namespace language-path ns)
    ns))

;; Compile a list of Chu source forms represented by syntax objects through
;; the same hygienic macro expander and compiler pipeline as #lang chu.
(define (compile-chu forms)
  (parameterize ([current-namespace compile-namespace])
    (define mod-name (gensym 'chu-program))
    (define stripped (map strip-context forms))
    (eval (datum->syntax #f
                         (list* #'module mod-name `(file ,(path->string language-path)) stripped)))
    (dynamic-require `',mod-name 'wat)))
