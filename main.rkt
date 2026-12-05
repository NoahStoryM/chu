#lang racket/base

(require racket/runtime-path
         syntax/strip-context
         "private/ast.rkt"
         "private/check.rkt"
         (only-in "private/language.rkt")
         (only-in (submod "private/language.rkt" expand-lang))
         (only-in (submod "private/language.rkt" expand-kernel-lang))
         (only-in (submod "private/language.rkt" expand-base-lang))
         (only-in "kernel.rkt")
         (only-in "base.rkt")
         (only-in "private/wasm-ir.rkt"))

(provide compile-preracket compile-preracket-wasm compile-preracket-checked)

(define-runtime-path language-path "private/language.rkt")
(define-runtime-path kernel-path "kernel.rkt")
(define-runtime-path base-path "base.rkt")
(define-runtime-path wasm-ir-path "private/wasm-ir.rkt")

(define base-namespace (current-namespace))

(define compile-namespace
  (let ([ns (make-base-empty-namespace)])
    (namespace-attach-module base-namespace 'racket/base ns)
    (namespace-attach-module base-namespace wasm-ir-path ns)
    (namespace-attach-module base-namespace language-path ns)
    (namespace-attach-module base-namespace `(submod ,language-path expand-lang) ns)
    (namespace-attach-module base-namespace `(submod ,language-path expand-kernel-lang) ns)
    (namespace-attach-module base-namespace `(submod ,language-path expand-base-lang) ns)
    (namespace-attach-module base-namespace kernel-path ns)
    (namespace-attach-module base-namespace base-path ns)
    ns))

(define (tier-lang tier)
  (case tier
    [(kernel) `(file ,(path->string kernel-path))]
    [(base) `(file ,(path->string base-path))]
    [(main) `(file ,(path->string language-path))]
    [else (raise-argument-error 'preracket "(or/c 'kernel 'base 'main)" tier)]))

(define (tier-expand-lang tier)
  (case tier
    [(kernel) `(submod (file ,(path->string language-path)) expand-kernel-lang)]
    [(base) `(submod (file ,(path->string language-path)) expand-base-lang)]
    [(main) `(submod (file ,(path->string language-path)) expand-lang)]
    [else (raise-argument-error 'preracket "(or/c 'kernel 'base 'main)" tier)]))

(define (eval-preracket-module forms [lang (tier-lang 'main)])
  (define mod-name (gensym 'preracket-program))
  (define stripped (map strip-context forms))
  (eval (datum->syntax #f (list* #'module mod-name lang stripped)))
  mod-name)

;; Compile a list of PreRacket source forms represented by syntax objects through
;; the same hygienic macro expander and compiler pipeline as #lang preracket.
(define (compile-preracket forms #:tier [tier 'main])
  (parameterize ([current-namespace compile-namespace])
    (define mod-name (eval-preracket-module forms (tier-lang tier)))
    (dynamic-require `',mod-name 'wat)))

;; Lower a list of PreRacket source forms through the same #lang preracket front-end
;; pipeline and return the structured wasm-module IR directly.
(define (compile-preracket-wasm forms #:tier [tier 'main])
  (parameterize ([current-namespace compile-namespace])
    (define mod-name (eval-preracket-module forms (tier-lang tier)))
    (dynamic-require `(submod ',mod-name preracket-wasm) 'wasm)))

;; Expand, parse, and check a list of PreRacket source forms through the exact same
;; #lang preracket front-end pipeline without invoking Wasm lowering or WAT serialization.
(define (compile-preracket-checked forms #:tier [tier 'main])
  (define expanded
    (parameterize ([current-namespace compile-namespace])
      (define mod-name (eval-preracket-module forms (tier-expand-lang tier)))
      (dynamic-require `',mod-name 'expanded-forms)))
  (check-module (parse-module expanded #:tier tier) #:tier tier))
