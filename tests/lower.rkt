#lang racket/base

(require rackunit
         "../private/ast.rkt"
         "../private/check.rkt"
         "../private/lower.rkt"
         "../main.rkt"
         "../private/wasm-ir.rkt"
         "../private/wat.rkt"
         "support.rkt")

(module+ test
  (test-case "lower-to-wasm returns a structured wasm-module with raw unescaped export names"
    (define forms
      '((: λ-值 (→ i32))
        (define (λ-值) 42)
        (: helper (→ (Box i32) i32))
        (define (helper b)
          (let-values ([(eb v) (take b)])
            (begin (debox eb) v)))))
    (define mod (compile-datums-wasm forms))
    (check-true (wasm-module? mod))
    (check-equal? (wasm-module-memory mod) (wasm-memory 1 1))
    (check-equal? (car (wasm-module-globals mod))
                  (wasm-global '$bump #t 'i32 '(i32.const 4)))
    ;; IR holds raw unescaped Unicode export string; scalar-only export filter excludes helper.
    (check-equal? (wasm-module-exports mod)
                  (list (wasm-export "λ-值" 'func '$f0)))
    ;; Pure WAT serializer handles UTF-8 byte escaping.
    (define wat (wasm-module->wat mod))
    (check-regexp-match #rx"\\(export \"\\\\ce\\\\bb-\\\\e5\\\\80\\\\bc\" \\(func \\$f0\\)\\)" wat)
    (check-equal? wat (compile-datums forms)))

  (test-case "wasm-module->wat of lower-to-wasm is byte-identical to emit-wat"
    (define checked
      (check-module
       (parse-module
        (map (λ (form) (datum->syntax #f form))
             '((: pick (→ (⊕ 1 i32) (⊗ i32 i32)))
               (define (pick s)
                 (match/values-at s
                   [(0) (values 7 8)]
                   [(1 x) (values x (i32+ x 1))]))
               (: probe (→ (⊗ i32 i32)))
               (define (probe) (pick (values-at 1 19))))))))
    (define mod (lower-to-wasm checked))
    (check-true (wasm-module? mod))
    (check-equal? (wasm-module-exports mod) (list (wasm-export "probe" 'func '$f1)))
    (check-equal? (wasm-module->wat mod) (emit-wat checked))
    ;; Demo and multi-bucket structure programs match across compile-pre-racket and compile-pre-racket-wasm.
    (check-equal? (wasm-module->wat (demo-wasm)) (demo-wat))
    (check-equal? (wasm-module->wat (compile-datums-wasm structure-program))
                  (compile-datums structure-program)))

  (test-case "lower-to-wasm and wasm-module->wat reject invalid inputs"
    (check-exn exn:fail:contract? (λ () (lower-to-wasm 'not-a-checked-module)))
    (check-exn exn:fail:contract? (λ () (wasm-module->wat 'not-a-wasm-module)))))
