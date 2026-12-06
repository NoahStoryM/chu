#lang racket/base

(require racket/match
         rackunit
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
    (check-exn exn:fail:contract? (λ () (wasm-module->wat 'not-a-wasm-module))))

  (test-case "Straight-line take->put elides redundant loads/stores while preserving swaps, reallocs, and side effects"
    (define (count-ops instrs op)
      (for/sum ([ins (in-list instrs)])
        (match ins
          [`(,head ,_ ...) #:when (eq? head op) 1]
          [`(if ,_ ... (then ,t ...) (else ,e ...)) (+ (count-ops t op) (count-ops e op))]
          [`(if ,_ ... (then ,t ...)) (count-ops t op)]
          [`(block ,_ (result ,_ ...) ,body ...) (count-ops body op)]
          [`(block ,_ ,body ...) (count-ops body op)]
          [_ 0])))
    (define (func-body-by-id mod id)
      (wasm-func-body
       (findf (λ (f) (eq? (wasm-func-id f) id)) (wasm-module-functions mod))))

    (define mod
      (compile-datums-wasm
       '((struct nil () #:type-name Nil)
         (struct point ([x : i32] [y : i32]) #:type-name Point)
         (struct tagged ([n : Nil] [v : i32]) #:type-name Tagged)
         ;; $f0: single-slot identity roundtrip -> 0 load, 0 store
         (: roundtrip (-> (Box i32) (Box i32)))
         (define (roundtrip b)
           (let-values ([(d x) (take b)]) (put d x)))
         ;; $f1: 2-field point-take -> point-put changing only x -> 1 load, 1 store
         (: bump-x-struct (-> (Box Point) (Box Point)))
         (define (bump-x-struct p)
           (let-values ([(eb x y) (point-take p)])
             (point-put eb (i32+ x 1) y)))
         ;; $f2: 2-field match/box -> put changing only x -> 1 load, 1 store
         (: bump-x-match-box (-> (Box Point) (Box Point)))
         (define (bump-x-match-box p)
           (match/box [eb p]
             [(point x y) (put eb (point (i32+ x 1) y))]))
         ;; $f3: 2-field match/enum -> point-put unchanged -> 0 load, 0 store
         (: roundtrip-match-enum (-> (Box Point) (Box Point)))
         (define (roundtrip-match-enum p)
           (match/enum [eb p]
             [(point x y) (point-put eb x y)]))
         ;; $f4: negative — swapping two fields must keep 2 loads and 2 stores
         (: swap-xy (-> (Box Point) (Box Point)))
         (define (swap-xy p)
           (let-values ([(eb x y) (point-take p)])
             (point-put eb y x)))
         ;; $f5: negative — debox + same-bucket realloc must keep 1 load and 1 store
         (: realloc-same-bucket (-> (Box i32) (Box i32)))
         (define (realloc-same-bucket b)
           (let-values ([(eb x) (take b)])
             (begin (debox eb)
                    (put (ann (ebox) (EBox i32)) x))))
         ;; $f6: helper with 0-slot side effect
         (: free-then-nil (-> (EBox i32) Nil))
         (define (free-then-nil eb) (begin (debox eb) (nil)))
         ;; $f7: negative — 0-slot side-effecting operand must still execute and bail out of elision
         (: side-effect-put (-> (Box Tagged) (EBox i32) (Box Tagged)))
         (define (side-effect-put b other)
           (let-values ([(eb _n v) (tagged-take b)])
             (tagged-put eb (free-then-nil other) v))))))

    ;; Positive cases: target function bodies only (excluding allocator/init).
    (check-equal? (count-ops (func-body-by-id mod '$f0) 'i32.load) 0)
    (check-equal? (count-ops (func-body-by-id mod '$f0) 'i32.store) 0)
    (check-equal? (count-ops (func-body-by-id mod '$f1) 'i32.load) 1)
    (check-equal? (count-ops (func-body-by-id mod '$f1) 'i32.store) 1)
    (check-equal? (count-ops (func-body-by-id mod '$f2) 'i32.load) 1)
    (check-equal? (count-ops (func-body-by-id mod '$f2) 'i32.store) 1)
    (check-equal? (count-ops (func-body-by-id mod '$f3) 'i32.load) 0)
    (check-equal? (count-ops (func-body-by-id mod '$f3) 'i32.store) 0)

    ;; Negative cases: swaps, reallocs, and side effects are never falsely elided.
    (check-equal? (count-ops (func-body-by-id mod '$f4) 'i32.load) 2)
    (check-equal? (count-ops (func-body-by-id mod '$f4) 'i32.store) 2)
    (check-equal? (count-ops (func-body-by-id mod '$f5) 'i32.load) 1)
    (check-equal? (count-ops (func-body-by-id mod '$f5) 'i32.store) 1)
    (check-equal? (count-ops (func-body-by-id mod '$f7) 'call) 1)
    (check-equal? (count-ops (func-body-by-id mod '$f7) 'i32.load) 1)
    (check-equal? (count-ops (func-body-by-id mod '$f7) 'i32.store) 1))

  (test-case "Read-only View traversals (sum-list, get-tail) emit zero i32.store instructions"
    (define (count-ops instrs op)
      (for/sum ([ins (in-list instrs)])
        (match ins
          [`(,head ,_ ...) #:when (eq? head op) 1]
          [`(if ,_ ... (then ,t ...) (else ,e ...)) (+ (count-ops t op) (count-ops e op))]
          [`(if ,_ ... (then ,t ...)) (count-ops t op)]
          [`(block ,_ (result ,_ ...) ,body ...) (count-ops body op)]
          [`(block ,_ ,body ...) (count-ops body op)]
          [_ 0])))
    (define (func-body-by-id mod id)
      (wasm-func-body
       (findf (λ (f) (eq? (wasm-func-id f) id)) (wasm-module-functions mod))))

    (define mod
      (compile-datums-wasm
       '((struct nil () #:type-name Nil)
         (struct (a) cons ([head : a] [tail : (Listof a)]) #:type-name Cons)
         (define-type (Listof a) (Box (⊕ Nil (Cons a))))
         ;; $f0: sum-list (pure read-only traversal -> 0 i32.store)
         (: sum-list (→ (View (Listof i32)) i32))
         (define (sum-list xs)
           (match (box-ref xs)
             [(nil) 0]
             [(cons h t) (i32+ h (sum-list t))]))
         ;; $f1: get-tail (returns sub-view -> 0 i32.store)
         (: get-tail (→ (View (Listof i32)) (View (Listof i32))))
         (define (get-tail xs)
           (match (box-ref xs)
             [(nil) xs]
             [(cons _ t) t])))))

    (check-equal? (count-ops (func-body-by-id mod '$f0) 'i32.store) 0)
    (check-equal? (count-ops (func-body-by-id mod '$f1) 'i32.store) 0)))
