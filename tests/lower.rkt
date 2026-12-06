#lang racket/base

(require racket/list
         racket/match
         rackunit
         "../private/ast.rkt"
         "../private/check.rkt"
         "../private/lower.rkt"
         "../main.rkt"
         "../private/wasm-ir.rkt"
         "../private/wat.rkt"
         "support.rkt"
         "tlv.rkt")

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
    (check-equal? (count-ops (func-body-by-id mod '$f1) 'i32.store) 0))

  (test-case "Asymmetric-sum fusion loads only tag + active arm slots and matches legacy enum"
    (define (count-ops instrs op)
      (for/sum ([ins (in-list instrs)])
        (match ins
          [`(,head ,_ ...) #:when (eq? head op) 1]
          [`(if ,_ ... (then ,t ...) (else ,e ...)) (+ (count-ops t op) (count-ops e op))]
          [`(if ,_ ... (then ,t ...)) (count-ops t op)]
          [`(block ,_ (result ,_ ...) ,body ...) (count-ops body op)]
          [`(block ,_ ,body ...) (count-ops body op)]
          [_ 0])))
    ;; Extract per-arm instruction lists (in tag order) from a br_table dispatch block.
    (define (extract-br-table-arms instrs)
      (define done-block
        (findf (λ (ins)
                 (match ins
                   [`(block ,_ (result ,_ ...) (block ,_ ,_ ...) (unreachable)) #t]
                   [`(block ,_ (block ,_ ,_ ...) (unreachable)) #t]
                   [_ #f]))
               instrs))
      (define trap-body
        (match done-block
          [`(block ,_ (result ,_ ...) (block ,_ ,tb ...) (unreachable)) tb]
          [`(block ,_ (block ,_ ,tb ...) (unreachable)) tb]))
      (let peel ([body trap-body] [acc '()])
        (match body
          [`((block ,_ ,inner ...) ,arm-code ... (br ,_))
           (peel inner (cons arm-code acc))]
          [_ acc])))
    (define (func-body-by-id mod id)
      (wasm-func-body
       (findf (λ (f) (eq? (wasm-func-id f) id)) (wasm-module-functions mod))))

    (define mod
      (compile-datums-wasm
       '((struct empty () #:type-name Empty)
         (struct quad ([a : i32] [b : i32] [c : i32] [d : i32]) #:type-name Quad)
         (define-type Asym (Box (⊕ Empty Quad)))
         (enum AsymEnum (e-empty) (e-quad i32 i32 i32 i32))

         ;; $f0: fused match/box on asymmetric sum (0-slot Empty vs 4-slot Quad)
         (: sum-asym-box (→ Asym i32))
         (define (sum-asym-box x)
           (match/box [eb x]
             [(empty) (debox eb) 0]
             [(quad a b c d) (debox eb) (i32+ (i32+ a b) (i32+ c d))]))

         ;; $f1: fused (match (box-ref v) ...) on asymmetric View sum
         (: sum-asym-view-direct (→ (View Asym) i32))
         (define (sum-asym-view-direct v)
           (match (box-ref v)
             [(empty) 0]
             [(quad a b c d) (i32+ (i32+ a b) (i32+ c d))]))

         ;; $f2: fused let-bound (let ([x (box-ref v)]) (match x ...)) on asymmetric View sum
         (: sum-asym-view-let (→ (View Asym) i32))
         (define (sum-asym-view-let v)
           (let ([x (box-ref v)])
             (match x
               [(empty) 0]
               [(quad a b c d) (i32+ (i32+ a b) (i32+ c d))])))

         ;; $f3: legacy match/enum baseline on identical 0-slot vs 4-slot sum
         (: sum-asym-enum (→ (Box AsymEnum) i32))
         (define (sum-asym-enum x)
           (match/enum [eb x]
             [(e-empty) (debox eb) 0]
             [(e-quad a b c d) (debox eb) (i32+ (i32+ a b) (i32+ c d))]))

         ;; $f4: sparse 0-arm (Box (⊕ 0 Empty Quad)) still fuses and routes tag 0 to unreachable
         (: sum-asym-sparse (→ (Box (⊕ 0 Empty Quad)) i32))
         (define (sum-asym-sparse x)
           (match/box [eb x]
             [(empty) (debox eb) 0]
             [(quad a b c d) (debox eb) (i32+ (i32+ a b) (i32+ c d))]))

         ;; $f5: tag-only discrimination (neither arm reads payload -> 1 load total)
         (: is-quad-box (→ Asym i32))
         (define (is-quad-box x)
           (match/box [eb x]
             [(empty) (debox eb) 0]
             [(quad _a _b _c _d) (debox eb) 1])))))

    ;; Total loads: 1 tag + 0 (Empty) + 4 (Quad) = 5, matching legacy enum.
    (define enum-loads (count-ops (func-body-by-id mod '$f3) 'i32.load))
    (check-equal? enum-loads 5)
    (for ([fid (in-list '($f0 $f1 $f2 $f4))])
      (define body (func-body-by-id mod fid))
      (check-equal? (count-ops body 'i32.load) enum-loads
                    (format "~a should match legacy enum load count" fid))
      (check-equal? (count-ops body 'i32.store) 0
                    (format "~a should emit zero stores" fid))
      ;; Verify per-arm loads: Empty arm has 0 payload loads, Quad arm has 4 payload loads.
      (define arm-bodies (extract-br-table-arms body))
      (check-equal? (length arm-bodies) 2)
      (check-equal? (count-ops (first arm-bodies) 'i32.load) 0
                    (format "~a Empty arm must emit 0 payload loads" fid))
      (check-equal? (count-ops (second arm-bodies) 'i32.load) 4
                    (format "~a Quad arm must emit 4 payload loads" fid)))
    ;; Tag-only match loads only the tag word (1 load total).
    (check-equal? (count-ops (func-body-by-id mod '$f5) 'i32.load) 1))

  (test-case "TLV decoder Box (⊕ ...) matches legacy enum on load/store/allocator counts; View emits 0 stores"
    (define (count-ops instrs op)
      (for/sum ([ins (in-list instrs)])
        (match ins
          [`(,head ,_ ...) #:when (eq? head op) 1]
          [`(if ,_ ... (then ,t ...) (else ,e ...)) (+ (count-ops t op) (count-ops e op))]
          [`(if ,_ ... (then ,t ...)) (count-ops t op)]
          [`(block ,_ (result ,_ ...) ,body ...) (count-ops body op)]
          [`(block ,_ ,body ...) (count-ops body op)]
          [_ 0])))
    (define (count-allocator-calls instrs prefix)
      (for/sum ([ins (in-list instrs)])
        (match ins
          [`(call ,callee)
           #:when (regexp-match? prefix (symbol->string callee))
           1]
          [`(if ,_ ... (then ,t ...) (else ,e ...))
           (+ (count-allocator-calls t prefix) (count-allocator-calls e prefix))]
          [`(if ,_ ... (then ,t ...)) (count-allocator-calls t prefix)]
          [`(block ,_ (result ,_ ...) ,body ...) (count-allocator-calls body prefix)]
          [`(block ,_ ,body ...) (count-allocator-calls body prefix)]
          [_ 0])))
    (define (func-body-by-id mod id)
      (wasm-func-body
       (findf (λ (f) (eq? (wasm-func-id f) id)) (wasm-module-functions mod))))

    (define box-mod (compile-datums-wasm tlv-box-program))
    (define enum-mod (compile-datums-wasm tlv-enum-program))

    ;; $f0 = decode-payload, $f1 = decode-records in both modules.
    (for ([fid (in-list '($f0 $f1))]
          [expected-loads (in-list '(3 5))]
          [expected-frees (in-list '(2 4))])
      (define box-body (func-body-by-id box-mod fid))
      (define enum-body (func-body-by-id enum-mod fid))
      (check-equal? (count-ops box-body 'i32.load) expected-loads)
      (check-equal? (count-ops box-body 'i32.load) (count-ops enum-body 'i32.load))
      (check-equal? (count-ops box-body 'i32.store) 0)
      (check-equal? (count-ops box-body 'i32.store) (count-ops enum-body 'i32.store))
      (check-equal? (count-allocator-calls box-body #rx"^\\$free-") expected-frees)
      (check-equal? (count-allocator-calls box-body #rx"^\\$free-")
                    (count-allocator-calls enum-body #rx"^\\$free-"))
      (check-equal? (count-allocator-calls box-body #rx"^\\$alloc-") 0)
      (check-equal? (count-allocator-calls box-body #rx"^\\$alloc-")
                    (count-allocator-calls enum-body #rx"^\\$alloc-")))

    ;; $f3 = decode-payload-view, $f4 = decode-records-view: 0 stores, 0 alloc/free, exact same loads.
    (for ([fid (in-list '($f3 $f4))]
          [expected-loads (in-list '(3 5))])
      (define view-body (func-body-by-id box-mod fid))
      (check-equal? (count-ops view-body 'i32.load) expected-loads)
      (check-equal? (count-ops view-body 'i32.store) 0)
      (check-equal? (count-allocator-calls view-body #rx"^\\$(alloc|free)-") 0))))
