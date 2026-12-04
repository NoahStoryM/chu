#lang racket/base

;; A ↔ C differential test suite (Issue #16 Stage 2).
;;
;; Observational equivalence contract on monomorphic 0-arg scalar exports:
;;   - Path A (eval.rkt): independent source-level interpreter over checked-module
;;     with an unbounded abstract linear heap and dynamic ownership/zero-leak checks.
;;   - Path C (lower.rkt → wat.rkt → WABT): lowered wasm-module serialized to WAT,
;;     assembled with wat2wasm, validated with wasm-validate, and executed with
;;     wasm-interp --run-all-exports.
;;   - Outcomes are compared in the explicit 4-way algebra:
;;       (eval-ok (list i32-bits ...)) | (eval-trap 'unreachable) | (eval-limit 'fuel)
;;     with source rejection checked separately before evaluation.
;;   - Fixed-page OOM exhaustion fixtures (e.g., page-program's one-too-many and
;;     order-program's 64 KiB page-capacity tests) are bounded-memory tests and
;;     are intentionally excluded from unbounded-heap A ↔ C equality.

(require racket/file
         racket/list
         racket/match
         racket/port
         racket/string
         racket/system
         rackunit
         "../ast.rkt"
         "../check.rkt"
         "../eval.rkt"
         "../lower.rkt"
         "../main.rkt"
         "../wasm-ir.rkt"
         "../wat.rkt"
         "enum-programs.rkt"
         "support.rkt")

(define (normalize-outcome outcome)
  (match outcome
    [(eval-ok vals) (eval-ok (map i32-bits vals))]
    [_ outcome]))

(define (normalize-export-results pairs)
  (for/list ([pair (in-list pairs)])
    (cons (car pair) (normalize-outcome (cdr pair)))))

(define (run-tool tool . args)
  (define out (open-output-string))
  (define ok?
    (parameterize ([current-output-port out] [current-error-port out])
      (apply system* tool args)))
  (define output (get-output-string out))
  (unless ok?
    (fail-check (format "~a failed: ~a" tool output)))
  output)

(define (parse-wabt-line line)
  (match (regexp-match #rx"^([^(]+)\\(\\) =>(.*)$" line)
    [(list _ name rhs)
     (define trimmed (string-trim rhs))
     (cond
       [(string=? trimmed "")
        (cons name (eval-ok '()))]
       [(string=? trimmed "error: unreachable executed")
        (cons name (eval-trap 'unreachable))]
       [else
        (define parts (map string-trim (string-split trimmed ",")))
        (define vals
          (for/list ([p (in-list parts)])
            (match (regexp-match #rx"^i32:(-?[0-9]+)$" p)
              [(list _ digits) (i32-bits (string->number digits))]
              [_ (fail-check (format "unexpected wasm-interp value: ~a" p))])))
        (cons name (eval-ok vals))])]
    [_ (fail-check (format "unexpected wasm-interp output line: ~a" line))]))

(define (run-path-c-module wat2wasm wasm-validate wasm-interp mod)
  (define dir (make-temporary-file "chu-diff-~a" 'directory))
  (define text-path (build-path dir "program.wat"))
  (define binary-path (build-path dir "program.wasm"))
  (dynamic-wind
    void
    (λ ()
      (display-to-file (wasm-module->wat mod) text-path)
      (run-tool wat2wasm text-path "-o" binary-path)
      (when wasm-validate (run-tool wasm-validate binary-path))
      (define output (run-tool wasm-interp "-V" "200000" "--run-all-exports" binary-path))
      (map parse-wabt-line (filter non-empty-string? (string-split output "\n"))))
    (λ () (delete-directory/files dir))))

(define (compare-a-vs-c checked mod wat2wasm wasm-validate wasm-interp)
  (define a-results (normalize-export-results (eval-chu-exports checked)))
  (define c-results (run-path-c-module wat2wasm wasm-validate wasm-interp mod))
  (values (equal? a-results c-results) a-results c-results))

;; Shared fixtures covering unboxed sums, generalized Box/EBox, inst-at, define-type,
;; finite naturals, wrapping i32 arithmetic, and hygienic syntax-rules macros.
(define sum-diff-program
  '((: box (∀ (t) (⊸ t (Box t))))
    (define (box v) (put (ebox) v))
    (: unbox (∀ (t) (⊸ (Box t) t)))
    (define (unbox b) (let*-values ([(eb v) (take b)]) (debox eb) v))

    (: dispatch-wide (⊸ (⊕ 1 (⊗ i32 i32) i32) (⊗ i32 i32)))
    (define (dispatch-wide s)
      (match/values-at s
        [(2 n) (values n (+ n 1))]
        [(0) (values 10 20)]
        [(1 a b) (values (+ a b) (- b a))]))

    (: eval-nested (⊸ (⊕ (⊕ i32 1) i32) i32))
    (define (eval-nested s)
      (match/values-at s
        [(0 inner)
         (match/values-at inner
           [(0 x) (+ x 100)]
           [(1) 200])]
        [(1 y) (+ y 300)]))

    (: consume-linear-sum (⊸ (⊕ (Box i32) i32) i32))
    (define (consume-linear-sum s)
      (match/values-at s
        [(0 b) (unbox b)]
        [(1 n) n]))

    (: sum-probe (⊸ (⊗ i32 i32 i32 i32 i32 i32)))
    (define (sum-probe)
      (let*-values ([(a0 b0) (dispatch-wide (values-at 0))]
                    [(a1 b1) (dispatch-wide (values-at 1 3 10))]
                    [(n1) (eval-nested (ann (values-at 0 (values-at 0 5)) (⊕ (⊕ i32 1) i32)))]
                    [(l1) (consume-linear-sum (values-at 0 (box 41)))])
        (values a0 b0 a1 b1 n1 l1)))))

(define generalized-box-diff-program
  '((: eval-wide (⊸ (⊕ 1 (⊗ i32 i32) i32) i32))
    (define (eval-wide s)
      (match/values-at s
        [(0) 1000]
        [(1 a b) (+ a b)]
        [(2 n) n]))

    (: box-overwrite-probe (⊸ (⊗ i32 i32 i32 i32)))
    (define (box-overwrite-probe)
      (let*-values ([(u-eb) ((inst-at ebox 0 1))]
                    [(u-b) (put u-eb)]
                    [(u-b) (peek u-b)]
                    [(u-eb) (take u-b)]
                    [() (debox u-eb)]
                    [(eb) ((inst-at ebox 0 (⊕ 1 (⊗ i32 i32) i32)))]
                    [(b) (put eb (values-at 1 111 222))]
                    [(b old1) (swap b (values-at 0))]
                    [(b peeked) (peek b)]
                    [(eb short1) (take b)]
                    [(b2) (put eb (values-at 2 55))]
                    [(eb2 final) (take b2)])
        (debox eb2)
        (values (eval-wide old1)
                (eval-wide peeked)
                (eval-wide short1)
                (eval-wide final))))))

(define alias-fin-diff-program
  '((define-type Int i32)
    (define-type (Option a) (⊕ a 1))
    (define-type (Listof a) (Box (List-Node a)))
    (enum (a) List-Node (null) (cons a (Listof a)))

    (: swap-pair (∀ (a) (∀ (b) (⊸ a b (⊗ b a)))))
    (define (swap-pair x y) (values y x))

    (: rev-onto (∀ (a) (⊸ (Listof a) (Listof a) (Listof a))))
    (define (rev-onto xs acc)
      (match [eb xs]
        [(null) (debox eb) acc]
        [(cons h t) (rev-onto t (cons-put eb h acc))]))

    (: sum-list (⊸ (Listof Int) Int))
    (define (sum-list xs)
      (match [eb xs]
        [(null) (debox eb) 0]
        [(cons h t) (debox eb) (+ h (sum-list t))]))

    (: fin-index (⊸ 3 Int))
    (define (fin-index t)
      (match/values-at t [(0) 10] [(1) 20] [(2) 30]))

    (: alias-fin-probe (⊸ (⊗ Int Int Int)))
    (define (alias-fin-probe)
      (let*-values ([(b-opt) ((inst-at put 0 (Option Int))
                              ((inst-at ebox 0 (Option Int)))
                              (values-at 0 42))]
                    [(eb-opt o) (take b-opt)]
                    [() (debox eb-opt)]
                    [(v1) (match/values-at o [(0 n) n] [(1) 0])]
                    [(xs) (rev-onto (cons 3 (cons 7 (cons 11 ((inst-at null 0 Int)))))
                                    ((inst-at null 0 Int)))]
                    [(b-n n2) ((inst-at (inst-at swap-pair 0 Int) 0 (Box Int))
                               (fin-index (values-at 2))
                               (put (ebox) 5))]
                    [(eb-n v-box) (take b-n)])
        (debox eb-n)
        (values v1 (sum-list xs) (+ n2 v-box))))))

(define wrapping-i32-diff-program
  '((: wrap-probe (⊸ (⊗ i32 i32 i32 i32)))
    (define (wrap-probe)
      (values (+ 2147483647 1)
              (- 0 1)
              (< -1 0)
              (< -2147483648 2147483647)))))

(define macro-diff-source
  #<<SOURCE
(define-syntax update-box
  (syntax-rules ()
    [(_ b val-var expr)
     (let*-values ([(eb val-var) (take b)])
       (put eb expr))]))

(: macro-diff-probe (⊸ i32))
(define (macro-diff-probe)
  (let* ([b (put (ebox) 10)]
         [b (update-box b v (+ v 32))]
         [eb-val (let*-values ([(eb x) (take b)])
                   (debox eb)
                   x)])
    eb-val))
SOURCE
  )

(define (read-source-forms src)
  (define in (open-input-string src))
  (port-count-lines! in)
  (port->list (λ (p) (read-syntax 'macro-diff in)) in))

(module+ test
  ;; --- Unconditional Path A checks (run even without WABT) ---

  (test-case "Path A evaluates all positive fixtures with exact scalar outputs and zero leaks"
    (check-equal? (eval-chu-exports (demo-checked))
                  `(("lifecycle" . ,(eval-ok '(42 42 7)))
                    ("abs-demo" . ,(eval-ok '(7 5)))
                    ("nested-demo" . ,(eval-ok '(23)))))
    (check-equal? (eval-chu-exports (compile-datums-checked polymorphic-program))
                  `(("polymorphic-demo" . ,(eval-ok '(17 31 23)))))
    (check-equal? (eval-chu-exports (compile-datums-checked climb-program))
                  `(("probe" . ,(eval-ok '(11 37)))))
    (check-equal? (eval-chu-exports (compile-datums-checked copy-kind-program))
                  `(("copy-probe" . ,(eval-ok '(7 7 33)))))
    (check-equal? (eval-chu-exports (compile-datums-checked structure-program))
                  `(("bucket-probe" . ,(eval-ok '(41 72 101 102)))
                    ("point-probe" . ,(eval-ok '(10 14 19 39 10)))
                    ("pair-probe" . ,(eval-ok '(7 31 42)))
                    ("node-probe" . ,(eval-ok '(77)))
                    ("recycle-point" . ,(eval-ok '()))))
    (check-equal? (eval-chu-exports (compile-datums-checked struct-match-program))
                  `(("point-match-probe" . ,(eval-ok '(10 20 31 42)))
                    ("pair-match-probe" . ,(eval-ok '(7 31 9 42)))
                    ("node-match-probe" . ,(eval-ok '(77)))))
    (check-equal? (eval-chu-exports (compile-datums-checked option-program))
                  `(("option-probe" . ,(eval-ok '(0 13 29)))
                    ("once-probe" . ,(eval-ok '(41)))))
    (check-equal? (eval-chu-exports (compile-datums-checked snapshot-program))
                  `(("tags-probe" . ,(eval-ok '(1 2 3 77)))
                    ("rewrite-probe" . ,(eval-ok '(11 12 81 82)))
                    ("recycle-probe" . ,(eval-ok '(21 22 31 32)))))
    (check-equal? (eval-chu-exports (compile-datums-checked tagless-program))
                  `(("tagless-snapshot" . ,(eval-ok '(112 201 37 51)))
                    ("tagless-unit-probe" . ,(eval-ok '(23)))))
    (check-equal? (eval-chu-exports (compile-datums-checked list-program))
                  `(("reverse-probe" . ,(eval-ok '(9 5 2 7)))
                    ("mixed-probe" . ,(eval-ok '(41 43 47 97)))))
    (check-equal? (eval-chu-exports (compile-datums-checked sum-diff-program))
                  `(("sum-probe" . ,(eval-ok '(10 20 13 7 105 41)))))
    (check-equal? (eval-chu-exports (compile-datums-checked generalized-box-diff-program))
                  `(("box-overwrite-probe" . ,(eval-ok '(333 1000 1000 55)))))
    (check-equal? (eval-chu-exports (compile-datums-checked alias-fin-diff-program))
                  `(("alias-fin-probe" . ,(eval-ok '(42 21 35)))))
    (check-equal? (eval-chu-exports (compile-datums-checked wrapping-i32-diff-program))
                  `(("wrap-probe" . ,(eval-ok '(-2147483648 -1 1 1)))))
    (check-equal? (eval-chu-exports (compile-chu-checked (read-source-forms macro-diff-source)))
                  `(("macro-diff-probe" . ,(eval-ok '(42))))))

  (test-case "Path A distinguishes traps, fuel limits, and dynamic linearity/leak violations"
    ;; 1. Unreachable trap on 0-arm match/values-at (absurd).
    (define trap-checked
      (compile-datums-checked
       '((: boom (⊸ (⊕ 0 i32) i32))
         (define (boom s)
           (match/values-at s
             [(0 z) (absurd z)]
             [(1 n) n]))
         (: run-live (⊸ i32))
         (define (run-live) (boom (values-at 1 99))))))
    (check-equal? (eval-chu-export trap-checked 'run-live) (eval-ok '(99)))

    ;; 2. Fuel exhaustion returns (eval-limit 'fuel), distinct from traps.
    (define loop-checked
      (compile-datums-checked
       '((: spin (⊸ i32 i32))
         (define (spin n) (spin (+ n 1)))
         (: run-spin (⊸ i32))
         (define (run-spin) (spin 0)))))
    (check-equal? (eval-chu-export loop-checked 'run-spin #:fuel 100)
                  (eval-limit 'fuel))

    ;; 3. Dynamic zero-leak oracle detects an unfreed handle in a synthetic unchecked module.
    (define leak-def
      (definition 'leak '()
                  '(∀ () (⊸ (⊕ (⊗)) (⊕ (⊗ i32))))
                  (expression
                   `(let-values (,(binding 'eb #f))
                                ,(expression '(call ebox ()) #f)
                                ,(expression '(const 7) #f))
                   #f)
                  #f))
    (define leak-mod (checked-module (list leak-def) (hasheq) (hasheq) (hasheq) (hasheq)))
    (check-equal? (eval-chu-export leak-mod 'leak) (eval-trap 'leak))

    ;; 4. Dynamic ownership oracle detects double-debox in a synthetic unchecked module.
    (define eb-var (binding 'eb #f))
    (define dbl-free-def
      (definition 'double-free '()
                  '(∀ () (⊸ (⊕ (⊗)) (⊕ (⊗ i32))))
                  (expression
                   `(let-values (,eb-var)
                                ,(expression '(call ebox ()) #f)
                                ,(expression
                                  `(let-values ()
                                               ,(expression `(call debox (,(expression `(var ,eb-var) #f))) #f)
                                               ,(expression
                                                 `(let-values ()
                                                              ,(expression `(call debox (,(expression `(var ,eb-var) #f))) #f)
                                                              ,(expression '(const 0) #f))
                                                 #f))
                                  #f))
                   #f)
                  #f))
    (define dbl-free-mod (checked-module (list dbl-free-def) (hasheq) (hasheq) (hasheq) (hasheq)))
    (check-equal? (eval-chu-export dbl-free-mod 'double-free) (eval-trap 'ownership))

    ;; 5. Direct 0-arm match/values-at traps with 'unreachable.
    (define absurd-def
      (definition 'hit-absurd '()
                  '(∀ () (⊸ (⊕ (⊗)) (⊕ (⊗ i32))))
                  (expression `(match/values-at ,(expression '(values ()) #f) ()) #f)
                  #f))
    (define absurd-mod (checked-module (list absurd-def) (hasheq) (hasheq) (hasheq) (hasheq)))
    (check-equal? (eval-chu-export absurd-mod 'hit-absurd) (eval-trap 'unreachable)))

  ;; --- Full A ↔ C Differential Suite (when WABT is available) ---

  (define wat2wasm (find-executable-path "wat2wasm"))
  (define wasm-validate (find-executable-path "wasm-validate"))
  (define wasm-interp (find-executable-path "wasm-interp"))

  (cond
    [(and wat2wasm wasm-interp)
     (define diff-fixtures
       (list (cons "examples/demo.rkt" (demo-checked))
             (cons "polymorphic-program" (compile-datums-checked polymorphic-program))
             (cons "climb-program" (compile-datums-checked climb-program))
             (cons "copy-kind-program" (compile-datums-checked copy-kind-program))
             (cons "structure-program" (compile-datums-checked structure-program))
             (cons "struct-match-program" (compile-datums-checked struct-match-program))
             (cons "option-program" (compile-datums-checked option-program))
             (cons "snapshot-program" (compile-datums-checked snapshot-program))
             (cons "tagless-program" (compile-datums-checked tagless-program))
             (cons "list-program" (compile-datums-checked list-program))
             (cons "sum-diff-program" (compile-datums-checked sum-diff-program))
             (cons "generalized-box-diff-program" (compile-datums-checked generalized-box-diff-program))
             (cons "alias-fin-diff-program" (compile-datums-checked alias-fin-diff-program))
             (cons "wrapping-i32-diff-program" (compile-datums-checked wrapping-i32-diff-program))
             (cons "macro-diff-source" (compile-chu-checked (read-source-forms macro-diff-source)))))

     (for ([fixture (in-list diff-fixtures)])
       (match-define (cons label checked) fixture)
       (test-case (format "A ↔ C differential agreement: ~a" label)
         (define mod (lower-to-wasm checked))
         (define-values (agree? a-res c-res)
           (compare-a-vs-c checked mod wat2wasm wasm-validate wasm-interp))
         (check-true agree?
                     (format "A ↔ C mismatch on ~a:\n  Path A: ~s\n  Path C: ~s"
                             label a-res c-res))))

     (test-case "A ↔ C differential harness catches a deliberate spec-valid lowering mutation"
       (define checked
         (compile-datums-checked
          '((: swap-probe (⊸ (⊗ i32 i32)))
            (define (swap-probe)
              (let*-values ([(b) (put (ebox) 10)]
                            [(b old) (swap b 20)]
                            [(eb new) (take b)])
                (debox eb)
                (values old new))))))
       (define valid-mod (lower-to-wasm checked))
       ;; Sanity check: unmutated lowering agrees with Path A.
       (define-values (unmutated-ok? _a0 _c0)
         (compare-a-vs-c checked valid-mod wat2wasm wasm-validate wasm-interp))
       (check-true unmutated-ok?)

       ;; Deliberate semantic mutation: reverse the two returned i32 slots in $f0,
       ;; producing a still 100% spec-valid Wasm module that returns (20, 10) instead of (10, 20).
       (define mutated-funcs
         (for/list ([fn (in-list (wasm-module-functions valid-mod))])
           (cond
             [(eq? (wasm-func-id fn) '$f0)
              (match-define (wasm-func id params results locals body) fn)
              ;; Replace trailing ((local.get a) (local.get b)) with ((local.get b) (local.get a)).
              (define n (length body))
              (define prefix (take body (- n 2)))
              (define last-two (drop body (- n 2)))
              (wasm-func id params results locals (append prefix (reverse last-two)))]
             [else fn])))
       (define mutated-mod
         (wasm-module (wasm-module-memory valid-mod)
                      (wasm-module-globals valid-mod)
                      mutated-funcs
                      (wasm-module-exports valid-mod)))
       ;; The mutated module must still assemble & validate in WABT, yet fail A ↔ C equality.
       (define-values (mutated-ok? a-res c-res)
         (compare-a-vs-c checked mutated-mod wat2wasm wasm-validate wasm-interp))
       (check-false mutated-ok?)
       (check-equal? a-res `(("swap-probe" . ,(eval-ok '(10 20)))))
       (check-equal? c-res `(("swap-probe" . ,(eval-ok '(20 10))))))]
    [else
     (eprintf "Skipping A ↔ C WABT differential checks: wat2wasm and wasm-interp are required.\n")]))
