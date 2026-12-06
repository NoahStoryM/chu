#lang racket/base

;; Shared length-prefixed TLV decoder benchmark fixtures and v0.2 Step 1
;; asymmetric-sum fusion A ↔ C differential regressions (Issues #28, #32).
;;
;; Wire format: linked list of bytes (i32 in [0, 255]).
;; Each record = 1-byte tag, 1-byte length, followed by `length` payload bytes.
;; Result triple: (Values status complete-records completed-payload-sum)
;;   status = 0 (OK) | 1 (truncated)
;; All inputs (both valid and truncated) return normally so Path A verifies
;; zero leaks on every path.

(require racket/list)

(provide tlv-vectors
         tlv-expected-consuming
         tlv-expected-box-all
         tlv-box-program
         tlv-enum-program
         asymmetric-fusion-diff-program)

;; Astra's 5 required test vectors: (list name bytes expected-triple)
(define tlv-vectors
  (list (list 'tlv-ok                '(1 2 #xaa #xbb 2 0)          '(0 2 357))
        (list 'tlv-truncated-payload '(1 2 #xaa #xbb 2 0 3 2 #xff) '(1 2 357))
        (list 'tlv-empty             '()                           '(0 0 0))
        (list 'tlv-tag-only          '(1)                          '(1 0 0))
        (list 'tlv-missing-payload   '(1 2)                        '(1 0 0))))

(define tlv-expected-consuming
  (for/list ([vec (in-list tlv-vectors)])
    (cons (symbol->string (first vec)) (third vec))))

(define tlv-expected-view
  (for/list ([vec (in-list tlv-vectors)])
    (cons (format "view-~a" (first vec)) (third vec))))

(define tlv-expected-box-all
  (append tlv-expected-consuming tlv-expected-view))

(define (build-list-expr bytes nil-expr cons-op)
  (foldr (λ (b rest) (list cons-op b rest)) nil-expr bytes))

(define tlv-box-program
  `((struct bnil () #:type-name BNil)
    (struct bcons ([byte : i32] [rest : ByteList]) #:type-name BCons)
    (define-type ByteList (Box (⊕ BNil BCons)))

    ;; $f0: consuming payload loop (match/box + debox)
    (: decode-payload (→ ByteList i32 i32 i32 i32 (Values i32 i32 i32)))
    (define (decode-payload xs rem acc recs total)
      (if (i32= rem 0)
          (decode-records xs (i32+ recs 1) (i32+ total acc))
          (match/box [eb xs]
            [(bnil) (debox eb) (values 1 recs total)]
            [(bcons b rest) (debox eb) (decode-payload rest (i32- rem 1) (i32+ acc b) recs total)])))

    ;; $f1: consuming record loop (match/box + debox)
    (: decode-records (→ ByteList i32 i32 (Values i32 i32 i32)))
    (define (decode-records xs recs total)
      (match/box [eb xs]
        [(bnil) (debox eb) (values 0 recs total)]
        [(bcons _tag after-tag)
         (debox eb)
         (match/box [eb2 after-tag]
           [(bnil) (debox eb2) (values 1 recs total)]
           [(bcons len after-len)
            (debox eb2)
            (decode-payload after-len len 0 recs total)])]))

    ;; $f2: consuming entrypoint
    (: decode-tlv (→ ByteList (Values i32 i32 i32)))
    (define (decode-tlv xs)
      (decode-records xs 0 0))

    ;; $f3: read-only View payload loop (box-ref, zero stores)
    (: decode-payload-view (→ (View ByteList) i32 i32 i32 i32 (Values i32 i32 i32)))
    (define (decode-payload-view xs rem acc recs total)
      (if (i32= rem 0)
          (decode-records-view xs (i32+ recs 1) (i32+ total acc))
          (match (box-ref xs)
            [(bnil) (values 1 recs total)]
            [(bcons b rest) (decode-payload-view rest (i32- rem 1) (i32+ acc b) recs total)])))

    ;; $f4: read-only View record loop (box-ref, zero stores)
    (: decode-records-view (→ (View ByteList) i32 i32 (Values i32 i32 i32)))
    (define (decode-records-view xs recs total)
      (match (box-ref xs)
        [(bnil) (values 0 recs total)]
        [(bcons _tag after-tag)
         (match (box-ref after-tag)
           [(bnil) (values 1 recs total)]
           [(bcons len after-len)
            (decode-payload-view after-len len 0 recs total)])]))

    ;; $f5: read-only View entrypoint
    (: decode-tlv-view (→ (View ByteList) (Values i32 i32 i32)))
    (define (decode-tlv-view xs)
      (decode-records-view xs 0 0))

    ;; $f6: list constructors and cleanup helper
    (: make-nil (→ ByteList))
    (define (make-nil) (put (ebox) (values-at 0 (bnil))))

    (: make-cons (→ i32 ByteList ByteList))
    (define (make-cons b rest) (put (ebox) (values-at 1 (bcons b rest))))

    (: free-bytes (→ ByteList 1))
    (define (free-bytes xs)
      (match/box [eb xs]
        [(bnil) (debox eb)]
        [(bcons _ rest) (debox eb) (free-bytes rest)]))

    ,@(append-map
       (λ (vec)
         (define name (first vec))
         (define bytes (second vec))
         (define list-expr (build-list-expr bytes '(make-nil) 'make-cons))
         `((: ,name (→ (Values i32 i32 i32)))
           (define (,name) (decode-tlv ,list-expr))))
       tlv-vectors)

    ,@(append-map
       (λ (vec)
         (define name (string->symbol (format "view-~a" (first vec))))
         (define bytes (second vec))
         (define list-expr (build-list-expr bytes '(make-nil) 'make-cons))
         `((: ,name (→ (Values i32 i32 i32)))
           (define (,name)
             (let* ([xs ,list-expr])
               (let*-values ([(st recs sum) (view (xs) (decode-tlv-view xs))])
                 (free-bytes xs)
                 (values st recs sum))))))
       tlv-vectors)))

(define tlv-enum-program
  `((enum ByteList (bnil) (bcons i32 (Box ByteList)))

    ;; $f0: consuming payload loop (match/enum + debox)
    (: decode-payload (→ (Box ByteList) i32 i32 i32 i32 (Values i32 i32 i32)))
    (define (decode-payload xs rem acc recs total)
      (if (i32= rem 0)
          (decode-records xs (i32+ recs 1) (i32+ total acc))
          (match/enum [eb xs]
            [(bnil) (debox eb) (values 1 recs total)]
            [(bcons b rest) (debox eb) (decode-payload rest (i32- rem 1) (i32+ acc b) recs total)])))

    ;; $f1: consuming record loop (match/enum + debox)
    (: decode-records (→ (Box ByteList) i32 i32 (Values i32 i32 i32)))
    (define (decode-records xs recs total)
      (match/enum [eb xs]
        [(bnil) (debox eb) (values 0 recs total)]
        [(bcons _tag after-tag)
         (debox eb)
         (match/enum [eb2 after-tag]
           [(bnil) (debox eb2) (values 1 recs total)]
           [(bcons len after-len)
            (debox eb2)
            (decode-payload after-len len 0 recs total)])]))

    ;; $f2: consuming entrypoint
    (: decode-tlv (→ (Box ByteList) (Values i32 i32 i32)))
    (define (decode-tlv xs)
      (decode-records xs 0 0))

    ,@(append-map
       (λ (vec)
         (define name (first vec))
         (define bytes (second vec))
         (define list-expr (build-list-expr bytes '(bnil) 'bcons))
         `((: ,name (→ (Values i32 i32 i32)))
           (define (,name) (decode-tlv ,list-expr))))
       tlv-vectors)))

;; Semantic edge-case regressions for asymmetric-sum fusion:
;;   - immediate shell reuse (put eb ...) in both short and long arms
;;   - immediate shell release (debox eb) + same-bucket reallocation in short and long arms
;;   - two structurally identical nominal ADTs (AlphaSum vs BetaSum)
;;   - scrutinee with call/linear side effects evaluated exactly once
;;   - sparse 0-arm (Box (⊕ 0 Empty Quad)) in both match/box and box-ref
;;   - Copy sum where matched value binding IS reused inside an arm (unfused fallback)
(define asymmetric-fusion-diff-program
  '((struct empty () #:type-name Empty)
    (struct quad ([a : i32] [b : i32] [c : i32] [d : i32]) #:type-name Quad)
    (define-type Asym (Box (⊕ Empty Quad)))

    ;; Linear asymmetric sum with a boxed payload to test pre-load before put/debox.
    (struct lempty () #:type-name LEmpty)
    (struct lquad ([a : i32] [b : (Box i32)] [c : i32] [d : i32]) #:type-name LQuad)
    (define-type LAsym (Box (⊕ LEmpty LQuad)))

    ;; Two structurally identical nominal ADTs (same shape, distinct nominal types).
    (struct alpha-nil () #:type-name AlphaNil)
    (struct alpha-quad ([a : i32] [b : i32] [c : i32] [d : i32]) #:type-name AlphaQuad)
    (define-type AlphaSum (Box (⊕ AlphaNil AlphaQuad)))

    (struct beta-nil () #:type-name BetaNil)
    (struct beta-quad ([a : i32] [b : i32] [c : i32] [d : i32]) #:type-name BetaQuad)
    (define-type BetaSum (Box (⊕ BetaNil BetaQuad)))

    (: box-i32 (→ i32 (Box i32)))
    (define (box-i32 n) (put (ebox) n))

    (: unbox-i32 (→ (Box i32) i32))
    (define (unbox-i32 b) (let*-values ([(eb v) (take b)]) (debox eb) v))

    (: mk-empty (→ Asym))
    (define (mk-empty) (put (ebox) (values-at 0 (empty))))
    (: mk-quad (→ i32 i32 i32 i32 Asym))
    (define (mk-quad a b c d) (put (ebox) (values-at 1 (quad a b c d))))
    (: mk-lquad (→ i32 (Box i32) i32 i32 LAsym))
    (define (mk-lquad a b c d) (put (ebox) (values-at 1 (lquad a b c d))))
    (: mk-beta-quad (→ i32 i32 i32 i32 BetaSum))
    (define (mk-beta-quad a b c d) (put (ebox) (values-at 1 (beta-quad a b c d))))

    (: sum-asym (→ Asym i32))
    (define (sum-asym x)
      (match/box [eb x]
        [(empty) (debox eb) 0]
        [(quad a b c d) (debox eb) (i32+ (i32+ a b) (i32+ c d))]))

    (: sum-asym-view (→ (View Asym) i32))
    (define (sum-asym-view v)
      (match (box-ref v)
        [(empty) 0]
        [(quad a b c d) (i32+ (i32+ a b) (i32+ c d))]))

    (: sum-asym-view-let (→ (View Asym) i32))
    (define (sum-asym-view-let v)
      (let ([x (box-ref v)])
        (match x
          [(empty) 0]
          [(quad a b c d) (i32+ (i32+ a b) (i32+ c d))])))

    ;; 1. Immediate shell reuse: long->short, short->long, long->long permutation, linear payload.
    (: reuse-shell-probe (→ (Values i32 i32 i32 i32)))
    (define (reuse-shell-probe)
      (let* ([q1 (mk-quad 10 20 30 40)]
             ;; Long -> Short: overwrite eb with empty, still read pre-loaded a,b,c,d
             [r1 (match/box [eb q1]
                   [(empty) (debox eb) 0]
                   [(quad a b c d)
                    (let* ([reused (put eb (values-at 0 (empty)))]
                           [after (sum-asym reused)])
                      (i32+ after (i32+ (i32+ a b) (i32+ c d))))])]
             ;; Short -> Long: overwrite eb with quad, read back via View and consuming match
             [e1 (mk-empty)]
             [r2 (match/box [eb e1]
                   [(empty)
                    (let* ([reused (put eb (values-at 1 (quad 1 2 3 4)))]
                           [vsum (view (reused) (i32+ (sum-asym-view reused)
                                                      (sum-asym-view-let reused)))])
                      (i32+ vsum (sum-asym reused)))]
                   [(quad a b c d) (debox eb) (i32+ (i32+ a b) (i32+ c d))])]
             ;; Long -> Long: reverse fields in place on the same shell
             [q2 (mk-quad 5 6 7 8)]
             [r3 (match/box [eb q2]
                   [(empty) (debox eb) 0]
                   [(quad a b c d)
                    (let* ([reused (put eb (values-at 1 (quad d c b a)))])
                      (match/box [eb2 reused]
                        [(empty) (debox eb2) 0]
                        [(quad x0 x1 x2 x3)
                         (debox eb2)
                         (i32+ (i32* x0 1000) (i32+ (i32* x1 100) (i32+ (i32* x2 10) x3)))]))] )]
             ;; Linear payload in long arm: overwrite eb before unboxing linear field b
             [lq (mk-lquad 11 (box-i32 22) 33 44)]
             [r4 (match/box [eb lq]
                   [(lempty) (debox eb) 0]
                   [(lquad a b c d)
                    (let* ([reused (put eb (values-at 0 (lempty)))]
                           [empty-res (match/box [eb2 reused]
                                        [(lempty) (debox eb2) 1]
                                        [(lquad _a lb _c _d) (debox eb2) (unbox-i32 lb)])])
                      (i32+ empty-res (i32+ (i32+ a (unbox-i32 b)) (i32+ c d))))])])
        (values r1 r2 r3 r4)))

    ;; 2. Immediate shell release (debox eb) + same-bucket realloc in both short and long arms.
    (: release-and-realloc-probe (→ (Values i32 i32)))
    (define (release-and-realloc-probe)
      (let* ([q (mk-quad 100 200 300 400)]
             [r-long (match/box [eb q]
                       [(empty) (debox eb) 0]
                       [(quad a b c d)
                        (debox eb)
                        ;; Allocate from the same 20-byte bucket (reuses freed slot)
                        (let* ([fresh (mk-quad 1 2 3 4)]
                               [fresh-sum (sum-asym fresh)])
                          (i32+ fresh-sum (i32+ (i32+ a b) (i32+ c d))))])]
             [e (mk-empty)]
             [r-short (match/box [eb e]
                        [(empty)
                         (debox eb)
                         (let* ([fresh (mk-quad 7 8 9 10)])
                           (sum-asym fresh))]
                        [(quad a b c d) (debox eb) (i32+ (i32+ a b) (i32+ c d))])])
        (values r-long r-short)))

    ;; 3. Two structurally identical nominal ADTs (AlphaSum vs BetaSum).
    (: sum-alpha (→ AlphaSum i32))
    (define (sum-alpha x)
      (match/box [eb x]
        [(alpha-nil) (debox eb) 10]
        [(alpha-quad a b c d) (debox eb) (i32+ (i32+ a b) (i32+ c d))]))

    (: sum-beta (→ BetaSum i32))
    (define (sum-beta x)
      (match/box [eb x]
        [(beta-nil) (debox eb) 20]
        [(beta-quad a b c d) (debox eb) (i32+ (i32+ a b) (i32+ c d))]))

    (: sum-beta-view (→ (View BetaSum) i32))
    (define (sum-beta-view v)
      (match (box-ref v)
        [(beta-nil) 20]
        [(beta-quad a b c d) (i32+ (i32+ a b) (i32+ c d))]))

    (: nominal-distinct-probe (→ (Values i32 i32 i32)))
    (define (nominal-distinct-probe)
      (let* ([a1 (sum-alpha (put (ebox) (values-at 0 (alpha-nil))))]
             [a2 (sum-alpha (put (ebox) (values-at 1 (alpha-quad 1 2 3 4))))]
             [b (mk-beta-quad 5 6 7 8)]
             [bv (view (b) (sum-beta-view b))]
             [b1 (sum-beta b)])
        (values (i32+ a1 a2) bv b1)))

    ;; 4. Scrutinee with side effects / calls evaluated exactly once.
    (: bump-and-wrap (→ (Box i32) LAsym))
    (define (bump-and-wrap counter)
      (let*-values ([(counter old) (swap counter 99)])
        (put (ebox) (values-at 1 (lquad old counter 3 4)))))

    (: id-view (→ (View Asym) (View Asym)))
    (define (id-view v) v)

    (: scrutinee-once-probe (→ (Values i32 i32)))
    (define (scrutinee-once-probe)
      (let* ([r1 (match/box [eb (bump-and-wrap (box-i32 42))]
                   [(lempty) (debox eb) 0]
                   [(lquad old c x y)
                    (debox eb)
                    (i32+ (i32+ old (unbox-i32 c)) (i32+ x y))])]
             [a (mk-quad 2 3 4 5)]
             [r2 (view (a)
                   (match (box-ref (id-view a))
                     [(empty) 0]
                     [(quad p q r s) (i32+ (i32+ p q) (i32+ r s))]))])
        (let ([_ (sum-asym a)])
          (values r1 r2))))

    ;; 5. Sparse 0-arm (Box (⊕ 0 Empty Quad)) in both match/box and box-ref.
    (: sparse-probe (→ (Values i32 i32)))
    (define (sparse-probe)
      (let* ([s (ann (put (ebox) (values-at 2 (quad 10 20 30 40)))
                     (Box (⊕ 0 Empty Quad)))]
             [v-res (view (s)
                      (match (box-ref s)
                        [(empty) 0]
                        [(quad a b c d) (i32+ (i32+ a b) (i32+ c d))]))]
             [m-res (match/box [eb s]
                      [(empty) (debox eb) 0]
                      [(quad a b c d) (debox eb) (i32+ (i32+ a b) (i32+ c d))])])
        (values v-res m-res)))

    ;; 6. Copy sum where matched value binding IS reused inside an arm (must not fuse unsafely).
    (: copy-val-reuse-probe (→ i32))
    (define (copy-val-reuse-probe)
      (let ([b (put (ebox) (ann (values-at 1 (quad 1 2 3 4)) (⊕ Empty Quad)))])
        (let-values ([(eb val) (take b)])
          (match val
            [(empty) (debox eb) 0]
            [(quad a b2 c d)
             (debox eb)
             (let ([again (match val
                            [(empty) 0]
                            [(quad x y z w) (i32+ (i32+ x y) (i32+ z w))])])
               (i32+ again (i32+ (i32+ a b2) (i32+ c d))))]))))))

(module+ test
  (require racket/file
           racket/match
           racket/port
           racket/string
           racket/system
           rackunit
           "../private/eval.rkt"
           "../private/lower.rkt"
           "../private/wasm-ir.rkt"
           "../private/wat.rkt"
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

  (define (parse-wabt-line expected-name line)
    (define prefix (string-append expected-name "() =>"))
    (unless (string-prefix? line prefix)
      (fail-check (format "unexpected wasm-interp output line for ~s: ~a" expected-name line)))
    (define trimmed (string-trim (substring line (string-length prefix))))
    (cond
      [(string=? trimmed "") (cons expected-name (eval-ok '()))]
      [(string=? trimmed "error: unreachable executed") (cons expected-name (eval-trap 'unreachable))]
      [else
       (define parts (map string-trim (string-split trimmed ",")))
       (define vals
         (for/list ([p (in-list parts)])
           (match (regexp-match #rx"^i32:(-?[0-9]+)$" p)
             [(list _ digits) (i32-bits (string->number digits))]
             [_ (fail-check (format "unexpected wasm-interp value: ~a" p))])))
       (cons expected-name (eval-ok vals))]))

  (define (run-path-c-module wat2wasm wasm-validate wasm-interp mod)
    (define func-by-id
      (for/hasheq ([fn (in-list (wasm-module-functions mod))])
        (values (wasm-func-id fn) fn)))
    (define zero-arg-exports
      (for/list ([exp (in-list (wasm-module-exports mod))]
                 #:when (and (eq? (wasm-export-kind exp) 'func)
                             (null? (wasm-func-params (hash-ref func-by-id (wasm-export-id exp))))))
        exp))
    (define dir (make-temporary-file "pre-racket-tlv-~a" 'directory))
    (define text-path (build-path dir "program.wat"))
    (define binary-path (build-path dir "program.wasm"))
    (dynamic-wind
      void
      (λ ()
        (display-to-file (wasm-module->wat mod) text-path)
        (run-tool wat2wasm text-path "-o" binary-path)
        (when wasm-validate (run-tool wasm-validate binary-path))
        (for/list ([exp (in-list zero-arg-exports)])
          (define name (wasm-export-name exp))
          (define output (run-tool wasm-interp "-V" "200000" "-r" name binary-path))
          (define lines (filter non-empty-string? (string-split output "\n")))
          (unless (= (length lines) 1)
            (fail-check (format "expected 1 output line for export ~a, got: ~s" name lines)))
          (parse-wabt-line name (car lines))))
      (λ () (delete-directory/files dir))))

  (test-case "TLV decoder benchmark (Box (⊕ ...) + View + legacy enum) matches Astra's 5 vectors with zero leaks"
    (define box-checked (compile-datums-checked tlv-box-program))
    (define enum-checked (compile-datums-checked tlv-enum-program))
    (define expected-box
      (for/list ([p (in-list tlv-expected-box-all)])
        (cons (car p) (eval-ok (cdr p)))))
    (define expected-enum
      (for/list ([p (in-list tlv-expected-consuming)])
        (cons (car p) (eval-ok (cdr p)))))
    (check-equal? (normalize-export-results (eval-pre-racket-exports box-checked))
                  expected-box)
    (check-equal? (normalize-export-results (eval-pre-racket-exports enum-checked))
                  expected-enum))

  (test-case "Two structurally identical nominal ADTs remain statically distinct under fusion"
    (check-exn
     #rx"expected"
     (λ ()
       (compile-datums-checked
        '((struct alpha-nil () #:type-name AlphaNil)
          (struct alpha-quad ([a : i32] [b : i32] [c : i32] [d : i32]) #:type-name AlphaQuad)
          (define-type AlphaSum (Box (⊕ AlphaNil AlphaQuad)))
          (struct beta-nil () #:type-name BetaNil)
          (struct beta-quad ([a : i32] [b : i32] [c : i32] [d : i32]) #:type-name BetaQuad)
          (define-type BetaSum (Box (⊕ BetaNil BetaQuad)))
          (: take-alpha (→ AlphaSum i32))
          (define (take-alpha x)
            (match/box [eb x]
              [(alpha-nil) (debox eb) 0]
              [(alpha-quad a b c d) (debox eb) (i32+ (i32+ a b) (i32+ c d))]))
          (: bad (→ i32))
          (define (bad) (take-alpha (put (ebox) (values-at 0 (beta-nil))))))))))

  (define wat2wasm (find-executable-path "wat2wasm"))
  (define wasm-validate (find-executable-path "wasm-validate"))
  (define wasm-interp (find-executable-path "wasm-interp"))

  (when (and wat2wasm wasm-interp)
    (for ([fixture (in-list
                    (list (cons "tlv-box-program" (compile-datums-checked tlv-box-program))
                          (cons "tlv-enum-program" (compile-datums-checked tlv-enum-program))
                          (cons "asymmetric-fusion-diff-program"
                                (compile-datums-checked asymmetric-fusion-diff-program))))])
      (match-define (cons label checked) fixture)
      (test-case (format "A ↔ C differential agreement: ~a" label)
        (define mod (lower-to-wasm checked))
        (define a-res (normalize-export-results (eval-pre-racket-exports checked)))
        (define c-res (run-path-c-module wat2wasm wasm-validate wasm-interp mod))
        (check-equal? c-res a-res
                      (format "A ↔ C mismatch on ~a:\n  Path A: ~s\n  Path C: ~s"
                              label a-res c-res))))))
