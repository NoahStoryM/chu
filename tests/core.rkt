#lang racket/base

(require racket/match
         rackunit
         "../ast.rkt"
         "../types.rkt"
         "support.rkt")

(module+ test
  (test-case "Surface signatures normalize to binary arrows over tensor bundles"
    (define forms
      '((: start (⊸ i32))
        (define (start) 1)
        (: pair (⊸ i32 i32 (⊗ i32 i32)))
        (define (pair x y) (⊗ x y))
        (: done (⊸ 1))
        (define (done) (⊗))))
    (check-equal? (map definition-scheme
                       (parse-module (map (lambda (form) (datum->syntax #f form)) forms)))
                  '((∀ () (⊸ (⊗) (⊗ i32)))
                    (∀ () (⊸ (⊗ i32 i32) (⊗ i32 i32)))
                    (∀ () (⊸ (⊗) (⊗))))))

  (test-case "Scheme normalization expands shorthand and preserves canonical schemes"
    (define expected '(∀ ([t : Type] [u : Type]) (⊸ (⊗ (Dest t) u) (⊗ (Box t) u))))
    (check-equal? (normalize-scheme #'(∀ (t [u : Type]) (⊸ (Dest t) u (⊗ (Box t) u))))
                  expected)
    (check-equal? (normalize-scheme (datum->syntax #f expected)) expected)
    (check-equal? (normalize-scheme #'(⊸ i32 i32 i32))
                  '(∀ () (⊸ (⊗ i32 i32) (⊗ i32)))))

  (test-case "Scheme normalization rejects invalid declarations before instantiation"
    (for ([malformed (in-list (list #'(∀ (t [t : Type]) (⊸ (Dest t)))
                                    #'(∀ ([t : Unrestricted]) (⊸ (Dest t)))
                                    #'(∀ (t) (⊸ (Dest u)))
                                    #'(∀ (t) (⊸ (Dest t t)))))])
      (check-exn exn:fail:syntax? (lambda () (normalize-scheme malformed)))))

  (test-case "Zero-input signatures accept 1, the empty tensor, or no inputs"
    (for ([source (in-list (list #'(⊸ 1 (Dest i32))
                                 #'(⊸ (⊗) (Dest i32))
                                 #'(⊸ (Dest i32))))])
      (check-equal? (normalize-signature source) '(⊸ (⊗) (⊗ (Dest i32))))))

  (test-case "Different instantiations share one Wasm function per definition"
    (match-define `(module ,fields ...) (read (open-input-string (compile-datums polymorphic-program))))
    (define user-functions
      (for/list ([field (in-list fields)]
                 #:when (match field
                          [`(func ,id ,_ ...) (regexp-match? #rx"^[$]f[0-9]+$" (symbol->string id))]
                          [_ #f]))
        (cadr field)))
    (check-equal? user-functions '($f0 $f1 $f2 $f3 $f4))
    (check-equal? (filter (lambda (field) (eq? (car field) 'export)) fields)
                  '((export "polymorphic-demo" (func $f4)))))

  (test-case "Quantified signatures share each parameter within one fresh instance"
    (define scheme '(∀ ([a : Type] [b : Type]) (⊸ (⊗ (Box (Dest a)) b) (⊗ b (Box a)))))
    (match-define `(⊸ (⊗ (Box (Dest ,a)) ,b) (⊗ ,result-b (Box ,result-a)))
      (instantiate-signature scheme gensym))
    (check-eq? a result-a)
    (check-eq? b result-b)
    (check-not-eq? a b)
    (match-define `(⊸ (⊗ (Box (Dest ,next-a)) ,next-b) ,_)
      (instantiate-signature scheme gensym))
    (check-not-eq? a next-a)
    (check-not-eq? b next-b))

  (test-case "The empty scheme instantiates its monomorphic arrow without fresh variables"
    (define arrow '(⊸ (⊗ (Box i32)) (⊗ (Dest i32) i32)))
    (check-equal? (instantiate-signature `(∀ () ,arrow)
                                         (lambda () (fail-check "expected no fresh variables")))
                  arrow))

  (test-case "Instantiation requires explicit binders in a signature scheme"
    (for ([noncanonical (in-list '((∀ (t) (⊸ (⊗) (⊗ (Dest t))))
                                    (⊸ (⊗ i32) (⊗ i32))))])
      (check-exn exn:fail:contract? (lambda () (instantiate-signature noncanonical gensym)))))

  (test-case "Demo checks and emits scalar-only exports"
    (define wat (demo-wat))
    (check-regexp-match #rx"lifecycle" wat)
    (check-regexp-match #rx"[(]result i32 i32 i32[)]" wat)
    (check-regexp-match #rx"i32.lt_s" wat)
    (check-false (regexp-match? #rx"inc-box|put-abs|replace-inner|Box|Dest" wat)))

  (test-case "inc-box emits a single load and store, with no allocator call"
    (define wat
      (compile-datums
       '((: inc-box (⊸ (Box i32) (Box i32)))
         (define (inc-box b)
           (let ([(⊗ d v) (take b)]) (put d (+ v 1)))))))
    (define function (cadr (regexp-split #rx"[$]f0" wat)))
    (check-equal? (length (regexp-match* #rx"i32.load" function)) 1)
    (check-equal? (length (regexp-match* #rx"i32.store" function)) 1)
    (check-false (regexp-match? #rx"call" function)))

  (test-case "Allocate an explicitly annotated empty slot and free it"
    (define wat
      (compile-datums
       '((: demo (⊸ 1))
         (define (demo) (free (ann (alloc) (Dest (Box i32))))))))
    (check-regexp-match #rx"[$]alloc" wat)
    (check-regexp-match #rx"[$]free" wat))

  (test-case "Infer element types through sequential bindings and a later user call"
    (check-not-exn
     (lambda ()
       (compile-datums
        '((: create (⊸ (Box i32)))
          (define (create) (let ([d (alloc)] [x 42]) (put d x)))
          (: release (⊸ (Dest i32) (⊗)))
          (define (release d) (free d))
          (: main (⊸ i32))
          (define (main)
            (let ([d (alloc)]
                  [(⊗) (release d)]
                  [(⊗ d n) (take (create))]
                  [(⊗) (free d)])
              (+ n n))))))))

  (test-case "Branch ownership is compared after the condition"
    (check-not-exn
     (lambda ()
       (compile-datums
        '((: condition (⊸ (Dest i32) i32))
          (define (condition scratch) (let ([(⊗) (free scratch)]) -1))
          (: main (⊸ (Dest i32) (Dest i32) (⊗ i32 i32)))
          (define (main scratch d)
            (if (condition scratch)
                (let ([(⊗) (free d)]) (⊗ 1 2))
                (let ([(⊗) (free d)]) (⊗ 3 4)))))))))

  (test-case "The two arms may consume the same bindings in different orders"
    (check-not-exn
     (lambda ()
       (compile-datums
        '((: dispose (⊸ i32 (Dest i32) (Dest i32) 1))
          (define (dispose flag a b)
            (if flag
                (let ([(⊗) (free a)]) (free b))
                (let ([(⊗) (free b)]) (free a)))))))))

  (define (reject label message forms)
    (test-case label
      (check-exn (lambda (exn) (and (exn:fail:syntax? exn)
                                    (regexp-match? message (exn-message exn))))
                 (lambda () (compile-datums forms)))))

  (reject "A polymorphic parameter must be consumed" #rx"unused linear binding: x"
          '((: bad (∀ (t) (⊸ t 1)))
            (define (bad x) (⊗))))
  (reject "A polymorphic parameter cannot be duplicated" #rx"linear binding already consumed: x"
          '((: bad (∀ (t) (⊸ t (⊗ t t))))
            (define (bad x) (⊗ x x))))
  (reject "An abstract type cannot be used in scalar arithmetic" #rx"expected i32, got t"
          '((: bad (∀ (t) (⊸ t i32)))
            (define (bad x) (+ x 1))))
  (reject "An abstract type cannot serve as a condition" #rx"if condition: expected i32, got t"
          '((: bad (∀ (t) (⊸ t i32)))
            (define (bad x) (if x 1 0))))
  (reject "An abstract payload cannot be copied out of a box" #rx"peek argument 1: expected [(]Box i32[)], got [(]Box t[)]"
          '((: bad (∀ (t) (⊸ (Box t) (⊗ (Box t) t))))
            (define (bad b) (peek b))))
  (reject "An abstract type cannot be treated as a destination" #rx"free argument 1: expected [(]Dest [?][)], got t"
          '((: bad (∀ (t) (⊸ t 1)))
            (define (bad x) (free x))))
  (reject "Distinct quantified parameters cannot be unified" #rx"bad return: expected b, got a"
          '((: bad (∀ (a b) (⊸ a b)))
            (define (bad x) x)))
  (reject "Type parameter scope ends with its function" #rx"bound type variable"
          '((: identity (∀ (t) (⊸ t t)))
            (define (identity x) x)
            (: bad (⊸ (Dest i32)))
            (define (bad) (ann (alloc) (Dest t)))))
  (reject "An allocation with a cyclic constraint has an infinite type" #rx"put argument 2: infinite type [(]occurs check failed"
          '((: bad (⊸ (Box i32)))
            (define (bad) (let ([d (alloc)]) (put d d)))))

  (reject "A Box cannot be freed" #rx"free argument 1: expected [(]Dest"
          '((: bad (⊸ (Box i32) 1))
            (define (bad b) (free b))))
  (reject "A Dest cannot be taken" #rx"take argument 1: expected [(]Box"
          '((: bad (⊸ (Dest i32) (⊗ (Dest i32) i32)))
            (define (bad d) (take d))))
  (reject "A Dest cannot be peeked" #rx"peek argument 1: expected [(]Box"
          '((: bad (⊸ (Dest i32) (⊗ (Box i32) i32)))
            (define (bad d) (peek d))))
  (reject "A nested box cannot be peeked" #rx"peek argument 1: expected [(]Box i32[)], got [(]Box [(]Box i32[)][)]"
          '((: bad (⊸ (Box (Box i32)) (⊗ (Box i32) i32)))
            (define (bad b) (peek b))))
  (reject "A Box parameter cannot leak" #rx"unused linear binding: b"
          '((: bad (⊸ (Box i32) i32))
            (define (bad b) 0)))
  (reject "A Dest let binding cannot leak" #rx"unused linear binding: d"
          '((: bad (⊸ (Box i32) i32))
            (define (bad b) (let ([(⊗ d v) (take b)]) v))))
  (reject "The inner box returned by swap cannot leak" #rx"unused linear binding: old-inner"
          '((: bad (⊸ (Box (Box i32)) (Box i32) (Box (Box i32))))
            (define (bad outer new)
              (let ([(⊗ outer2 old-inner) (swap outer new)]) outer2))))
  (reject "A swap argument cannot alias a value consumed by an earlier argument"
          #rx"linear binding already consumed: b"
          '((: bad (⊸ (Box i32) (⊗ (Box (Box i32)) (Box i32))))
            (define (bad b) (swap (put (alloc) b) b))))
  (reject "A linear value cannot be returned twice" #rx"linear binding already consumed: b"
          '((: bad (⊸ (Box i32) (⊗ (Box i32) (Box i32))))
            (define (bad b) (⊗ b b))))
  (reject "Branches must consume the same bindings" #rx"then only: a; else only: b"
          '((: bad (⊸ i32 (Box i32) (Box i32) (Box i32)))
            (define (bad flag a b) (if flag a b))))
  (reject "A shadowed binding has its own identity" #rx"else only: d"
          '((: bad (⊸ i32 (Dest i32) 1))
            (define (bad flag d)
              (if flag (let ([d (ann (alloc) (Dest i32))]) (free d)) (free d)))))
  (reject "Branch results must have the same Chu types even after identical erasure"
          #rx"if branch result: expected [(]Box"
          '((: bad (⊸ i32 (Box i32) (Box i32)))
            (define (bad flag b)
              (if flag b (let ([(⊗ d v) (take b)]) d)))))
  (reject "A branch condition must produce i32" #rx"if condition: expected i32"
          '((: bad (⊸ (Box i32) i32))
            (define (bad b) (if b 1 0))))
  (reject "A tensor pattern must match the producer arity" #rx"let pattern: expected 1 value"
          '((: bad (⊸ (Box i32) i32))
            (define (bad b) (let ([v (take b)]) 0))))
  (reject "An alloc with no element constraints needs ann" #rx"alloc: cannot infer"
          '((: bad (⊸ 1))
            (define (bad) (let ([d (alloc)]) (free d)))))
  (reject "Conflicting alloc constraints are rejected" #rx"put argument 2: expected [(]Box"
          '((: bad (⊸ (Box (Box i32))))
            (define (bad)
              (let ([d (alloc)] [d (ann d (Dest (Box i32)))])
                (put d 3))))))
