#lang racket/base

(require racket/list)

(provide option-program snapshot-program list-program page-program)

(define word-functions
  '((: box (∀ (t) (⊸ t (Box t))))
    (define (box x) (put (alloc) x))
    (: unbox (∀ (t) (⊸ (Box t) t)))
    (define (unbox b) (let* ([(⊗ d x) (take b)]) (free d) x))))

(define option-program
  `((enum (a) Option (none) (some a))

    (: keep-option (∀ (a) (⊸ (Box (Option a)) (Box (Option a)))))
    (define (keep-option option)
      (match option
        [(some d x) (some-put d x)]
        [(none d) (none-put d)]))

    ,@word-functions

    (: empty-number (⊸ (Box (Option i32))))
    (define (empty-number) (none))

    (: read-number (⊸ (Box (Option i32)) i32))
    (define (read-number option)
      (match option
        [(none d) (free d) 0]
        [(some d x) (free d) x]))

    (: option-probe (⊸ (⊗ i32 i32 i32)))
    (define (option-probe)
      (⊗ (read-number (empty-number))
         (read-number (keep-option (some 13)))
         (match (keep-option (some (box 29)))
           [(some d b) (free d) (unbox b)]
           [(none d) (free d) 0])))

    (: stamp (⊸ (Dest (Option (Box i32))) (Box i32) (Box (Option (Box i32)))))
    (define (stamp d b)
      (let* ([(⊗ b n) (peek b)]
             [(⊗ b old) (swap b (+ n 1))])
        (some-put d b)))

    (: once-probe (⊸ i32))
    (define (once-probe)
      (let* ([d (alloc)] [b (box 40)])
        (match (stamp d b)
          [(some d b) (free d) (unbox b)]
          [(none d) (free d) 0])))))

(define snapshot-program
  `((enum Ordering (less) (equal) (greater))
    (enum Single (only i32))
    (enum Packet (short) (long i32 (Box i32)))
    ,@word-functions

    (: rank (⊸ (Box Ordering) i32))
    (define (rank order)
      (match order
        [(greater d) (free d) 3]
        [(less d) (free d) 1]
        [(equal d) (free d) 2]))

    (: tags-probe (⊸ (⊗ i32 i32 i32 i32)))
    (define (tags-probe)
      (⊗ (rank (less)) (rank (equal)) (rank (greater))
         (match (only 77) [(only d x) (free d) x])))

    (: expand-packet (⊸ (Box Packet) (Box Packet)))
    (define (expand-packet packet)
      (match packet
        [(short d) (long-put d 81 (box 82))]
        [(long d n b) (long-put d n b)]))

    (: inspect-packet (⊸ (Box Packet) i32 (Box i32) (⊗ i32 i32 i32 i32)))
    (define (inspect-packet packet previous old)
      (match packet
        [(short d) (free d) (⊗ previous (unbox old) 0 0)]
        [(long d next new) (free d) (⊗ previous (unbox old) next (unbox new))]))

    (: rewrite-probe (⊸ (⊗ i32 i32 i32 i32)))
    (define (rewrite-probe)
      (match (long 11 (box 12))
        [(long d n old) (inspect-packet (expand-packet (short-put d)) n old)]
        [(short d) (free d) (⊗ 0 0 0 0)]))

    (: recycle-probe (⊸ (⊗ i32 i32 i32 i32)))
    (define (recycle-probe)
      (match (long 21 (box 22))
        [(short d) (free d) (⊗ 0 0 0 0)]
        [(long d n old)
         (free d)
         (inspect-packet (long 31 (box 32)) n old)]))))

(define list-program
  `((enum (a) Listof (null) (cons a (Box (Listof a))))
    (struct pair-words ([x : i32] [y : i32]) #:type-name PairWords)

    (: rev-onto (∀ (a) (⊸ (Box (Listof a)) (Box (Listof a)) (Box (Listof a)))))
    (define (rev-onto xs acc)
      (match xs
        [(null d) (free d) acc]
        [(cons d head tail) (rev-onto tail (cons-put d head acc))]))

    (: free-list (⊸ (Box (Listof i32)) 1))
    (define (free-list xs)
      (match xs
        [(null d) (free d)]
        [(cons d head tail) (free d) (free-list tail)]))

    ,@word-functions

    (: list-head (⊸ (Box (Listof i32)) (⊗ i32 (Box (Listof i32)))))
    (define (list-head xs)
      (match xs
        [(cons d head tail) (free d) (⊗ head tail)]
        [(null d) (⊗ 0 (null-put d))]))

    (: reverse-probe (⊸ (⊗ i32 i32 i32 i32)))
    (define (reverse-probe)
      (let* ([xs (rev-onto (cons 2 (cons 5 (cons 9 (null)))) (cons 7 (null)))]
             [(⊗ a xs) (list-head xs)]
             [(⊗ b xs) (list-head xs)]
             [(⊗ c xs) (list-head xs)]
             [(⊗ d xs) (list-head xs)])
        (free-list xs)
        (⊗ a b c d)))

    (: cycle-list (⊸ i32 1))
    (define (cycle-list n)
      (let* ([small (box n)]
             [pair (pair-words n n)]
             [xs (rev-onto (cons n (null)) (null))]
             [(⊗ d x y) (pair-words-take pair)]
             [(⊗ ds v) (take small)])
        (free d)
        (free ds)
        (free-list xs)))

    (: churn-lists (⊸ i32 1))
    (define (churn-lists n)
      (if n
          (begin ,@(make-list 12 '(cycle-list n)) (churn-lists (- n 1)))
          (⊗)))

    (: mixed-probe (⊸ (⊗ i32 i32 i32 i32)))
    (define (mixed-probe)
      (let* ([small (box 41)]
             [pair (pair-words 43 47)]
             [xs (cons 97 (null))]
             [(⊗) (churn-lists 500)]
             [(⊗ d x y) (pair-words-take pair)]
             [(⊗ n tail) (list-head xs)])
        (free d)
        (free-list tail)
        (⊗ (unbox small) x y n)))))

;; 91 frames each hold sixty 12-byte blocks. The next block ends at byte 65535.
(define pressure-slots
  (for/list ([index (in-range 60)]) (string->symbol (format "slot-~a" index))))

(define page-program
  `((enum Chunk (empty-chunk) (chunk i32 i32))

    (: read-and-free (⊸ (Box Chunk) i32))
    (define (read-and-free b)
      (match b
        [(empty-chunk d) (free d) 0]
        [(chunk d first last) (free d) last]))

    (: release-and-value (⊸ (Dest Chunk) i32))
    (define (release-and-value d) (begin (free d) 73))

    (: pressure-leaf (⊸ i32 i32))
    (define (pressure-leaf mode)
      (let ([spare (ann (alloc) (Dest Chunk))])
        (if (< mode 1)
            (read-and-free (chunk-put spare 11 73))
            (if (< mode 2)
                (read-and-free (chunk 11 (release-and-value spare)))
                (let ([extra (chunk 11 73)])
                  (begin (free spare) (read-and-free extra)))))))

    (: pressure (⊸ i32 i32 i32))
    (define (pressure n mode)
      (if n
          (let* (,@(for/list ([slot (in-list pressure-slots)])
                     `(,slot (ann (alloc) (Dest Chunk))))
                 [result (pressure (- n 1) mode)])
            ,@(for/list ([slot (in-list pressure-slots)]) `(free ,slot))
            result)
          (pressure-leaf mode)))

    (: page-end (⊸ i32))
    (define (page-end) (pressure 91 0))
    (: full-constructor (⊸ i32))
    (define (full-constructor) (pressure 91 1))
    (: one-too-many (⊸ i32))
    (define (one-too-many) (pressure 91 2))))
