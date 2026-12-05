#lang racket/base

(require racket/list)

(provide option-program snapshot-program tagless-program list-program page-program)

(define word-functions
  '((: box (∀ (t) (⊸ t (Box t))))
    (define (box x) (put (ebox) x))
    (: unbox (∀ (t) (⊸ (Box t) t)))
    (define (unbox b) (let*-values ([(eb x) (take b)]) (debox eb) x))))

(define option-program
  `((enum (a) Option (none) (some a))

    (: keep-option (∀ (a) (⊸ (Box (Option a)) (Box (Option a)))))
    (define (keep-option option)
      (match/enum [eb option]
        [(some x) (some-put eb x)]
        [(none) (none-put eb)]))

    ,@word-functions

    (: empty-number (⊸ (Box (Option i32))))
    (define (empty-number) (none))

    (: read-number (⊸ (Box (Option i32)) i32))
    (define (read-number option)
      (match/enum [eb option]
        [(none) (debox eb) 0]
        [(some x) (debox eb) x]))

    (: option-probe (⊸ (⊗ i32 i32 i32)))
    (define (option-probe)
      (values (read-number (empty-number))
              (read-number (keep-option (some 13)))
              (match/enum [eb (keep-option (some (box 29)))]
                [(some b) (debox eb) (unbox b)]
                [(none) (debox eb) 0])))

    (: stamp (⊸ (EBox (Option (Box i32))) (Box i32) (Box (Option (Box i32)))))
    (define (stamp eb b)
      (let*-values ([(b n) (peek b)]
                    [(b old) (swap b (i32+ n 1))])
        (some-put eb b)))

    (: once-probe (⊸ i32))
    (define (once-probe)
      (let* ([eb (ebox)] [b (box 40)])
        (match/enum [eb (stamp eb b)]
          [(some b) (debox eb) (unbox b)]
          [(none) (debox eb) 0])))))

(define snapshot-program
  `((enum Ordering (less) (equal) (greater))
    (enum Single (only i32))
    (enum Packet (short) (long i32 (Box i32)))
    ,@word-functions

    (: rank (⊸ (Box Ordering) i32))
    (define (rank order)
      (match/enum [eb order]
        [(greater) (debox eb) 3]
        [(less) (debox eb) 1]
        [(equal) (debox eb) 2]))

    (: tags-probe (⊸ (⊗ i32 i32 i32 i32)))
    (define (tags-probe)
      (values (rank (less)) (rank (equal)) (rank (greater))
              (match/enum [eb (only 77)] [(only x) (debox eb) x])))

    (: expand-packet (⊸ (Box Packet) (Box Packet)))
    (define (expand-packet packet)
      (match/enum [eb packet]
        [(short) (long-put eb 81 (box 82))]
        [(long n b) (long-put eb n b)]))

    (: inspect-packet (⊸ (Box Packet) i32 (Box i32) (⊗ i32 i32 i32 i32)))
    (define (inspect-packet packet previous old)
      (match/enum [eb packet]
        [(short) (debox eb) (values previous (unbox old) 0 0)]
        [(long next new) (debox eb) (values previous (unbox old) next (unbox new))]))

    (: rewrite-probe (⊸ (⊗ i32 i32 i32 i32)))
    (define (rewrite-probe)
      (match/enum [eb (long 11 (box 12))]
        [(long n old) (inspect-packet (expand-packet (short-put eb)) n old)]
        [(short) (debox eb) (values 0 0 0 0)]))

    (: recycle-probe (⊸ (⊗ i32 i32 i32 i32)))
    (define (recycle-probe)
      (match/enum [eb (long 21 (box 22))]
        [(short) (debox eb) (values 0 0 0 0)]
        [(long n old)
         (debox eb)
         (inspect-packet (long 31 (box 32)) n old)]))))

(define tagless-program
  `((enum (a) Packet (packet i32 a))
    (enum (a) Unit (unit))
    (struct pair-words ([x : i32] [y : i32]) #:type-name PairWords)
    ,@word-functions

    (: tagless-snapshot (⊸ (⊗ i32 i32 i32 i32)))
    (define (tagless-snapshot)
      (let ([slot (box 37)])
        (match/enum [slot (packet 11 slot)]
          [(packet old-number old-box)
           (match/enum [eb (packet-put slot 99 (box 51))]
             [(packet new-number new-box)
              (debox eb)
              (match/enum [eb (put (ebox) (pair-words 101 102))]
                [(pair-words x y)
                 (debox eb)
                 (values (i32+ old-number x) (i32+ new-number y)
                         (unbox old-box) (unbox new-box))])])])))

    (: cycle-units (⊸ i32 1))
    (define (cycle-units count)
      (if (s32< count 1)
          (values)
          (match/enum [eb (ann (unit) (Box (Unit i32)))]
            [(unit)
             (match/enum [eb (unit-put eb)]
               [(unit) (debox eb) (cycle-units (i32- count 1))])])))

    ;; Exceed one page's allocation capacity while keeping call depth bounded.
    (: cycle-unit-batches (⊸ i32 1))
    (define (cycle-unit-batches count)
      (if (s32< count 1)
          (values)
          (begin
            (cycle-units 200)
            (cycle-unit-batches (i32- count 1)))))

    (: tagless-unit-probe (⊸ i32))
    (define (tagless-unit-probe)
      (let ([sentinel (box 23)])
        (begin
          (cycle-unit-batches 100)
          (unbox sentinel))))))

(define list-program
  `((enum (a) Listof (null) (cons a (Box (Listof a))))
    (struct pair-words ([x : i32] [y : i32]) #:type-name PairWords)

    (: rev-onto (∀ (a) (⊸ (Box (Listof a)) (Box (Listof a)) (Box (Listof a)))))
    (define (rev-onto xs acc)
      (match/enum [eb xs]
        [(null) (debox eb) acc]
        [(cons head tail) (rev-onto tail (cons-put eb head acc))]))

    (: free-list (⊸ (Box (Listof i32)) 1))
    (define (free-list xs)
      (match/enum [eb xs]
        [(null) (debox eb)]
        [(cons head tail) (debox eb) (free-list tail)]))

    ,@word-functions

    (: list-head (⊸ (Box (Listof i32)) (⊗ i32 (Box (Listof i32)))))
    (define (list-head xs)
      (match/enum [eb xs]
        [(cons head tail) (debox eb) (values head tail)]
        [(null) (values 0 (null-put eb))]))

    (: reverse-probe (⊸ (⊗ i32 i32 i32 i32)))
    (define (reverse-probe)
      (let*-values ([(xs) (rev-onto (cons 2 (cons 5 (cons 9 (null)))) (cons 7 (null)))]
                    [(a xs) (list-head xs)]
                    [(b xs) (list-head xs)]
                    [(c xs) (list-head xs)]
                    [(d xs) (list-head xs)])
        (free-list xs)
        (values a b c d)))

    (: cycle-list (⊸ i32 1))
    (define (cycle-list n)
      (let*-values ([(small) (box n)]
                    [(pair) (pair-words-put (ebox) n n)]
                    [(xs) (rev-onto (cons n (null)) (null))]
                    [(eb x y) (pair-words-take pair)]
                    [(ebs v) (take small)])
        (debox eb)
        (debox ebs)
        (free-list xs)))

    (: churn-lists (⊸ i32 1))
    (define (churn-lists n)
      (if (i32!= n 0)
          (begin ,@(make-list 12 '(cycle-list n)) (churn-lists (i32- n 1)))
          (values)))

    (: mixed-probe (⊸ (⊗ i32 i32 i32 i32)))
    (define (mixed-probe)
      (let*-values ([(small) (box 41)]
                    [(pair) (put (ebox) (pair-words 43 47))]
                    [(xs) (cons 97 (null))]
                    [() (churn-lists 500)]
                    [(eb x y) (pair-words-take pair)]
                    [(n tail) (list-head xs)])
        (debox eb)
        (free-list tail)
        (values (unbox small) x y n)))))

;; 91 frames each hold sixty 12-byte blocks. The next block ends at byte 65535.
(define pressure-slots
  (for/list ([index (in-range 60)]) (string->symbol (format "slot-~a" index))))

(define page-program
  `((enum Chunk (empty-chunk) (chunk i32 i32))

    (: read-and-free (⊸ (Box Chunk) i32))
    (define (read-and-free b)
      (match/enum [eb b]
        [(empty-chunk) (debox eb) 0]
        [(chunk first last) (debox eb) last]))

    (: release-and-value (⊸ (EBox Chunk) i32))
    (define (release-and-value eb) (begin (debox eb) 73))

    (: pressure-leaf (⊸ i32 i32))
    (define (pressure-leaf mode)
      (let ([spare (ann (ebox) (EBox Chunk))])
        (if (s32< mode 1)
            (read-and-free (chunk-put spare 11 73))
            (if (s32< mode 2)
                (read-and-free (chunk 11 (release-and-value spare)))
                (let ([extra (chunk 11 73)])
                  (begin (debox spare) (read-and-free extra)))))))

    (: pressure (⊸ i32 i32 i32))
    (define (pressure n mode)
      (if (i32!= n 0)
          (let* (,@(for/list ([slot (in-list pressure-slots)])
                     `(,slot (ann (ebox) (EBox Chunk))))
                 [result (pressure (i32- n 1) mode)])
            ,@(for/list ([slot (in-list pressure-slots)]) `(debox ,slot))
            result)
          (pressure-leaf mode)))

    (: page-end (⊸ i32))
    (define (page-end) (pressure 91 0))
    (: full-constructor (⊸ i32))
    (define (full-constructor) (pressure 91 1))
    (: one-too-many (⊸ i32))
    (define (one-too-many) (pressure 91 2))))
