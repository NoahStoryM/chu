#lang racket/base

(require racket/list
         racket/port
         racket/runtime-path
         "../main.rkt")

(provide compile-datums demo-wat polymorphic-program climb-program
         copy-operations copy-kind-program structure-program struct-match-program)

(define (compile-datums forms)
  (compile-chu (map (λ (form) (datum->syntax #f form)) forms)))

(define-runtime-path demo "../examples/demo.rkt")

;; Read the fixture independently of collection installation. Running the file
;; with Racket exercises the #lang entry point as well.
(define (demo-wat)
  (call-with-input-file demo
    (λ (in)
      (port-count-lines! in)
      (read-line in)
      (compile-chu (port->list (λ (in) (read-syntax demo in)) in)))))

(define polymorphic-program
  '((: box (∀ (t) (⊸ t (Box t))))
    (define (box v) (put (alloc) v))

    (: unbox (∀ (t) (⊸ (Box t) t)))
    (define (unbox b)
      (let* ([(⊗ d v) (take b)])
        (free d)
        v))

    (: flip (∀ (a b) (⊸ a b (⊗ b a))))
    (define (flip a b) (⊗ b a))

    (: new-slot (∀ ([t : Type]) (⊸ 1 (Dest t))))
    (define (new-slot) (ann (alloc) (Dest t)))

    (: polymorphic-demo (⊸ 1 (⊗ i32 i32 i32)))
    (define (polymorphic-demo)
      (let* ([slot (unbox (box (new-slot)))]
             [(⊗ inner n) (flip (unbox (put slot 17)) (box 31))])
        (⊗ n (unbox inner) (unbox (unbox (box (box 23)))))))))

;; Polymorphic recursion fixture from the review in issue #3.
(define climb-program
  '((: box (∀ (t) (⊸ t (Box t))))
    (define (box v) (put (alloc) v))
    (: unbox (∀ (t) (⊸ (Box t) t)))
    (define (unbox b) (let* ([(⊗ d v) (take b)]) (free d) v))

    (: climb (∀ (t) (⊸ i32 t t)))
    (define (climb n x)
      (if n (unbox (climb (- n 1) (box x))) (ann x t)))

    (: probe (⊸ (⊗ i32 i32)))
    (define (probe)
      (let* ([d (ann (alloc) (Dest i32))]
             [b (put (climb 3 d) 37)])
        (⊗ (climb 4 11) (unbox b))))))

(define copy-operations
  '((: set-box (∀ ([t : Copy]) (⊸ (Box t) t (Box t))))
    (define (set-box b v)
      (let ([(⊗ b2 _old) (swap b v)]) b2))

    (: dup (∀ ([t : Copy]) (⊸ t (⊗ t t))))
    (define (dup x) (⊗ x x))

    (: drop (∀ ([t : Copy]) (⊸ t 1)))
    (define (drop x) (⊗))))

(define copy-kind-program
  (append
   copy-operations
   '((: box (∀ (t) (⊸ t (Box t))))
     (define (box v) (put (alloc) v))
     (: unbox (∀ (t) (⊸ (Box t) t)))
     (define (unbox b) (let* ([(⊗ d v) (take b)]) (free d) v))

     (: word-id (∀ ([t : Word]) (⊸ t t)))
     (define (word-id x) x)
     (: copy-round-trip (∀ ([t : Copy]) (⊸ t t)))
     (define (copy-round-trip x) (word-id (unbox (box x))))

     (: read-box (∀ ([t : Copy]) (⊸ (Box t) (⊗ (Box t) t))))
     (define (read-box b) (peek b))

     (: copy-probe (⊸ (⊗ i32 i32 i32)))
     (define (copy-probe)
       (let* ([(⊗ x y) (dup (copy-round-trip 7))]
              [(⊗ b before) (read-box (box x))]
              [b (set-box b (+ y 26))]
              [(⊗ b after) (read-box b)])
         (drop (unbox b))
         (⊗ x before after))))))

(define structure-program
  `((struct point ([x : i32] [y : i32]) #:type-name Point)
    (struct (a b) pair ([fst : a] [snd : b]) #:type-name Pair)
    (struct node ([val : i32] [next : (Dest Node)]) #:type-name Node)

    (: box (∀ (t) (⊸ t (Box t))))
    (define (box v) (put (alloc) v))
    (: unbox (∀ (t) (⊸ (Box t) t)))
    (define (unbox b) (let* ([(⊗ d v) (take b)]) (free d) v))

    ;; Run first so the small block and guard start next to each other. Reusing
    ;; the small block for a Point would overwrite the guard's word.
    (: bucket-probe (⊸ (⊗ i32 i32 i32 i32)))
    (define (bucket-probe)
      (let* ([small (box 5)]
             [guard (box 41)]
             [(⊗ d x y) (point-take (point 11 12))]
             [(⊗) (free d)]
             [old (unbox small)]
             [p (point 101 102)]
             [small (box 72)]
             [(⊗ d x y) (point-take p)])
        (free d)
        (churn-points 700)
        (⊗ (unbox guard) (unbox small) x y)))

    (: point-probe (⊸ (⊗ i32 i32 i32 i32 i32)))
    (define (point-probe)
      (let* ([d (ann (alloc) (Dest Point))]
             [p (point-put d 10 20)]
             [(⊗ p before) (point-x p)]
             [(⊗ p old) (point-swap-x p 14)]
             [(⊗ p swapped) (point-x p)]
             [p (point-set-x p 19)]
             [(⊗ d x y) (point-take p)]
             [p (point-put d (+ x y) old)]
             [(⊗ d sum previous) (point-take p)])
        (free d)
        (⊗ before swapped x sum previous)))

    (: pair-probe (⊸ (⊗ i32 i32 i32)))
    (define (pair-probe)
      (let* ([p (pair 7 (box 31))]
             [(⊗ p fst) (pair-fst p)]
             [(⊗ p old) (pair-swap-snd p (box 42))]
             [(⊗ d tag new) (pair-take p)])
        (free d)
        (⊗ fst (unbox old) (unbox new))))

    (: node-probe (⊸ i32))
    (define (node-probe)
      (let* ([node (node 77 (alloc))]
             [(⊗ d v tail) (node-take node)])
        (free tail)
        (free d)
        v))

    (: recycle-point (⊸ 1))
    (define (recycle-point)
      (let ([(⊗ d x y) (point-take (point 1 2))])
        (free d)))

    ;; The probe recycles 8,400 points, too many to fit on one page with bump
    ;; allocation alone.
    (: churn-points (⊸ i32 1))
    (define (churn-points n)
      (if n
          (begin ,@(make-list 12 '(recycle-point)) (churn-points (- n 1)))
          (⊗)))))

(define struct-match-program
  '((struct point ([x : i32] [y : i32]) #:type-name Point)
    (struct (a b) pair ([fst : a] [snd : b]) #:type-name Pair)
    (struct node ([val : i32] [next : (Dest Node)]) #:type-name Node)

    (: box (∀ (t) (⊸ t (Box t))))
    (define (box v) (put (alloc) v))
    (: unbox (∀ (t) (⊸ (Box t) t)))
    (define (unbox b) (let* ([(⊗ d v) (take b)]) (free d) v))

    (: point-match-probe (⊸ (⊗ i32 i32 i32 i32)))
    (define (point-match-probe)
      (match (point 10 20)
        [(point d x y)
         (match (point-put d 31 42)
           [(point d new-x new-y)
            (free d)
            (⊗ x y new-x new-y)])]))

    (: flip-fields (∀ (a b) (⊸ (Box (Pair a b)) (⊗ (Dest (Pair a b)) b a))))
    (define (flip-fields p)
      (match p [(pair d x y) (⊗ d y x)]))

    (: pair-match-probe (⊸ (⊗ i32 i32 i32 i32)))
    (define (pair-match-probe)
      (match (pair 7 (box 31))
        [(pair d n old)
         (free d)
         (let* ([(⊗ d new new-n) (flip-fields (pair 9 (box 42)))])
           (free d)
           (⊗ n (unbox old) new-n (unbox new)))]))

    (: node-match-probe (⊸ i32))
    (define (node-match-probe)
      (match (node 77 (alloc))
        [(node d value next)
         (free next)
         (free d)
         value]))))
