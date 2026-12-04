#lang racket/base

(require racket/port
         racket/runtime-path
         "../main.rkt")

(provide compile-datums demo-wat polymorphic-program climb-program
         copy-operations copy-kind-program)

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
      (let ([(⊗ d v) (take b)]
            [(⊗) (free d)])
        v))

    (: flip (∀ (a b) (⊸ a b (⊗ b a))))
    (define (flip a b) (⊗ b a))

    (: new-slot (∀ ([t : Type]) (⊸ 1 (Dest t))))
    (define (new-slot) (ann (alloc) (Dest t)))

    (: polymorphic-demo (⊸ 1 (⊗ i32 i32 i32)))
    (define (polymorphic-demo)
      (let ([slot (unbox (box (new-slot)))]
            [(⊗ inner n) (flip (unbox (put slot 17)) (box 31))])
        (⊗ n (unbox inner) (unbox (unbox (box (box 23)))))))))

;; Polymorphic recursion fixture from the review in issue #3.
(define climb-program
  '((: box (∀ (t) (⊸ t (Box t))))
    (define (box v) (put (alloc) v))
    (: unbox (∀ (t) (⊸ (Box t) t)))
    (define (unbox b) (let ([(⊗ d v) (take b)] [(⊗) (free d)]) v))

    (: climb (∀ (t) (⊸ i32 t t)))
    (define (climb n x)
      (if n (unbox (climb (- n 1) (box x))) (ann x t)))

    (: probe (⊸ (⊗ i32 i32)))
    (define (probe)
      (let ([d (ann (alloc) (Dest i32))]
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
     (define (unbox b) (let ([(⊗ d v) (take b)] [(⊗) (free d)]) v))

     (: word-id (∀ ([t : Word]) (⊸ t t)))
     (define (word-id x) x)
     (: copy-round-trip (∀ ([t : Copy]) (⊸ t t)))
     (define (copy-round-trip x) (word-id (unbox (box x))))

     (: read-box (∀ ([t : Copy]) (⊸ (Box t) (⊗ (Box t) t))))
     (define (read-box b) (peek b))

     (: copy-probe (⊸ (⊗ i32 i32 i32)))
     (define (copy-probe)
       (let ([(⊗ x y) (dup (copy-round-trip 7))]
             [(⊗ b before) (read-box (box x))]
             [b (set-box b (+ y 26))]
             [(⊗ b after) (read-box b)]
             [(⊗) (drop (unbox b))])
         (⊗ x before after))))))
