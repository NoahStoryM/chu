#lang racket/base

(require racket/port
         racket/runtime-path
         "../main.rkt")

(provide compile-datums demo-wat polymorphic-program)

(define (compile-datums forms)
  (compile-chu (map (lambda (form) (datum->syntax #f form)) forms)))

(define-runtime-path demo "../examples/demo.rkt")

;; Read the fixture independently of collection installation. Running the file
;; with Racket exercises the #lang entry point as well.
(define (demo-wat)
  (call-with-input-file demo
    (lambda (in)
      (port-count-lines! in)
      (read-line in)
      (compile-chu (port->list (lambda (in) (read-syntax demo in)) in)))))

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
