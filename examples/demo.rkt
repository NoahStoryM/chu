#lang chu

(: box (∀ (t) (⊸ t (Box t))))
(define (box v) (put (alloc) v))

(: unbox (∀ (t) (⊸ (Box t) t)))
(define (unbox b)
  (let ([(⊗ d v) (take b)]
        [(⊗) (free d)])
    v))

(: inc-box (⊸ (Box i32) (Box i32)))
(define (inc-box b)
  (let ([(⊗ d v) (take b)])
    (put d (+ v 1))))

(: put-abs (⊸ (Dest i32) i32 (Box i32)))
(define (put-abs d x)
  (if (< x 0)
      (put d (- 0 x))
      (put d x)))

(: replace-inner (⊸ (Box (Box i32)) (Box i32) (Box (Box i32))))
(define (replace-inner outer new-inner)
  (let ([(⊗ outer2 old-inner) (swap outer new-inner)]
        [(⊗ d _v) (take old-inner)]
        [(⊗) (free d)])
    outer2))

(: lifecycle (⊸ (⊗ i32 i32 i32)))
(define (lifecycle)
  (let ([d (alloc)]
        [b (put d 41)]
        [b (inc-box b)]
        [(⊗ b before) (peek b)]
        [(⊗ b replaced) (swap b 7)]
        [(⊗ d final) (take b)]
        [(⊗) (free d)])
    (⊗ before replaced final)))

(: abs-demo (⊸ (⊗ i32 i32)))
(define (abs-demo)
  (⊗ (unbox (put-abs (alloc) -7))
     (unbox (put-abs (alloc) 5))))

(: nested-demo (⊸ i32))
(define (nested-demo)
  (unbox (unbox (replace-inner (box (box 11)) (box 23)))))
