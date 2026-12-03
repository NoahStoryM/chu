#lang racket/base

(require racket/port
         racket/runtime-path
         "../main.rkt")

(provide compile-datums demo-wat)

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
