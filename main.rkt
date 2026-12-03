#lang racket/base

(require "ast.rkt" "check.rkt" "wat.rkt")

(provide compile-chu)

;; Compile a list of Chu source forms represented by syntax objects.
(define (compile-chu forms)
  (emit-wat (check-module (parse-module forms))))
