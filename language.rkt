#lang racket/base

(require (for-syntax racket/base "main.rkt"))

(provide (rename-out [chu-module-begin #%module-begin]))

(define-syntax (chu-module-begin stx)
  (syntax-case stx ()
    [(_ form ...)
     (with-syntax ([compiled (datum->syntax stx (compile-chu (syntax->list #'(form ...))))])
       #'(#%module-begin
          (define wat (quote compiled))
          (provide wat)
          (module+ main (display wat))))]))
