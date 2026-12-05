#lang racket/base

(require "private/language.rkt")

(provide (rename-out [base-module-begin #%module-begin])
         begin let let* let*-values absurd
         (for-syntax ... _))
