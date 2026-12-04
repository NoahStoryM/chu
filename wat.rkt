#lang racket/base

(require racket/format
         racket/list
         racket/match
         racket/pretty
         "ast.rkt"
         "check.rkt"
         "types.rkt")

(provide emit-wat)

;; Memory index 0 has one fixed 64 KiB page. Offset 0 is the free-list sentinel.
;; A recycled slot stores the next offset in the same word used for its payload.
(define allocator
  '((memory 1 1)
    (global $bump (mut i32) (i32.const 4))
    (global $free-head (mut i32) (i32.const 0))
    (func $alloc (result i32)
      (local $ptr i32)
      (global.get $free-head)
      (local.tee $ptr)
      (if (result i32)
          (then
           (local.get $ptr)
           (i32.load)
           (global.set $free-head)
           (local.get $ptr))
          (else
           (global.get $bump)
           (local.tee $ptr)
           (i32.const 65536)
           (i32.ge_u)
           (if (then (unreachable)))
           (local.get $ptr)
           (i32.const 4)
           (i32.add)
           (global.set $bump)
           (local.get $ptr))))
    (func $free (param $ptr i32)
      (local.get $ptr)
      (global.get $free-head)
      (i32.store)
      (local.get $ptr)
      (global.set $free-head))))

(define scalar-ops '((+ . i32.add) (- . i32.sub) (< . i32.lt_s)))

(define (wasm-value-type type names)
  (unless (word-type? type names)
    (raise-argument-error 'wasm-value-type "Word type" type))
  'i32)

(define (result-clause types [names '()])
  (if (null? types) '() `((result ,@(map (λ (type) (wasm-value-type type names)) types)))))

;; Wasm string escapes are byte-based, including for Unicode export names.
(struct wat-name (symbol)
  #:property prop:custom-write
  (λ (name out mode)
    (write-char #\" out)
    (for ([byte (in-bytes (string->bytes/utf-8 (symbol->string (wat-name-symbol name))))])
      (cond
        [(and (<= 32 byte 126) (not (memv byte '(34 92))))
         (write-char (integer->char byte) out)]
        [else
         (write-char #\\ out)
         (display (~r byte #:base 16 #:min-width 2 #:pad-string "0") out)]))
    (write-char #\" out)))

(define (emit-wat checked)
  (match-define (checked-module definitions results) checked)
  (define names
    (for/hasheq ([def (in-list definitions)] [index (in-naturals)])
      (values (definition-name def) (string->symbol (format "$f~a" index)))))
  (define functions
    (for/list ([def (in-list definitions)])
      (lower-function def names results)))
  (define exports
    (for/list ([def (in-list definitions)]
               #:do [(define-values (type-bindings arrow) (scheme-parts (definition-scheme def)))
                     (define-values (inputs outputs) (signature-parts arrow))]
               #:when (and (null? type-bindings)
                           (andmap copyable-type? (append inputs outputs))))
      (define name (definition-name def))
      `(export ,(wat-name name) (func ,(hash-ref names name)))))
  (define out (open-output-string))
  (pretty-write `(module ,@allocator ,@functions ,@exports) out)
  (get-output-string out))

(define (lower-function def names results)
  (match-define (definition name params scheme body _) def)
  (define-values (type-bindings arrow) (scheme-parts scheme))
  (define type-names (map car type-bindings))
  (define-values (inputs outputs) (signature-parts arrow))
  (define next-local 0)
  (define (fresh-local!)
    (begin0 (string->symbol (format "$v~a" next-local))
      (set! next-local (add1 next-local))))

  (define param-names (map (λ (_) (fresh-local!)) params))
  (define locals '())
  (define (new-local!)
    (define local (fresh-local!))
    (set! locals (cons local locals))
    local)

  ;; A result sequence is pushed in source order, so its last value is popped first.
  (define (local-sets names)
    (for/list ([name (in-list (reverse names))]) `(local.set ,name)))

  (define (lower expr env)
    (match (expression-form expr)
      [`(const ,n) `((i32.const ,n))]
      [`(var ,binder) `((local.get ,(hash-ref env binder)))]
      [`(ann ,value ,_) (lower value env)]
      [`(tensor ,args) (append-map (λ (arg) (lower arg env)) args)]
      [`(let ,bindings ,rhs ,body)
       (define rhs-code (lower rhs env))
       (define names (map (λ (_) (new-local!)) bindings))
       (define body-env
         (for/fold ([env env]) ([binder (in-list bindings)] [local (in-list names)])
           (hash-set env binder local)))
       (append rhs-code (local-sets names) (lower body body-env))]
      [`(if ,test ,yes ,no)
       (define test-code (lower test env))
       (define yes-code (lower yes env))
       (define no-code (lower no env))
       `(,@test-code
         (if ,@(result-clause (hash-ref results expr))
             (then ,@yes-code)
             (else ,@no-code)))]
      [`(call ,callee ,args)
       (define operands (append-map (λ (arg) (lower arg env)) args))
       (append operands (lower-call callee))]))

  (define (lower-call callee)
    (case callee
      [(alloc) '((call $alloc))]
      [(free) '((call $free))]
      [(take peek)
       (define ptr (new-local!))
       `((local.tee ,ptr)
         (local.get ,ptr)
         (i32.load))]
      [(put swap)
       ;; Both operands already ran, in order. In particular, swap loads the old
       ;; payload only after its second operand has finished evaluating.
       (define value (new-local!))
       (define ptr (new-local!))
       (define move-operands `((local.set ,value) (local.set ,ptr)))
       (define store `((local.get ,ptr) (local.get ,value) (i32.store)))
       (case callee
         [(put) `(,@move-operands ,@store (local.get ,ptr))]
         [(swap)
          (define old (new-local!))
          `(,@move-operands
            (local.get ,ptr)
            (i32.load)
            (local.set ,old)
            ,@store
            (local.get ,ptr)
            (local.get ,old))])]
      [(+ - <) `((,(cdr (assq callee scalar-ops))))]
      [else `((call ,(hash-ref names callee)))]))

  (define env (for/hasheq ([param (in-list params)] [local (in-list param-names)])
                (values param local)))
  (define code (lower body env))
  `(func ,(hash-ref names name)
     ,@(for/list ([local (in-list param-names)] [type (in-list inputs)])
         `(param ,local ,(wasm-value-type type type-names)))
     ,@(result-clause outputs type-names)
     ,@(for/list ([local (in-list (reverse locals))]) `(local ,local i32))
     ,@code))
