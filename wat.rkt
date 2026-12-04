#lang racket/base

(require racket/format
         racket/list
         racket/match
         racket/pretty
         "ast.rkt"
         "check.rkt"
         "structs.rkt"
         "types.rkt")

(provide emit-wat)

(define memory-size 65536)

(define (sized-name name size)
  (string->symbol (format "$~a-~a" name size)))

;; Memory index 0 has one fixed page. Offset 0 is an end-of-list sentinel.
;; Only free blocks use their first word as metadata.
(define (allocator-bucket size)
  (define head (sized-name 'free-head size))
  (define bump-code
    (if (> size (- memory-size 4))
        '((unreachable))
        `((global.get $bump)
          (local.tee $ptr)
          (i32.const ,(- memory-size size))
          (i32.gt_u)
          (if (then (unreachable)))
          (local.get $ptr)
          (i32.const ,size)
          (i32.add)
          (global.set $bump)
          (local.get $ptr))))
  `((global ,head (mut i32) (i32.const 0))
    (func ,(sized-name 'alloc size) (result i32)
      (local $ptr i32)
      (global.get ,head)
      (local.tee $ptr)
      (if (result i32)
          (then
           (local.get $ptr)
           (i32.load)
           (global.set ,head)
           (local.get $ptr))
          (else ,@bump-code)))
    (func ,(sized-name 'free size) (param $ptr i32)
      (local.get $ptr)
      (global.get ,head)
      (i32.store)
      (local.get $ptr)
      (global.set ,head))))

(define (memory-instruction opcode offset)
  (if offset (list opcode (string->symbol (format "offset=~a" offset))) (list opcode)))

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
  (match-define (checked-module definitions operations match-variants results) checked)
  (define names
    (for/hasheq ([def (in-list definitions)] [index (in-naturals)])
      (values (definition-name def) (string->symbol (format "$f~a" index)))))
  (define sizes (make-hasheqv))
  (define (allocator-call name size)
    (hash-set! sizes size #t)
    `(call ,(sized-name name size)))
  (define functions
    (for/list ([def (in-list definitions)])
      (lower-function def names operations match-variants results allocator-call)))
  (define exports
    (for/list ([def (in-list definitions)]
               #:do [(define-values (type-bindings arrow) (scheme-parts (definition-scheme def)))
                     (define-values (inputs outputs) (signature-parts arrow))]
               #:when (and (null? type-bindings)
                           (andmap copyable-type? (append inputs outputs))))
      (define name (definition-name def))
      `(export ,(wat-name name) (func ,(hash-ref names name)))))
  (define out (open-output-string))
  (define buckets (append-map allocator-bucket (sort (hash-keys sizes) <)))
  (pretty-write `(module (memory 1 1) (global $bump (mut i32) (i32.const 4))
                   ,@buckets ,@functions ,@exports) out)
  (get-output-string out))

(define (lower-function def names operations match-variants results allocator-call)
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
      [`(values ,args) (append-map (λ (arg) (lower arg env)) args)]
      [`(let-values ,bindings ,rhs ,body)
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
      [`(match ,ebox-binder ,scrutinee ,arms) (lower-match expr ebox-binder scrutinee arms env)]
      [`(call ,callee ,args)
       (define operands (append-map (λ (arg) (lower arg env)) args))
       (append operands (lower-call callee expr args))]))

  (define (load-fields offsets)
    (define ptr (new-local!))
    `((local.tee ,ptr)
      ,@(append-map (λ (offset) `((local.get ,ptr) ,(memory-instruction 'i32.load offset)))
                    offsets)))

  (define (lower-match expr ebox-binder scrutinee arms env)
    (define ptr (new-local!))
    (match-define `((Box (,head ,_ ...))) (hash-ref results scrutinee))
    (define alternatives (hash-ref match-variants head))
    (define first-alternative (car alternatives))
    (define tag (and (variant-tag first-alternative) (new-local!)))
    (define scrutinee-code (lower scrutinee env))
    (define match-env (hash-set env ebox-binder ptr))
    (define (lower-arm arm alternative)
      (match-define (match-arm _ fields body _) arm)
      (define offsets
        (if tag
            (variant-field-offsets (length (variant-fields alternative)))
            (layout-offsets (nominal-layout head))))
      (define field-locals (map (λ (_) (new-local!)) offsets))
      (define branch-env
        (for/fold ([env match-env]) ([field (in-list fields)]
                                     [local (in-list field-locals)])
          (hash-set env field local)))
      ;; Snapshot active fields before the branch can recycle the empty box.
      (define loads
        (append* (for/list ([offset (in-list offsets)] [local (in-list field-locals)])
                   `((local.get ,ptr) ,(memory-instruction 'i32.load offset) (local.set ,local)))))
      (append loads (lower body branch-env)))
    (cond
      [tag
       (define result (result-clause (hash-ref results expr)))
       (define dispatch
         (for/fold ([otherwise '((unreachable))]) ([arm (in-list (reverse arms))])
           (define alternative (variant-ref alternatives (match-arm-name arm)))
           `((local.get ,tag) (i32.const ,(variant-tag alternative)) (i32.eq)
             (if ,@result (then ,@(lower-arm arm alternative)) (else ,@otherwise)))))
       `(,@scrutinee-code (local.tee ,ptr) (i32.load offset=0) (local.set ,tag) ,@dispatch)]
      [else
       `(,@scrutinee-code (local.set ,ptr) ,@(lower-arm (car arms) first-alternative))]))

  (define (store-fields offsets allocation [tag #f])
    (define values (map (λ (_) (new-local!)) offsets))
    (define ptr (new-local!))
    `(,@(local-sets values)
      ,@allocation
      (local.set ,ptr)
      ,@(if tag `((local.get ,ptr) (i32.const ,tag) (i32.store offset=0)) '())
      ,@(append*
         (for/list ([offset (in-list offsets)] [value (in-list values)])
           `((local.get ,ptr) (local.get ,value) ,(memory-instruction 'i32.store offset))))
      (local.get ,ptr)))

  (define (update-field offset swap?)
    ;; Evaluate both operands before reading the old field or overwriting it.
    (define value (new-local!))
    (define ptr (new-local!))
    (define old (and swap? (new-local!)))
    `((local.set ,value) (local.set ,ptr)
      ,@(if old `((local.get ,ptr) ,(memory-instruction 'i32.load offset) (local.set ,old)) '())
      (local.get ,ptr)
      (local.get ,value)
      ,(memory-instruction 'i32.store offset)
      (local.get ,ptr)
      ,@(if old `((local.get ,old)) '())))

  (define (ebox-size expr)
    (match-define `((EBox ,payload)) (hash-ref results expr))
    (layout-size (type-layout payload)))

  (define (lower-call callee expr args)
    (match (hash-ref operations callee #f)
      [(nominal-operation _ action storage offset tag)
       (define offsets
         (if tag
             (variant-field-offsets (- (length args) (if (eq? action 'put) 1 0)))
             (layout-offsets storage)))
       (case action
         [(construct) (store-fields offsets (list (allocator-call 'alloc (layout-size storage))) tag)]
         [(put) (store-fields offsets '() tag)]
         [(take) (load-fields offsets)]
         [(read) (load-fields (list offset))]
         [(swap) (update-field offset #t)]
         [(set) (update-field offset #f)])]
      [#f
       (case callee
         [(ebox) (list (allocator-call 'alloc (ebox-size expr)))]
         [(debox) (list (allocator-call 'free (ebox-size (car args))))]
         [(take peek) (load-fields '(#f))]
         [(put) (update-field #f #f)]
         [(swap) (update-field #f #t)]
         [(+ - <) `((,(cdr (assq callee scalar-ops))))]
         [else `((call ,(hash-ref names callee)))])]))

  (define env (for/hasheq ([param (in-list params)] [local (in-list param-names)])
                (values param local)))
  (define code (lower body env))
  `(func ,(hash-ref names name)
     ,@(for/list ([local (in-list param-names)] [type (in-list inputs)])
         `(param ,local ,(wasm-value-type type type-names)))
     ,@(result-clause outputs type-names)
     ,@(for/list ([local (in-list (reverse locals))]) `(local ,local i32))
     ,@code))
