#lang racket/base

(require racket/list
         racket/match
         "ast.rkt"
         "check.rkt"
         "structs.rkt"
         "types.rkt"
         "wasm-ir.rkt")

(provide lower-to-wasm)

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
  (values
   (wasm-global head #t 'i32 '(i32.const 0))
   (list
    (wasm-func (sized-name 'alloc size)
               '()
               '(i32)
               '([$ptr i32])
               `((global.get ,head)
                 (local.tee $ptr)
                 (if (result i32)
                     (then
                      (local.get $ptr)
                      (i32.load)
                      (global.set ,head)
                      (local.get $ptr))
                     (else ,@bump-code))))
    (wasm-func (sized-name 'free size)
               '([$ptr i32])
               '()
               '()
               `((local.get $ptr)
                 (global.get ,head)
                 (i32.store)
                 (local.get $ptr)
                 (global.set ,head))))))

(define (memory-instruction opcode offset)
  (if offset (list opcode (string->symbol (format "offset=~a" offset))) (list opcode)))

(define scalar-ops
  '((not    . i32.eqz)
    (i32+   . i32.add)
    (i32-   . i32.sub)
    (i32*   . i32.mul)
    (i32and . i32.and)
    (i32or  . i32.or)
    (i32xor . i32.xor)
    (i32shl . i32.shl)
    (i32=   . i32.eq)
    (i32!=  . i32.ne)
    (s32shr . i32.shr_s)
    (s32<   . i32.lt_s)
    (s32<=  . i32.le_s)
    (s32>   . i32.gt_s)
    (s32>=  . i32.ge_s)
    (u32shr . i32.shr_u)
    (u32<   . i32.lt_u)
    (u32<=  . i32.le_u)
    (u32>   . i32.gt_u)
    (u32>=  . i32.ge_u)))

(define (result-clause types [names '()])
  (if (or (eq? types 'dead) (null? types))
      '()
      (let ([slots (for/sum ([type (in-list types)]) (type-slots type names))])
        (if (zero? slots) '() `((result ,@(make-list slots 'i32)))))))

(define (field-slot-offsets base-offset count)
  (for/list ([k (in-range count)]) (+ base-offset (* 4 k))))

(define (lower-to-wasm checked)
  (unless (checked-module? checked)
    (raise-argument-error 'lower-to-wasm "checked-module?" checked))
  (match-define (checked-module definitions operations match-variants results dead resolved-matches) checked)
  (define names
    (for/hasheq ([def (in-list definitions)] [index (in-naturals)])
      (values (definition-name def) (string->symbol (format "$f~a" index)))))
  (define sizes (make-hasheqv))
  (define (allocator-call name size)
    (hash-set! sizes size #t)
    `(call ,(sized-name name size)))
  (define functions
    (for/list ([def (in-list definitions)])
      (lower-function def names operations match-variants results dead resolved-matches allocator-call)))
  ;; Automatic Wasm host exports are restricted to monomorphic scalar (i32) signatures.
  ;; Export names are stored as raw Racket strings; WAT serialization handles escaping.
  (define exports
    (for/list ([def (in-list definitions)]
               #:do [(define-values (type-bindings arrow) (scheme-parts (definition-scheme def)))
                     (define-values (inputs outputs) (signature-parts arrow))]
               #:when (and (null? type-bindings)
                           (andmap scalar-type? (append inputs outputs))))
      (define name (definition-name def))
      (wasm-export (symbol->string name) 'func (hash-ref names name))))
  (define-values (bucket-globals bucket-funcs)
    (for/fold ([globs '()] [funcs '()]) ([size (in-list (sort (hash-keys sizes) <))])
      (define-values (glob fns) (allocator-bucket size))
      (values (cons glob globs) (append funcs fns))))
  (define all-globals
    (cons (wasm-global '$bump #t 'i32 '(i32.const 4)) (reverse bucket-globals)))
  (define all-functions (append bucket-funcs functions))
  (wasm-module (wasm-memory 1 1) all-globals all-functions exports))

(define (lower-function def names operations match-variants results dead resolved-matches allocator-call)
  (match-define (definition name params scheme body _) def)
  (define-values (type-bindings arrow) (scheme-parts scheme))
  (define type-names (map car type-bindings))
  (define-values (inputs outputs) (signature-parts arrow))
  (define next-local 0)
  (define (fresh-local!)
    (begin0 (string->symbol (format "$v~a" next-local))
      (set! next-local (add1 next-local))))
  (define next-label 0)
  (define (fresh-label! prefix)
    (begin0 (string->symbol (format "$~a~a" prefix next-label))
      (set! next-label (add1 next-label))))

  (define param-local-groups
    (for/list ([type (in-list inputs)])
      (for/list ([_ (in-range (type-slots type type-names))])
        (fresh-local!))))
  (define param-locals (append* param-local-groups))

  (define locals '())
  (define (new-local!)
    (define local (fresh-local!))
    (set! locals (cons local locals))
    local)
  (define (new-locals! count)
    (for/list ([_ (in-range count)]) (new-local!)))

  ;; A result sequence is pushed in source order, so its last value is popped first.
  (define (local-sets names)
    (for/list ([name (in-list (reverse names))]) `(local.set ,name)))

  (define (slice-locals available types)
    (let loop ([remaining available] [types types] [acc '()])
      (match types
        ['() (reverse acc)]
        [(cons type rest)
         (define count (type-slots type type-names))
         (define-values (taken tail) (split-at remaining count))
         (loop tail rest (cons taken acc))])))

  (define (dead-expr? expr)
    (hash-has-key? dead expr))

  (define (lower-operands args env)
    (let loop ([remaining args] [acc '()])
      (match remaining
        ['() (values (append* (reverse acc)) #f)]
        [(cons arg rest)
         (define code (lower arg env))
         (if (dead-expr? arg)
             (values (append* (reverse (cons code acc))) #t)
             (loop rest (cons code acc)))])))

  (define (lower expr env)
    (match (expression-form expr)
      [`(const ,n) `((i32.const ,n))]
      [`(bool ,b) `((i32.const ,(if b 1 0)))]
      [`(var ,binder) (map (λ (local) `(local.get ,local)) (hash-ref env binder))]
      [`(ann ,value ,_) (lower value env)]
      [`(values ,args)
       (define-values (code _) (lower-operands args env))
       code]
      [`(values-at ,tag ,args)
       (define-values (arg-code dead?) (lower-operands args env))
       (cond
         [dead? arg-code]
         [else
          (match (hash-ref results expr)
            [`(,(and target `(⊕ ,arms ...)))
             (define total-payload (sub1 (type-slots target type-names)))
             (define arm-slots (type-slots (list-ref arms tag) type-names))
             (define pad (- total-payload arm-slots))
             `((i32.const ,tag) ,@arg-code ,@(make-list pad '(i32.const 0)))]
            [`(,(? exact-nonnegative-integer?))
             `((i32.const ,tag))]
            [_ arg-code])])]
      [`(let-values ,bindings ,rhs ,body)
       (define rhs-types (hash-ref results rhs))
       (define rhs-code (lower rhs env))
       (cond
         [(or (dead-expr? rhs) (eq? rhs-types 'dead)) rhs-code]
         [else
          (define groups
            (for/list ([type (in-list rhs-types)])
              (new-locals! (type-slots type type-names))))
          (define body-env
            (for/fold ([env env]) ([binder (in-list bindings)] [group (in-list groups)])
              (hash-set env binder group)))
          (append rhs-code (local-sets (append* groups)) (lower body body-env))])]
      [`(if ,test ,yes ,no)
       (define test-code (lower test env))
       (cond
         [(dead-expr? test) test-code]
         [else
          (define yes-code (lower yes env))
          (define no-code (lower no env))
          (define expr-types (hash-ref results expr))
          (if (or (dead-expr? expr) (eq? expr-types 'dead))
              `(,@test-code
                (if (then ,@yes-code) (else ,@no-code))
                (unreachable))
              `(,@test-code
                (if ,@(result-clause expr-types type-names)
                    (then ,@yes-code)
                    (else ,@no-code))))])]
      [`(match/enum ,ebox-binder ,scrutinee ,arms) (lower-match expr ebox-binder scrutinee arms env)]
      [(or `(match/values-at ,scrutinee ,arms) `(match/values ,scrutinee ,arms)) (lower-match-variant expr scrutinee (hash-ref resolved-matches expr arms) env)]
      [(or `(call ,callee ,args) `(inst-call ,callee ,_ ,args))
       (define-values (operands dead?) (lower-operands args env))
       (if dead? operands (append operands (lower-call callee expr args)))]))

  (define (load-fields offsets)
    (if (null? offsets)
        '()
        (let ([ptr (new-local!)])
          `((local.tee ,ptr)
            ,@(append-map (λ (offset) `((local.get ,ptr) ,(memory-instruction 'i32.load offset)))
                          offsets)))))

  (define (lower-match expr ebox-binder scrutinee arms env)
    (define scrutinee-code (lower scrutinee env))
    (if (dead-expr? scrutinee)
        scrutinee-code
        (let ()
          (define ptr (new-local!))
          (match-define `((Box ,nominal-type)) (hash-ref results scrutinee))
          (define head (car nominal-type))
          (define alternatives (hash-ref match-variants head))
          (define first-alternative (car alternatives))
          (define tag (and (variant-tag first-alternative) (new-local!)))
          (define match-env (hash-set env ebox-binder (list ptr)))
          (define (lower-arm arm alternative)
            (match-define (match-arm _ fields body _) arm)
            (define-values (offsets field-groups)
              (cond
                [tag
                 (define offs (variant-field-offsets (length (variant-fields alternative))))
                 (values offs (map (λ (_) (list (new-local!))) offs))]
                [(nominal-struct-head? head)
                 (define field-types (nominal-instantiated-fields head (cdr nominal-type)))
                 (define groups
                   (for/list ([ftype (in-list field-types)])
                     (new-locals! (type-slots ftype type-names))))
                 (values (layout-offsets (nominal-layout head)) groups)]
                [else
                 (define offs (layout-offsets (nominal-layout head)))
                 (values offs (map (λ (_) (list (new-local!))) offs))]))
            (define branch-env
              (for/fold ([env match-env]) ([field (in-list fields)]
                                           [group (in-list field-groups)])
                (hash-set env field group)))
            ;; Snapshot active fields before the branch can recycle the empty box.
            (define loads
              (append* (for/list ([offset (in-list offsets)]
                                  [local (in-list (append* field-groups))])
                         `((local.get ,ptr) ,(memory-instruction 'i32.load offset) (local.set ,local)))))
            (append loads (lower body branch-env)))
          (define expr-types (hash-ref results expr))
          (define dead-result? (or (dead-expr? expr) (eq? expr-types 'dead)))
          (cond
            [tag
             (define result (if dead-result? '() (result-clause expr-types type-names)))
             (define dispatch
               (for/fold ([otherwise '((unreachable))]) ([arm (in-list (reverse arms))])
                 (define alternative (variant-ref alternatives (match-arm-name arm)))
                 `((local.get ,tag) (i32.const ,(variant-tag alternative)) (i32.eq)
                   (if ,@result (then ,@(lower-arm arm alternative)) (else ,@otherwise)))))
             `(,@scrutinee-code (local.tee ,ptr) (i32.load offset=0) (local.set ,tag) ,@dispatch
               ,@(if dead-result? '((unreachable)) '()))]
            [else
             `(,@scrutinee-code (local.set ,ptr) ,@(lower-arm (car arms) first-alternative))]))))

  (define (lower-match-variant expr scrutinee arms env)
    (define scrutinee-types (hash-ref results scrutinee))
    (define scrutinee-code (lower scrutinee env))
    (cond
      [(or (dead-expr? scrutinee) (eq? scrutinee-types 'dead)) scrutinee-code]
      [(or (equal? scrutinee-types '(0)) (null? arms))
       `(,@scrutinee-code (unreachable))]
      [(and (= (length scrutinee-types) 1)
            (let ([t (car scrutinee-types)])
              (or (match t [`(⊕ ,sum-arms ...) sum-arms] [_ #f])
                  (and (exact-nonnegative-integer? t) (>= t 2) t))))
       => (λ (sum-info)
            (define sum-type (car scrutinee-types))
            (define count (if (list? sum-info) (length sum-info) sum-info))
            (define max-payload (sub1 (type-slots sum-type type-names)))
            (define tag-local (new-local!))
            (define payload-locals (new-locals! max-payload))
            (define arm-by-tag
              (for/hasheqv ([arm (in-list arms)])
                (values (variant-arm-tag arm) arm)))
            (define done-label (fresh-label! 'done))
            (define trap-label (fresh-label! 'trap))
            (define present-tags
              (for/list ([tag (in-range count)] #:when (hash-has-key? arm-by-tag tag))
                tag))
            (define label-by-tag
              (for/hasheqv ([tag (in-list present-tags)])
                (values tag (fresh-label! 'arm))))
            (define table-targets
              (for/list ([tag (in-range count)])
                (hash-ref label-by-tag tag trap-label)))
            (define expr-types (hash-ref results expr))
            (define dead-result? (or (dead-expr? expr) (eq? expr-types 'dead)))
            (define result (if dead-result? '() (result-clause expr-types type-names)))
            (define (bind-pattern-locals pat group type env)
              (match pat
                [(? binding?) (hash-set env pat group)]
                [(struct-pattern _ sub-pats _)
                 (define sub-types (nominal-instantiated-fields (car type) (cdr type)))
                 (define sub-groups (slice-locals group sub-types))
                 (for/fold ([env env]) ([sp (in-list sub-pats)] [sg (in-list sub-groups)] [st (in-list sub-types)])
                   (bind-pattern-locals sp sg st env))]))
            (define (lower-arm arm arm-type)
              (match-define (variant-arm _ binders body _) arm)
              (define field-types (unpack-channel-type arm-type))
              (define groups (slice-locals payload-locals field-types))
              (define arm-env
                (for/fold ([env env]) ([pat (in-list binders)] [group (in-list groups)] [ft (in-list field-types)])
                  (bind-pattern-locals pat group ft env)))
              (lower body arm-env))
            (define inner `((local.get ,tag-local) (br_table ,@table-targets ,trap-label)))
            (define dispatched
              (for/fold ([body inner])
                        ([tag (in-list present-tags)])
                (define label (hash-ref label-by-tag tag))
                (define arm (hash-ref arm-by-tag tag))
                `((block ,label ,@body)
                  ,@(lower-arm arm (if (list? sum-info) (list-ref sum-info tag) '1))
                  (br ,done-label))))
            `(,@scrutinee-code
              ,@(local-sets (cons tag-local payload-locals))
              (block ,done-label ,@result
                (block ,trap-label ,@dispatched)
                (unreachable))
              ,@(if dead-result? '((unreachable)) '())))]
      [else
       (match-define (variant-arm _ binders body _) (car arms))
       (define groups
         (for/list ([type (in-list scrutinee-types)])
           (new-locals! (type-slots type type-names))))
       (define (bind-pattern-locals pat group type env)
         (match pat
           [(? binding?) (hash-set env pat group)]
           [(struct-pattern _ sub-pats _)
            (define sub-types (nominal-instantiated-fields (car type) (cdr type)))
            (define sub-groups (slice-locals group sub-types))
            (for/fold ([env env]) ([sp (in-list sub-pats)] [sg (in-list sub-groups)] [st (in-list sub-types)])
              (bind-pattern-locals sp sg st env))]))
       (define arm-env
         (for/fold ([env env]) ([pat (in-list binders)] [group (in-list groups)] [ft (in-list scrutinee-types)])
           (bind-pattern-locals pat group ft env)))
       (append scrutinee-code (local-sets (append* groups)) (lower body arm-env))]))

  (define (store-fields offsets allocation [tag #f])
    (cond
      [(and (null? offsets) (not tag) (null? allocation)) '()]
      [else
       (define values (map (λ (_) (new-local!)) offsets))
       (define ptr (new-local!))
       `(,@(local-sets values)
         ,@allocation
         (local.set ,ptr)
         ,@(if tag `((local.get ,ptr) (i32.const ,tag) (i32.store offset=0)) '())
         ,@(append*
            (for/list ([offset (in-list offsets)] [value (in-list values)])
              `((local.get ,ptr) (local.get ,value) ,(memory-instruction 'i32.store offset))))
         (local.get ,ptr))]))

  (define (update-field-slots offsets swap?)
    ;; Evaluate both operands before reading the old field or overwriting it.
    (cond
      [(null? offsets) '()]
      [else
       (define values (map (λ (_) (new-local!)) offsets))
       (define ptr (new-local!))
       (define olds (if swap? (map (λ (_) (new-local!)) offsets) '()))
       `(,@(local-sets values)
         (local.set ,ptr)
         ,@(append*
            (for/list ([offset (in-list offsets)] [old (in-list olds)])
              `((local.get ,ptr) ,(memory-instruction 'i32.load offset) (local.set ,old))))
         ,@(append*
            (for/list ([offset (in-list offsets)] [value (in-list values)])
              `((local.get ,ptr) (local.get ,value) ,(memory-instruction 'i32.store offset))))
         (local.get ,ptr)
         ,@(map (λ (old) `(local.get ,old)) olds))]))

  (define (ebox-size expr)
    (match-define `((EBox ,payload)) (hash-ref results expr))
    (layout-size (type-layout payload type-names)))

  (define (slot-offsets payload)
    (define count (type-slots payload type-names))
    (cond
      [(zero? count) '()]
      [(= count 1) '(#f)]
      [else (for/list ([i (in-range count)]) (* 4 i))]))

  (define (put-slots offsets)
    (cond
      [(null? offsets) '()]
      [else
       (define vals (map (λ (_) (new-local!)) offsets))
       (define ptr (new-local!))
       `(,@(local-sets vals)
         (local.set ,ptr)
         ,@(append*
            (for/list ([offset (in-list offsets)] [val (in-list vals)])
              `((local.get ,ptr) (local.get ,val) ,(memory-instruction 'i32.store offset))))
         (local.get ,ptr))]))

  (define (take-slots offsets)
    (if (null? offsets) '() (load-fields offsets)))

  (define (swap-slots offsets)
    (cond
      [(null? offsets) '()]
      [else
       (define new-vals (map (λ (_) (new-local!)) offsets))
       (define ptr (new-local!))
       (define old-vals (map (λ (_) (new-local!)) offsets))
       `(,@(local-sets new-vals)
         (local.set ,ptr)
         ,@(append*
            (for/list ([offset (in-list offsets)] [old (in-list old-vals)])
              `((local.get ,ptr) ,(memory-instruction 'i32.load offset) (local.set ,old))))
         ,@(append*
            (for/list ([offset (in-list offsets)] [val (in-list new-vals)])
              `((local.get ,ptr) (local.get ,val) ,(memory-instruction 'i32.store offset))))
         (local.get ,ptr)
         ,@(map (λ (old) `(local.get ,old)) old-vals))]))

  (define (box-payload expr)
    (match-define `((Box ,payload) ,_ ...) (hash-ref results expr))
    payload)

  (define (lower-call callee expr args)
    (match (hash-ref operations callee #f)
      [(nominal-operation _ action storage offset tag _field-index _variant-name field-slots)
       (define offsets
         (if tag
             (variant-field-offsets (- (length args) (if (eq? action 'put) 1 0)))
             (layout-offsets storage)))
       (case action
         [(pack unpack) '()]
         [(construct)
          (define size (layout-size storage))
          (if (zero? size)
              '((i32.const 1))
              (store-fields offsets (list (allocator-call 'alloc size)) tag))]
         [(put) (store-fields offsets '() tag)]
         [(take) (load-fields offsets)]
         [(read) (load-fields (field-slot-offsets offset field-slots))]
         [(swap) (update-field-slots (field-slot-offsets offset field-slots) #t)]
         [(set) (update-field-slots (field-slot-offsets offset field-slots) #f)])]
      [#f
       (case callee
         [(ebox)
          (define size (ebox-size expr))
          (if (zero? size) '((i32.const 1)) (list (allocator-call 'alloc size)))]
         [(debox)
          (define size (ebox-size (car args)))
          (if (zero? size) '((drop)) (list (allocator-call 'free size)))]
         [(take peek) (take-slots (slot-offsets (box-payload (car args))))]
         [(put) (put-slots (slot-offsets (box-payload expr)))]
         [(swap) (swap-slots (slot-offsets (box-payload (car args))))]
         [else
          (cond
            [(assq callee scalar-ops) => (λ (pair) `((,(cdr pair))))]
            [else `((call ,(hash-ref names callee)))])])]))

  (define env (for/hasheq ([param (in-list params)] [group (in-list param-local-groups)])
                (values param group)))
  (define code (lower body env))
  (define output-slots
    (for/sum ([type (in-list outputs)]) (type-slots type type-names)))
  (wasm-func (hash-ref names name)
             (for/list ([local (in-list param-locals)]) (list local 'i32))
             (make-list output-slots 'i32)
             (for/list ([local (in-list (reverse locals))]) (list local 'i32))
             code))
