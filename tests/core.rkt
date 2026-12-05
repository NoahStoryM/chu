#lang racket/base

(require racket/match
         rackunit
         "../private/ast.rkt"
         "../private/types.rkt"
         "../private/structs.rkt"
         "../private/wasm-ir.rkt"
         "support.rkt"
         "enum-programs.rkt")

(module+ test
  (define aggregate 'Aggregate)
  (define aggregate-declaration
    '(struct aggregate ([value : i32] [handle : (Box i32)]) #:type-name Aggregate))

  (test-case "Let, let*, let*-values, and begin lower to the same WAT as explicit let-values"
    (define (compile-body body)
      (compile-datums `((: example (→ i32)) (define (example) ,body))))
    (define examples
      '(((begin 1) 1)
        ((let* () 1) 1)
        ((let*-values () 1) 1)
        ((begin (values) (values) 1)
         (let-values ([() (values)]) (let-values ([() (values)]) 1)))
        ((let* () (values) 1) (let-values ([() (values)]) 1))
        ((let ([x 1]) x) (let-values ([(x) 1]) x))
        ((let* ([x 1]) x) (let-values ([(x) 1]) x))
        ((let* ([x 1]) (values) x) (let-values ([(x) 1]) (let-values ([() (values)]) x)))
        ((let* ([x 1] [y (i32+ x 2)] [x (i32+ x y)]) (values) (i32+ x y))
         (let-values ([(x) 1])
           (let-values ([(y) (i32+ x 2)])
             (let-values ([(x) (i32+ x y)])
               (let-values ([() (values)]) (i32+ x y))))))
        ((let*-values ([(x y) (values 1 2)] [() (values)] [(z) (i32+ x y)]) (values) z)
         (let-values ([(x y) (values 1 2)])
           (let-values ([() (values)])
             (let-values ([(z) (i32+ x y)])
               (let-values ([() (values)]) z)))))))
    (for ([example (in-list examples)])
      (match-define (list surface core) example)
      (check-equal? (compile-body surface) (compile-body core))))

  (test-case "Invalid binding, sequencing, and value forms are rejected"
    (for ([example (in-list
                    (list (list '(let ([x 1] [y 2]) (i32+ x y)) #rx"bad syntax")
                          (list '(let () 1) #rx"bad syntax")
                          (list '(let ([x 1]) (values) x) #rx"bad syntax")
                          (list '(let ([x 1])) #rx"bad syntax")
                          (list '(let ([(⊗ a b) (values 1 2)]) a) #rx"expected binding identifiers")
                          (list '(let* ([(⊗ a b) (values 1 2)]) a) #rx"expected binding identifiers")
                          (list '(let-values ([(x) 1] [(y) 2]) (i32+ x y)) #rx"let-values requires exactly one")
                          (list '(let-values () 1) #rx"let-values requires exactly one")
                          (list '(let-values ([(x) 1]) (values) x) #rx"let-values requires exactly one")
                          (list '(let-values ([(x) 1])) #rx"let-values requires exactly one")
                          (list '(let-values ([x 1]) x) #rx"expected [(]id ...[)]")
                          (list '(let*-values ([(x) 1])) #rx"bad syntax")
                          (list '(begin) #rx"bad syntax")
                          (list '(let* ([x 1])) #rx"bad syntax")
                          (list '(⊗) #rx"invalid expression")
                          (list '(⊗ 1 2) #rx"invalid expression")))])
      (match-define (list body message) example)
      (check-exn (λ (exn) (and (exn:fail:syntax? exn) (regexp-match? message (exn-message exn))))
                 (λ () (compile-datums `((: bad (→ i32)) (define (bad) ,body)))))))

  (test-case "Binding, sequencing, and value keywords are reserved function names"
    (for ([name (in-list '(let* let-values let*-values values begin))])
      (check-exn #rx"reserved function name"
                 (λ () (parse-module (list #`(: #,name (→ i32)) #`(define (#,name) 1)))))))

  (test-case "Surface signatures normalize to binary arrows over tensor bundles"
    (define forms
      '((: start (→ i32))
        (define (start) 1)
        (: pair (→ i32 i32 (⊗ i32 i32)))
        (define (pair x y) (values x y))
        (: done (→ 1))
        (define (done) (values))))
    (check-equal? (map definition-scheme
                       (program-definitions (parse-module (map (λ (form) (datum->syntax #f form)) forms))))
                  '((∀ () (→ (⊕ (⊗)) (⊕ (⊗ i32))))
                    (∀ () (→ (⊕ (⊗ i32 i32)) (⊕ (⊗ i32 i32))))
                    (∀ () (→ (⊕ (⊗)) (⊕ (⊗)))))))

  (test-case "Scheme normalization expands shorthand and preserves canonical schemes"
    (define expected '(∀ ([t : Type] [u : Type]) (→ (⊕ (⊗ (EBox t) u)) (⊕ (⊗ (Box t) u)))))
    (check-equal? (normalize-scheme #'(∀ (t [u : Type]) (→ (EBox t) u (⊗ (Box t) u))))
                  expected)
    (check-equal? (normalize-scheme (datum->syntax #f expected)) expected)
    (check-equal? (normalize-scheme #'(→ i32 i32 i32))
                  '(∀ () (→ (⊕ (⊗ i32 i32)) (⊕ (⊗ i32))))))

  (test-case "Scheme normalization rejects invalid declarations before instantiation"
    (for ([malformed (in-list (list #'(∀ (t [t : Type]) (→ (EBox t)))
                                    #'(∀ ([t : Unrestricted]) (→ (EBox t)))
                                    #'(∀ (t) (→ (EBox u)))
                                    #'(∀ (t) (→ (EBox t t)))))])
      (check-exn exn:fail:syntax? (λ () (normalize-scheme malformed)))))

  (test-case "Schemes preserve explicit kinds and default bare parameters to Type"
    (define scheme (normalize-scheme #'(∀ (a [b : Type] [c : Word] [d : Copy])
                                         (→ a b c d (⊗ a b c d)))))
    (define-values (bindings arrow) (scheme-parts scheme))
    (check-equal? bindings '([a : Type] [b : Type] [c : Word] [d : Copy]))
    (check-equal? arrow '(→ (⊕ (⊗ a b c d)) (⊕ (⊗ a b c d))))
    (check-equal? (instantiate-signature scheme values)
                  '(→ (⊕ (⊗ Type Type Word Copy)) (⊕ (⊗ Type Type Word Copy)))))

  (test-case "Zero-input signatures accept 1, the empty tensor, or no inputs"
    (for ([source (in-list (list #'(→ 1 (EBox i32))
                                 #'(→ (⊗) (EBox i32))
                                 #'(→ (EBox i32))))])
      (check-equal? (normalize-signature source) '(→ (⊕ (⊗)) (⊕ (⊗ (EBox i32)))))))

  (test-case "Word representation and copyability are independent of pointee layout"
    (define-values (nominals _ops _enums) (parse-nominals (list (datum->syntax #f aggregate-declaration))))
    (define object (list (hash-ref nominals aggregate)))
    (check-true (copyable-type? 'i32))
    (for ([type (in-list (list `(Box ,object)
                               `(EBox ,object)
                               (rigid 't 'Type) (rigid 't 'Word) (unknown)))])
      (check-true (word-type? type))
      (check-false (copyable-type? type))
      (check-equal? (type-layout type) (layout 4 4 '())))
    (define copy (rigid 't 'Copy))
    (check-true (copyable-type? copy))
    (check-true (word-type? copy))
    (check-equal? (type-layout copy) (layout 4 4 '()))
    (check-false (copyable-type? `(Box ,copy)))
    (check-true (word-type? 't '(t)))
    (check-equal? (type-layout 't '(t)) (layout 4 4 '()))
    (check-false (word-type? object))
    (check-false (copyable-type? object)))

  (test-case "Nominal layout computes field offsets and leaves unknown objects unsized"
    (define-values (nominals _ops _enums)
      (parse-nominals
       (list (datum->syntax #f aggregate-declaration)
             #'(struct (a b) pair ([fst : a] [snd : b]) #:type-name Pair)
             #'(struct triple ([x : i32] [y : (Box Aggregate)] [z : i32])))))
    (define object (list (hash-ref nominals aggregate)))
    (check-equal? (type-layout object) (layout 8 4 '(0 4)))
    (check-equal? (type-layout (list (hash-ref nominals 'triple))) (layout 12 4 '(0 4 8)))
    (check-equal? (type-layout (cadr (normalize-type #'(Box (Pair i32 (Box i32))) '() nominals)))
                  (layout 8 4 '(0 4)))
    (check-false (type-layout 'opaque-object))
    (check-false (fixed-slot-layout? 'opaque-object))
    (check-false (fixed-slot-layout? object))
    (check-true (fixed-slot-layout? `(Box ,object))))

  (test-case "Structure operations lower to field offsets and size-specific calls"
    (define wat (compile-datums structure-program))
    (check-regexp-match #rx"[(]i32.load offset=4[)]" wat)
    (check-regexp-match #rx"[(]i32.store offset=4[)]" wat)
    (for ([size (in-list '(4 8))])
      (check-regexp-match (regexp (format "[$]free-head-~a" size)) wat)
      (check-regexp-match (regexp (format "[(]call [$]alloc-~a[)]" size)) wat)
      (check-regexp-match (regexp (format "[(]call [$]free-~a[)]" size)) wat))
    (check-false (regexp-match? #rx"[$]free-head-12" wat)))

  (test-case "Type headers support forward and mutually recursive references through handles"
    (check-not-exn
     (λ () (compile-datums
            '((: relay (→ (Box Left) (Box Left)))
              (define (relay x) x)
              (struct left ([next : (EBox Right)]) #:type-name Left)
              (struct right ([next : (Box Left)]) #:type-name Right))))))

  (test-case "Explicit structure kinds are preserved and sizes stay independent of type arguments"
    (define-values (types ops _enums)
      (parse-nominals (list #'(struct ([a : Copy] [b : Word]) tagged
                                  ([tag : a] [val : b] [salt : i32]) #:type-name Tagged))))
    (define-values (read-binders _) (scheme-parts (nominal-operation-scheme (hash-ref ops 'tagged-val))))
    (define-values (ctor-binders _arrow) (scheme-parts (nominal-operation-scheme (hash-ref ops 'tagged))))
    (check-equal? read-binders '([a : Copy] [b : Copy]))
    (check-equal? ctor-binders '([a : Copy] [b : Word]))
    (check-equal? (type-layout (cadr (normalize-type #'(Box (Tagged i32 (Box i32))) '() types)))
                  (layout 12 4 '(0 4 8))))

  (test-case "All type keywords are reserved as quantifier names"
    (for ([name (in-list '(i32 Boolean Box Boxof EBox Empty-Boxof Struct Values U ⊎ Void Nothing struct enum match values let-values let*-values ⊗ → -> ⊸ ∀ All Type Word Copy))])
      (check-exn #rx"reserved type name"
                 (λ () (normalize-scheme #`(∀ (#,name) (→ i32)))))))

  (test-case "Direct signature instantiation checks the arrow and variable scope"
    (check-exn exn:fail:contract?
               (λ () (instantiate-signature '(∀ () (oops i32)) gensym)))
    (check-exn #rx"substitute-type: unbound type variable"
               (λ () (instantiate-signature '(∀ () (→ (⊕ (⊗)) (⊕ (⊗ (Box t))))) gensym))))

  (test-case "Climb lowers to a single self-recursive Wasm function"
    (match-define `(module ,fields ...) (read (open-input-string (compile-datums climb-program))))
    (define functions (filter (λ (field) (eq? (car field) 'func)) fields))
    (check-equal? (map cadr functions) '($alloc-4 $free-4 $f0 $f1 $f2 $f3))
    (check-regexp-match #rx"[(]call [$]f2[)]" (format "~s" (list-ref functions 4))))

  (test-case "Aggregate handles pass through Word polymorphism and fit in a fixed slot"
    (define wat
      (compile-datums
       `(,aggregate-declaration
         (: identity (∀ (t) (→ t t)))
         (define (identity x) x)
         (: relay (→ (Box Aggregate) (EBox Aggregate)
                     (⊗ (Box Aggregate) (EBox Aggregate))))
         (define (relay b eb)
           (let*-values ([(slot handle) (take (put (ebox) (identity eb)))])
             (debox slot)
             (values (identity b) handle))))))
    (check-regexp-match #rx"[(]result i32 i32[)]" wat)
    (check-false (regexp-match? #rx"export" wat)))

  (test-case "Different instantiations share one Wasm function per definition"
    (match-define `(module ,fields ...) (read (open-input-string (compile-datums polymorphic-program))))
    (define user-functions
      (for/list ([field (in-list fields)]
                 #:when (match field
                          [`(func ,id ,_ ...) (regexp-match? #rx"^[$]f[0-9]+$" (symbol->string id))]
                          [_ #f]))
        (cadr field)))
    (check-equal? user-functions '($f0 $f1 $f2 $f3 $f4))
    (check-equal? (filter (λ (field) (eq? (car field) 'export)) fields)
                  '((export "polymorphic-demo" (func $f4)))))

  (test-case "Copy bindings can be duplicated, discarded, peeked, and passed to Word and Type"
    (define wat (compile-datums copy-kind-program))
    (match-define `(module ,fields ...) (read (open-input-string wat)))
    (check-equal? (filter (λ (field) (eq? (car field) 'export)) fields)
                  '((export "copy-probe" (func $f8)))))

  (test-case "Quantified signatures share each parameter within one fresh instance"
    (define scheme '(∀ ([a : Type] [b : Type]) (→ (⊕ (⊗ (Box (EBox a)) b)) (⊕ (⊗ b (Box a))))))
    (match-define `(→ (⊕ (⊗ (Box (EBox ,a)) ,b)) (⊕ (⊗ ,result-b (Box ,result-a))))
      (instantiate-signature scheme gensym))
    (check-eq? a result-a)
    (check-eq? b result-b)
    (check-not-eq? a b)
    (match-define `(→ (⊕ (⊗ (Box (EBox ,next-a)) ,next-b)) ,_)
      (instantiate-signature scheme gensym))
    (check-not-eq? a next-a)
    (check-not-eq? b next-b))

  (test-case "The empty scheme instantiates its monomorphic arrow without fresh variables"
    (define arrow '(→ (⊕ (⊗ (Box i32))) (⊕ (⊗ (EBox i32) i32))))
    (check-equal? (instantiate-signature `(∀ () ,arrow)
                                         (λ (_) (fail-check "expected no fresh variables")))
                  arrow))

  (test-case "Instantiation requires explicit binders in a signature scheme"
    (for ([noncanonical (in-list '((∀ (t) (→ (⊗) (⊗ (EBox t))))
                                    (→ (⊗ i32) (⊗ i32))))])
      (check-exn exn:fail:contract? (λ () (instantiate-signature noncanonical gensym)))))

  (test-case "Demo checks and emits scalar-only exports"
    (define wat (demo-wat))
    (check-regexp-match #rx"lifecycle" wat)
    (check-regexp-match #rx"[(]result i32 i32 i32[)]" wat)
    (check-regexp-match #rx"i32.lt_s" wat)
    (check-false (regexp-match? #rx"inc-box|put-abs|replace-inner|Box|EBox" wat)))

  (test-case "inc-box emits a single load and store, with no allocator call"
    (define wat
      (compile-datums
       '((: inc-box (→ (Box i32) (Box i32)))
         (define (inc-box b)
           (let-values ([(eb v) (take b)]) (put eb (i32+ v 1)))))))
    (define function (cadr (regexp-split #rx"[$]f0" wat)))
    (check-equal? (length (regexp-match* #rx"i32.load" function)) 1)
    (check-equal? (length (regexp-match* #rx"i32.store" function)) 1)
    (check-false (regexp-match? #rx"call" function)))

  (test-case "Allocate an explicitly annotated empty slot and free it"
    (define wat
      (compile-datums
       '((: demo (→ 1))
         (define (demo) (debox (ann (ebox) (EBox (Box i32))))))))
    (check-regexp-match #rx"[$]alloc" wat)
    (check-regexp-match #rx"[$]free" wat))

  (test-case "Infer element types through sequential bindings and a later user call"
    (check-not-exn
     (λ ()
       (compile-datums
        '((: create (→ (Box i32)))
          (define (create) (let* ([eb (ebox)] [x 42]) (put eb x)))
          (: release (→ (EBox i32) (⊗)))
          (define (release eb) (debox eb))
          (: main (→ i32))
          (define (main)
            (let*-values ([(eb) (ebox)]
                          [() (release eb)]
                          [(eb n) (take (create))])
              (debox eb)
              (i32+ n n))))))))

  (test-case "Branch ownership is compared after the condition"
    (check-not-exn
     (λ ()
       (compile-datums
        '((: condition (→ (EBox i32) Boolean))
          (define (condition scratch) (let-values ([() (debox scratch)]) #t))
          (: main (→ (EBox i32) (EBox i32) (⊗ i32 i32)))
          (define (main scratch eb)
            (if (condition scratch)
                (begin (debox eb) (values 1 2))
                (begin (debox eb) (values 3 4)))))))))

  (test-case "The two arms may consume the same bindings in different orders"
    (check-not-exn
     (λ ()
       (compile-datums
        '((: dispose (→ Boolean (EBox i32) (EBox i32) 1))
          (define (dispose flag a b)
            (if flag
                (let-values ([() (debox a)]) (debox b))
                (let-values ([() (debox b)]) (debox a)))))))))

  (define (reject label message forms)
    (test-case label
      (check-exn (λ (exn)
                   (and (exn:fail:syntax? exn)
                        (regexp-match? message (exn-message exn))))
                 (λ () (compile-datums forms)))))

  (test-case "Struct match loads both fields directly with no tag dispatch"
    (define wat (compile-datums '((struct point ([x : i32] [y : i32]) #:type-name Point)
                                 (: point-sum (→ (Box Point) i32))
                                 (define (point-sum p)
                                   (match/enum [eb p] [(point x y) (debox eb) (i32+ x y)])))))
    (match-define `(module ,fields ...) (read (open-input-string wat)))
    (match-define `(func $f0 ,body ...)
      (findf (λ (field) (match field [`(func $f0 ,_ ...) #t] [_ #f])) fields))
    (check-equal? (filter (λ (instruction) (eq? (car instruction) 'i32.load)) body)
                  '((i32.load offset=0) (i32.load offset=4)))
    (check-false (ormap (λ (instruction) (memq (car instruction) '(i32.eq if unreachable))) body)))

  (test-case "Struct match supports polymorphic fields and recursive handles"
    (check-not-exn (λ () (compile-datums struct-match-program))))

  (define (reject-struct-match label message arms)
    (reject label message
            `((struct point ([x : i32] [y : i32]) #:type-name Point)
              (struct other ([x : i32] [y : i32]))
              (: bad (→ (Box Point) i32))
              (define (bad p) (match/enum [eb p] ,@arms)))))
  (reject-struct-match "Struct matches use the constructor name, not the type name"
                       #rx"variant Point does not belong to Point" '([(Point x y) (debox eb) x]))
  (reject-struct-match "A different struct constructor does not match"
                       #rx"variant other does not belong to Point" '([(other x y) (debox eb) x]))
  (reject-struct-match "A struct match/enum requires its one branch"
                       #rx"non-exhaustive match/enum; missing variants: point" '())
  (reject-struct-match "A struct match/enum rejects duplicate branches" #rx"duplicate match/enum variant: point"
                       '([(point x y) (debox eb) x] [(point x y) (debox eb) y]))
  (reject-struct-match "A struct match checks field arity" #rx"variant point requires 2 field"
                       '([(point x) (debox eb) x]))
  (reject-struct-match "A struct match rejects duplicate field binders" #rx"duplicate binding: x"
                       '([(point x x) (debox eb) x]))
  (reject-struct-match "A struct match rejects a field colliding with the ebox binder" #rx"duplicate binding: eb"
                       '([(point eb y) (debox eb) y]))
  (reject-struct-match "A struct match cannot leak an empty box" #rx"unused linear binding: eb"
                       '([(point x y) x]))
  (reject-struct-match "A struct match cannot reuse an empty box" #rx"linear binding already consumed: eb"
                       '([(point x y) (debox eb) (debox eb) x]))
  (reject-struct-match "A struct match body requires zero intermediate results" #rx"let-values pattern: expected 0 value"
                       '([(point x y) (debox eb) y x]))
  (for ([type (in-list '(i32 (EBox Point)))])
    (reject (format "A struct match rejects ~s as a scrutinee" type)
            #rx"match/enum requires a Box of an enum or struct, got"
            `((struct point ([x : i32] [y : i32]) #:type-name Point)
              (: bad (→ ,type i32)) (define (bad p) (match/enum [eb p] [(point x y) (debox eb) x])))))
  (reject "A struct match cannot leak a linear field" #rx"unused linear binding: b"
          '((struct crate ([payload : (Box i32)]))
            (: bad (→ (Box crate) i32))
            (define (bad p) (match/enum [eb p] [(crate b) (debox eb) 0]))))
  (reject "A struct match cannot duplicate a linear field" #rx"linear binding already consumed: b"
          '((struct crate ([payload : (Box i32)]))
            (: bad (→ (Box crate) (⊗ (Box i32) (Box i32))))
            (define (bad p) (match/enum [eb p] [(crate b) (debox eb) (values b b)]))))

  (test-case "One polymorphic Option function accepts both payload representations"
    (match-define `(module ,fields ...) (read (open-input-string (compile-datums option-program))))
    (define definitions
      (for/list ([field (in-list fields)] #:when (eq? (car field) 'func)) (cadr field)))
    (check-equal? (filter (λ (id) (regexp-match? #rx"^[$]f[0-9]+$" (symbol->string id))) definitions)
                  '($f0 $f1 $f2 $f3 $f4 $f5 $f6 $f7)))

  (test-case "Nullary enum types can come from annotations or a sibling branch's fields"
    (check-not-exn
     (λ () (compile-datums
            '((enum (a) Option (none) (some a))
              (: annotated (→ (Box (Option i32))))
              (define (annotated) (ann (none) (Box (Option i32))))
              (: inferred (→ i32))
              (define (inferred)
                (match/enum [eb (none)]
                  [(none) (debox eb) 0]
                  [(some x) (debox eb) (i32+ x 1)])))))))

  (test-case "Multi-variant enums keep a tag and recursive enum shells use their full size"
    (define-values (types _ enums)
      (parse-nominals (list #'(enum Ordering (less) (equal) (greater))
                            #'(enum (a) Listof (null) (cons a (Box (Listof a)))))))
    (define ordering (hash-ref types 'Ordering))
    (check-equal? (type-layout (list ordering)) (layout 4 4 '(0)))
    (check-equal? (map variant-tag (hash-ref enums ordering)) '(0 1 2))
    (check-equal? (type-layout (cadr (normalize-type #'(Box (Listof i32)) '() types)))
                  (layout 12 4 '(0 4 8)))
    (define wat (compile-datums '((enum (a) Listof (null) (cons a (Box (Listof a))))
                                 (: empty (→ (Box (Listof i32))))
                                 (define (empty) (null)))))
    (check-regexp-match #rx"[(]call [$]alloc-12[)]" wat))

  (test-case "Single-variant enums omit tags, lower 0-field units as ZSTs, and match directly"
    (define-values (types _ enums)
      (parse-nominals (list #'(enum Single (only i32))
                            #'(enum Unit (unit)))))
    (define single (hash-ref types 'Single))
    (define unit (hash-ref types 'Unit))
    (check-equal? (type-layout (list single)) (layout 4 4 '(0)))
    (check-equal? (map variant-tag (hash-ref enums single)) '(#f))
    (check-equal? (type-layout (list unit)) (layout 0 4 '()))
    (check-true (zero-slot-object? (list unit)))
    (check-equal? (map variant-tag (hash-ref enums unit)) '(#f))
    (define single-wat
      (compile-datums '((enum Single (only i32))
                        (: unwrap (→ (Box Single) i32))
                        (define (unwrap s) (match/enum [eb s] [(only x) (debox eb) x]))
                        (: wrap (→ i32 (Box Single)))
                        (define (wrap x) (only x)))))
    (match-define `(module ,fields ...) (read (open-input-string single-wat)))
    (match-define `(func $f0 ,body ...)
      (findf (λ (field) (match field [`(func $f0 ,_ ...) #t] [_ #f])) fields))
    (check-equal? (filter (λ (instruction) (eq? (car instruction) 'i32.load)) body)
                  '((i32.load offset=0)))
    (check-false (ormap (λ (instruction) (memq (car instruction) '(i32.eq if unreachable))) body))
    (check-regexp-match #rx"[(]call [$]alloc-4[)]" single-wat)
    (check-regexp-match #rx"[(]call [$]free-4[)]" single-wat)
    (check-false (regexp-match? #rx"[$]free-head-8" single-wat))
    (define unit-wat
      (compile-datums '((enum Unit (unit))
                        (: cycle (→ 1))
                        (define (cycle) (match/enum [eb (unit)] [(unit) (debox eb)])))))
    (check-false (regexp-match? #rx"[$]alloc-4|[$]free-4|[$]free-head-4" unit-wat))
    (check-regexp-match #rx"[(]i32[.]const 1[)]" unit-wat)
    (check-regexp-match #rx"[(]drop[)]" unit-wat)
    (match-define `(module ,unit-fields ...) (read (open-input-string unit-wat)))
    (match-define `(func $f0 ,unit-body ...)
      (findf (λ (field) (match field [`(func $f0 ,_ ...) #t] [_ #f])) unit-fields))
    (check-false (ormap (λ (instruction) (memq (car instruction) '(i32.load i32.eq if unreachable))) unit-body)))

  (test-case "Recursive list reversal frees the null shell and allocates no blocks"
    (match-define `(module ,fields ...) (read (open-input-string (compile-datums list-program))))
    (define reverse-function (findf (λ (field) (match field [`(func $f0 ,_ ...) #t] [_ #f])) fields))
    (define code (format "~s" reverse-function))
    (check-regexp-match #rx"[(]call [$]f0[)]" code)
    (check-regexp-match #rx"[(]call [$]free-12[)]" code)
    (check-false (regexp-match? #rx"[(]call [$]alloc-" code)))

  (test-case "Short branches skip inactive fields and invalid tags trap"
    (define wat (compile-datums '((enum Packet (long i32 i32) (short))
                                 (: inspect (→ (Box Packet) i32))
                                 (define (inspect b)
                                   (match/enum [eb b]
                                     [(short) (debox eb) 0]
                                     [(long x y) (debox eb) (i32+ x y)])))))
    (match-define `(module ,fields ...) (read (open-input-string wat)))
    (define dispatch
      (for*/first ([field (in-list fields)] #:when (match field [`(func $f0 ,_ ...) #t] [_ #f])
                   [instruction (in-list (cddr field))] #:when (eq? (car instruction) 'if))
        instruction))
    (check-match dispatch
                 `(if (result i32) (then (local.get ,_) (call $free-12) (i32.const 0))
                      (else ,_ ... (if (result i32) (then ,_ ...) (else (unreachable)))))))

  (for ([fixture (in-list '(((enum ([a : Copy]) Option (none) (some a)) none (Box (Option i32)))
                             ((enum (a) Listof (null) (cons a (Box (Listof a)))) null (Box (Listof i32)))
                             ((enum (a) Phantom (phantom)) phantom (Box (Phantom i32)))))])
    (match-define (list declaration ctor type) fixture)
    (reject (format "Unconstrained ~a needs a type annotation" ctor)
            (regexp (regexp-quote (format "(ann (~a) ~s)" ctor type)))
            `(,declaration (: bad (→ i32)) (define (bad) (let ([unused (,ctor)]) 0)))))

  (reject "Enums require at least one variant" #rx"at least one variant" '((enum Empty)))
  (reject "Nominal sums with the same layout are distinct" #rx"expected [(]Box Second[)], got [(]Box First[)]"
          '((enum First (first)) (enum Second (second))
            (: bad (→ (Box First) (Box Second))) (define (bad b) b)))
  (reject "Type applications of enums check arity" #rx"Option expects 1 type argument"
          '((enum (a) Option (none) (some a))
            (: bad (→ (Box (Option i32 i32)) i32)) (define (bad x) 0)))
  (reject "Type applications of enums check kinds" #rx"Option requires a Copy type argument"
          '((enum ([a : Copy]) Option (none) (some a))
            (: bad (→ (Box (Option (Box i32))) i32)) (define (bad x) 0)))
  (reject "Inferred constructors check enum parameter kinds" #rx"some: type parameter requires a Copy type"
          '((enum ([a : Copy]) Option (none) (some a))
            (: bad (→ (Box i32) (Box i32)))
            (define (bad x) (match/enum [eb (some x)] [(some y) (debox eb) y] [(none) (debox eb) (put (ebox) 0)]))))
  (reject "Variants require Word fields" #rx"expected a Word type"
          '((struct pair ([x : i32] [y : i32])) (enum Bad (bad pair))))
  (reject "A single-variant unit enum still cannot be passed by value" #rx"expected a Word type"
          '((enum Unit (unit)) (: bad (→ Unit i32)) (define (bad x) 0)))
  (reject "A single-variant one-field enum still cannot be passed by value" #rx"expected a Word type"
          '((enum Single (only i32)) (: bad (→ Single i32)) (define (bad x) 0)))
  (for ([fixture (in-list '((put (EBox Unit) (put x 0))
                             (take (Box Unit) (take x))
                             (swap (Box Unit) (swap x 0))
                             (peek (Box Unit) (peek x))))])
    (match-define (list name input body) fixture)
    (reject (format "~a rejects a single-variant unit enum payload" name)
            (regexp (format "~a: .*requires a (Word|Copy)" name))
            `((enum Unit (unit)) (: bad (→ ,input 1)) (define (bad x) ,body))))
  (test-case "Struct and enum headers can refer to each other through handles"
    (check-not-exn
     (λ () (compile-datums
            '((struct record ([e : (Box State)]) #:type-name Record)
              (enum State (off) (on (EBox Record)))
              (: probe (→ (Box Record)))
              (define (probe) (put (ebox) (record (on (ebox))))))))))
  (reject "Matching struct and enum type names conflict" #rx"duplicate nominal type: Value"
          '((enum Value (zero)) (struct value ([n : i32]) #:type-name Value)))
  (reject "Enum and structure operations share one namespace" #rx"conflicting nominal operation name: p-x"
          '((struct p ([x : i32])) (enum E (p-x))))
  (reject "Variant-put names cannot collide with other constructors" #rx"conflicting nominal operation name: v-put"
          '((enum E (v) (v-put))))
  (reject "Generated operations cannot use another nominal type name" #rx"conflicting nominal operation name: Cell"
          '((struct cell ([x : i32]) #:type-name Cell) (enum E (Cell))))
  (reject "User functions cannot replace variants" #rx"function name conflicts with a nominal operation"
          '((enum E (v)) (: v (→ i32)) (define (v) 4)))
  (reject "User functions cannot reuse enum type names" #rx"function name conflicts with a nominal type"
          '((enum E (v)) (: E (→ i32)) (define (E) 4)))
  (reject "Match is reserved as a variant name" #rx"reserved.*identifier" '((enum E (match))))
  (reject "Enum is reserved as a function name" #rx"reserved function name"
          '((: enum (→ i32)) (define (enum) 0)))

  (define (reject-match label message arms)
    (reject label message
            `((enum Event (quiet) (live i32)) (enum Other (alien))
              (: bad (→ (Box Event) i32))
              (define (bad e) (match/enum [eb e] ,@arms)))))
  (reject-match "Match/enum rejects missing branches" #rx"non-exhaustive match/enum.*live" '([(quiet) (debox eb) 0]))
  (reject-match "Match/enum rejects duplicate branches" #rx"duplicate match/enum variant: quiet"
                '([(quiet) (debox eb) 0] [(quiet) (debox eb) 0]))
  (reject-match "Match rejects variants of a different enum" #rx"variant alien does not belong to Event"
                '([(alien) (debox eb) 0]))
  (reject-match "Match checks field arity" #rx"variant live requires 1 field"
                '([(live) (debox eb) 0] [(quiet) (debox eb) 0]))
  (reject-match "Match rejects a field colliding with the ebox binder" #rx"duplicate binding: eb"
                '([(live eb) (debox eb) 0] [(quiet) (debox eb) 0]))
  (reject-match "Match requires a nonempty branch body" #rx"branch requires at least one body"
                '([(quiet)] [(live x) (debox eb) x]))
  (reject-match "Match rejects leaked empty boxes" #rx"unused linear binding: eb"
                '([(quiet) 0] [(live x) (debox eb) x]))
  (reject-match "Match rejects reused empty boxes" #rx"linear binding already consumed: eb"
                '([(quiet) (debox eb) (debox eb) 0] [(live x) (debox eb) x]))
  (reject-match "Match/enum branches agree on result count" #rx"match/enum branch result: expected 1 value.*got 2"
                '([(quiet) (debox eb) 0] [(live x) (debox eb) (values x x)]))
  (reject-match "Match body sequences require zero intermediate results" #rx"let-values pattern: expected 0 value"
                '([(quiet) (debox eb) 1 0] [(live x) (debox eb) x]))
  (reject "Match/enum requires the [eb expr] binding pair" #rx"expected [(]match/enum \\[eb expr\\]"
          '((enum Event (quiet) (live i32))
            (: bad (→ (Box Event) i32))
            (define (bad e) (match/enum e [(quiet) 0] [(live x) x]))))
  (reject "Match rejects a non-identifier ebox binder" #rx"expected binding identifiers"
          '((enum Event (quiet))
            (: bad (→ (Box Event) i32))
            (define (bad e) (match/enum [1 e] [(quiet) 0]))))
  (for ([type (in-list '(i32 (EBox Event) (Box i32)))])
    (reject (format "Match/enum rejects ~s as a scrutinee" type) #rx"match/enum requires a Box of an enum or struct"
            `((enum Event (quiet))
              (: bad (→ ,type i32)) (define (bad x) (match/enum [eb x] [(quiet) (debox eb) 0])))))
  (reject "Match/enum requires a single scrutinee result" #rx"match/enum scrutinee: expected 1 value, got 2"
          '((enum EmptyField (empty-field))
            (: bad (→ i32))
            (define (bad) (match/enum [eb (values (empty-field) (empty-field))] [(empty-field) (debox eb) 0]))))
  (reject "Match/enum branches agree on PreRacket types even when both erase to i32" #rx"match/enum branch result: expected [(]Box i32[)], got [(]EBox i32[)]"
          '((enum Event (quiet) (live i32))
            (: bad (→ (Box Event) (Box i32)))
            (define (bad e) (match/enum [eb e]
                              [(quiet) (debox eb) (put (ebox) 0)]
                              [(live x) (debox eb) (ann (ebox) (EBox i32))]))))
  (reject "Match/enum branches agree on outer linear consumption" #rx"match/enum branches consume different outer linear bindings"
          '((enum Event (quiet) (live i32))
            (: bad (→ (Box Event) (EBox i32) i32))
            (define (bad e x) (match/enum [eb e] [(quiet) (debox eb) (debox x) 0] [(live v) (debox eb) v]))))
  (reject "Match cannot leak a linear field" #rx"unused linear binding: b"
          '((enum Cargo (cargo (Box i32))) (: bad (→ (Box Cargo) i32))
            (define (bad e) (match/enum [eb e] [(cargo b) (debox eb) 0]))))
  (reject "Match cannot duplicate a linear field" #rx"linear binding already consumed: b"
          '((enum Cargo (cargo (Box i32))) (: bad (→ (Box Cargo) (⊗ (Box i32) (Box i32))))
            (define (bad e) (match/enum [eb e] [(cargo b) (debox eb) (values b b)]))))

  (for ([body (in-list '((begin (ebox) 1) (begin 42 1) (begin (values 1 2) 3)))])
    (reject (format "Begin rejects the non-unit intermediate in ~s" body)
            #rx"let-values pattern: expected 0 value[(]s[)]"
            `((: bad (→ i32)) (define (bad) ,body))))
  (reject "Let* rejects a linear value in a non-final body position"
          #rx"let-values pattern: expected 0 value[(]s[)]"
          '((: box (∀ (t) (→ t (Box t))))
            (define (box v) (put (ebox) v))
            (: bad (→ i32))
            (define (bad) (let* ([b (box 1)]) b 42))))

  (define (reject-aggregate label message forms)
    (reject label message (cons aggregate-declaration forms)))
  (reject "Equal field layouts do not equate nominal types" #rx"expected [(]Box Two[)], got [(]Box One[)]"
          '((struct one ([x : i32]) #:type-name One)
            (struct two ([x : i32]) #:type-name Two)
            (: bad (→ (Box One) (Box Two)))
            (define (bad b) b)))
  (reject-aggregate "A zero-argument nominal type is written without parentheses" #rx"without parentheses"
                    '((: bad (→ (Box (Aggregate)) i32)) (define (bad b) 0)))
  (reject "A polymorphic nominal type requires the declared arity" #rx"Pair expects 2 type argument"
          '((struct (a b) pair ([fst : a] [snd : b]) #:type-name Pair)
            (: bad (→ (Box Pair) (Box Pair))) (define (bad b) b)))
  (reject "Nominal type application checks kind bounds" #rx"Tagged requires a Copy type argument"
          '((struct ([a : Copy] [b : Word]) tagged ([tag : a] [val : b]) #:type-name Tagged)
            (: bad (→ (Box (Tagged (Box i32) i32)) i32)) (define (bad b) 0)))
  (reject "Only the selected polymorphic field must be Copy for a read" #rx"pair-snd: type parameter requires a Copy type"
          '((struct (a b) pair ([fst : a] [snd : b]) #:type-name Pair)
            (: bad (→ (Box (Pair i32 (Box i32))) (⊗ (Box (Pair i32 (Box i32))) (Box i32))))
            (define (bad p) (pair-snd p))))
  (reject "Copy field overwrites cannot discard a linear payload" #rx"pair-set-snd: type parameter requires a Copy type"
          '((struct (a b) pair ([fst : a] [snd : b]) #:type-name Pair)
            (: bad (→ (Box (Pair i32 (Box i32))) (Box i32) (Box (Pair i32 (Box i32)))))
            (define (bad p b) (pair-set-snd p b))))
  (for ([name (in-list '(aggregate-handle aggregate-set-handle))])
    (reject-aggregate (format "Concrete linear fields have no ~a operation" name)
                      (regexp (format "unknown function: ~a" name))
                      `((: bad (→ (Box Aggregate) (Box Aggregate))) (define (bad b) (,name b)))))
  (reject-aggregate "An aggregate annotation checks the annotated value's type" #rx"ann: expected Aggregate, got i32"
                    '((: bad (→ Aggregate)) (define (bad) (ann 1 Aggregate))))
  (reject "Structure names are nominal and unique" #rx"duplicate nominal type: T"
          '((struct p ([x : i32]) #:type-name T) (struct q ([x : i32]) #:type-name T)))
  (reject "Field names are unique" #rx"duplicate structure field: x"
          '((struct p ([x : i32] [x : i32]))))
  (reject "Type parameter names are unique" #rx"duplicate type variable: t"
          '((struct (t t) p ([x : t]))))
  (for ([declaration (in-list '((struct ebox ([x : i32]))
                                (struct p ([x : i32]) #:type-name Box)
                                (struct p ([x : i32]) #:type-name EBox)
                                (struct p ([struct : i32]))))])
    (reject (format "Reject reserved structure or enum identifier in ~s" declaration)
            #rx"reserved structure or enum identifier" (list declaration)))
  (reject "Generated operations cannot collide with one another" #rx"conflicting nominal operation name: p-set-x"
          '((struct p ([x : i32] [set-x : i32]))))
  (reject "A user definition cannot replace a generated operation" #rx"function name conflicts with a nominal operation"
          '((: p-take (→ i32)) (define (p-take) 1) (struct p ([x : i32]))))
  (reject "A multi-field copyable structure still cannot occupy a Copy Word parameter"
          #rx"keep: type parameter requires a Copy type"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (: keep (∀ ([t : Copy]) (→ t t)))
            (define (keep x) x)
            (: bad (→ Point Point))
            (define (bad p) (keep p))))
  (reject "The anonymous structure spelling has been removed" #rx"declared structure type"
          '((: bad (→ (Box (Struct i32 i32)) i32)) (define (bad x) 0)))
  (reject-aggregate "An aggregate box handle cannot be duplicated" #rx"linear binding already consumed: b"
          `((: bad (→ (Box ,aggregate) (⊗ (Box ,aggregate) (Box ,aggregate))))
            (define (bad b) (values b b))))
  (reject-aggregate "An aggregate empty-box handle cannot be dropped" #rx"unused linear binding: eb"
          `((: bad (→ (EBox ,aggregate) 1)) (define (bad eb) (values))))
  (reject-aggregate "A Word parameter cannot stand for an aggregate under a handle" #rx"keep: type parameter requires a Word"
          `((: keep (∀ (t) (→ (Box t) (Box t))))
            (define (keep b) b)
            (: bad (→ (Box ,aggregate) (Box ,aggregate)))
            (define (bad b) (keep b))))
  (reject-aggregate "Deferred instantiation errors follow source order" #rx"keep-first: type parameter requires a Word"
          `((: keep-first (∀ (t) (→ (Box t) (Box t))))
            (define (keep-first b) b)
            (: keep-second (∀ (t) (→ (Box t) (Box t))))
            (define (keep-second b) b)
            (: bad (→ (Box ,aggregate) (Box ,aggregate) (⊗ (Box ,aggregate) (Box ,aggregate))))
            (define (bad a b) (values (keep-first a) (keep-second b)))))
  (test-case "Annotated and inferred aggregate allocation use the size-eight bucket"
    (define wat (compile-datums
                 `(,aggregate-declaration
                   (: reserve (→ (EBox Aggregate)))
                   (define (reserve) (ebox))
                   (: release (→ 1))
                   (define (release) (begin (debox (reserve)) (debox (ann (ebox) (EBox Aggregate))))))))
    (check-equal? (length (regexp-match* #rx"[(]call [$]alloc-8[)]" wat)) 2)
    (check-equal? (length (regexp-match* #rx"[(]call [$]free-8[)]" wat)) 2)
    (check-false (regexp-match? #rx"[$]free-head-4" wat)))
  (reject-aggregate "Put on a struct empty box checks the struct payload type" #rx"put argument 2: expected Aggregate, got i32"
          `((: bad (→ (EBox ,aggregate) (Box ,aggregate))) (define (bad eb) (put eb 0))))
  (reject-aggregate "Take on a linear struct box enforces linear consumption of the unpacked struct" #rx"unused linear binding: payload"
          `((: bad (→ (Box ,aggregate) (EBox ,aggregate)))
            (define (bad b) (let-values ([(eb payload) (take b)]) eb))))
  (reject-aggregate "Swap on a struct box checks the replacement struct type" #rx"swap argument 2: expected Aggregate, got i32"
          `((: bad (→ (Box ,aggregate) (Box ,aggregate)))
            (define (bad b) (let-values ([(next payload) (swap b 0)]) next))))

  (reject "A polymorphic parameter must be consumed" #rx"unused linear binding: x"
          '((: bad (∀ (t) (→ t 1)))
            (define (bad x) (values))))
  (reject "A polymorphic parameter cannot be duplicated" #rx"linear binding already consumed: x"
          '((: bad (∀ (t) (→ t (⊗ t t))))
            (define (bad x) (values x x))))
  (reject "An abstract type cannot be used in scalar arithmetic" #rx"expected i32, got t"
          '((: bad (∀ (t) (→ t i32)))
            (define (bad x) (i32+ x 1))))
  (reject "An abstract type cannot serve as a condition" #rx"if condition: expected Boolean, got t"
          '((: bad (∀ (t) (→ t i32)))
            (define (bad x) (if x 1 0))))
  (reject "An abstract payload cannot be copied out of a box" #rx"peek: type parameter requires a Copy type, got t"
          '((: bad (∀ (t) (→ (Box t) (⊗ (Box t) t))))
            (define (bad b) (peek b))))
  (reject "An abstract type cannot be treated as an empty box" #rx"debox argument 1: expected [(]EBox [?][)], got t"
          '((: bad (∀ (t) (→ t 1)))
            (define (bad x) (debox x))))
  (reject "Distinct quantified parameters cannot be unified" #rx"bad return: expected b, got a"
          '((: bad (∀ (a b) (→ a b)))
            (define (bad x) x)))
  (reject "Type parameter scope ends with its function" #rx"bound type variable"
          '((: identity (∀ (t) (→ t t)))
            (define (identity x) x)
            (: bad (→ (EBox i32)))
            (define (bad) (ann (ebox) (EBox t)))))
  (reject "An allocation with a cyclic constraint has an infinite type" #rx"put argument 2: infinite type [(]occurs check failed"
          '((: bad (→ (Box i32)))
            (define (bad) (let ([eb (ebox)]) (put eb eb)))))

  (reject "A Box cannot be deboxed" #rx"debox argument 1: expected [(]EBox"
          '((: bad (→ (Box i32) 1))
            (define (bad b) (debox b))))
  (reject "An EBox cannot be taken" #rx"take argument 1: expected [(]Box"
          '((: bad (→ (EBox i32) (⊗ (EBox i32) i32)))
            (define (bad eb) (take eb))))
  (reject "An EBox cannot be peeked" #rx"peek argument 1: expected [(]Box"
          '((: bad (→ (EBox i32) (⊗ (Box i32) i32)))
            (define (bad eb) (peek eb))))
  (reject "A nested box cannot be peeked" #rx"peek: type parameter requires a Copy type, got [(]Box i32[)]"
          '((: bad (→ (Box (Box i32)) (⊗ (Box i32) i32)))
            (define (bad b) (peek b))))
  (reject-aggregate "An aggregate payload cannot be peeked" #rx"peek: type parameter requires a Copy type, got Aggregate"
          `((: bad (→ (Box ,aggregate) (Box ,aggregate)))
            (define (bad b) (let-values ([(b payload) (peek b)]) b))))
  (reject "A Word binding cannot be duplicated" #rx"linear binding already consumed: x"
          '((: bad (∀ ([t : Word]) (→ t (⊗ t t))))
            (define (bad x) (values x x))))
  (reject "A Word binding cannot be dropped" #rx"unused linear binding: x"
          '((: bad (∀ ([t : Word]) (→ t 1)))
            (define (bad x) (values))))
  (reject "A box stays linear even with a Copy payload" #rx"linear binding already consumed: b"
          '((: bad (∀ ([t : Copy]) (→ (Box t) (⊗ (Box t) (Box t)))))
            (define (bad b) (values b b))))
  (reject "A Copy bound does not equate a rigid parameter with i32" #rx"bad return: expected i32, got t"
          '((: bad (∀ ([t : Copy]) (→ t i32)))
            (define (bad x) x)))

  (for ([payload (in-list (list '(Box i32) '(EBox i32) `(Box ,aggregate) 't 't))]
        [binders (in-list '(() () () ([t : Type]) ([t : Word])))])
    (for ([case (in-list
                 `((dup (→ ,payload (⊗ ,payload ,payload)) (x) (dup x))
                   (drop (→ ,payload 1) (x) (drop x))
                   (set-box (→ (Box ,payload) ,payload (Box ,payload)) (b x) (set-box b x))
                   (peek (→ (Box ,payload) (⊗ (Box ,payload) ,payload)) (b) (peek b))))])
      (match-define `(,callee ,arrow ,params ,body) case)
      (reject (format "~a rejects ~s with binders ~s" callee payload binders)
              (regexp (format "~a: type parameter requires a Copy type, got ~a"
                              callee (regexp-quote (format "~s" payload))))
              (cons aggregate-declaration (append copy-operations `((: bad (∀ ,binders ,arrow)) (define (bad ,@params) ,body)))))))
  (reject "A Box parameter cannot leak" #rx"unused linear binding: b"
          '((: bad (→ (Box i32) i32))
            (define (bad b) 0)))
  (reject "An EBox binding cannot leak" #rx"unused linear binding: eb"
          '((: bad (→ (Box i32) i32))
            (define (bad b) (let-values ([(eb v) (take b)]) v))))
  (reject "The inner box returned by swap cannot leak" #rx"unused linear binding: old-inner"
          '((: bad (→ (Box (Box i32)) (Box i32) (Box (Box i32))))
            (define (bad outer new)
              (let-values ([(outer2 old-inner) (swap outer new)]) outer2))))
  (reject "A swap argument cannot alias a value consumed by an earlier argument"
          #rx"linear binding already consumed: b"
          '((: bad (→ (Box i32) (⊗ (Box (Box i32)) (Box i32))))
            (define (bad b) (swap (put (ebox) b) b))))
  (reject "A linear value cannot be returned twice" #rx"linear binding already consumed: b"
          '((: bad (→ (Box i32) (⊗ (Box i32) (Box i32))))
            (define (bad b) (values b b))))
  (reject "Branches must consume the same bindings" #rx"then only: a; else only: b"
          '((: bad (→ Boolean (Box i32) (Box i32) (Box i32)))
            (define (bad flag a b) (if flag a b))))
  (reject "A shadowed binding has its own identity" #rx"else only: eb"
          '((: bad (→ Boolean (EBox i32) 1))
            (define (bad flag eb)
              (if flag (let ([eb (ann (ebox) (EBox i32))]) (debox eb)) (debox eb)))))
  (reject "Branch results must have the same PreRacket types even after identical erasure"
          #rx"if branch result: expected [(]Box"
          '((: bad (→ Boolean (Box i32) (Box i32)))
            (define (bad flag b)
              (if flag b (let-values ([(eb v) (take b)]) eb)))))
  (reject "A branch condition must produce Boolean" #rx"if condition: expected Boolean"
          '((: bad (→ (Box i32) i32))
            (define (bad b) (if b 1 0))))
  (reject "A binding pattern must match the producer arity" #rx"let-values pattern: expected 1 value"
          '((: bad (→ (Box i32) i32))
            (define (bad b) (let ([v (take b)]) 0))))
  (reject "An ebox with unknown element layout needs ann" #rx"ebox: cannot infer the element type and its static layout; use [(]ann [(]ebox[)] [(]EBox T[)][)]"
          '((: bad (→ 1))
            (define (bad) (let ([eb (ebox)]) (debox eb)))))
  (reject "Conflicting ebox constraints are rejected" #rx"put argument 2: expected [(]Box"
          '((: bad (→ (Box (Box i32))))
            (define (bad)
              (let* ([eb (ebox)] [eb (ann eb (EBox (Box i32)))])
                (put eb 3)))))
  ;; --- Unboxed n-ary sums (⊕), additive zero (0), variant, match/values-at, absurd ---

  (test-case "Sum and zero normalization, non-flattening, and slot widths"
    (check-equal? (normalize-stack-type #'0) '0)
    (check-equal? (normalize-stack-type #'(⊕)) '0)
    (check-equal? (normalize-stack-type #'(⊕ i32)) 'i32)
    (check-equal? (normalize-stack-type #'(⊕ (⊕ i32 1) i32)) '(⊕ (⊕ i32 1) i32))
    (check-equal? (normalize-stack-type #'(⊕ 0 i32)) '(⊕ 0 i32))
    (check-equal? (type-slots '0) 0)
    (check-equal? (type-slots '1) 0)
    (check-equal? (type-slots 'i32) 1)
    (check-equal? (type-slots '(⊕ 1 1)) 1)
    (check-equal? (type-slots '(⊕ i32 i32)) 2)
    (check-equal? (type-slots '(⊕ 1 (⊗ i32 i32))) 3)
    (check-equal? (type-slots '(⊕ (⊕ i32 1) i32)) 3)
    (check-equal? (type-slots '(⊕ 0 i32)) 2))

  (test-case "Concrete copyability is distinct from Word-sized [t : Copy]"
    (check-true (copyable-type? '0))
    (check-true (copyable-type? '(⊕ 1 1)))
    (check-true (copyable-type? '(⊕ i32 i32)))
    (check-false (copyable-type? '(⊕ (Box i32) i32)))
    (for ([type (in-list '(0 (⊕ 1 1) (⊕ i32 i32)))])
      (check-false (word-type? type))
      (check-false (kind-allows? 'Copy type))
      (check-false (kind-allows? 'Word type))))

  (test-case "Copyable unboxed sums can be copied and dropped in concrete code, but not auto-exported"
    (define wat
      (compile-datums
       '((: use-twice (→ (⊕ i32 i32) (⊗ i32 i32)))
         (define (use-twice s)
           (let ([drop-copy s])
             (values
              (match/values-at s [(0 x) x] [(1 y) y])
              (match/values-at s [(0 x) (i32+ x 1)] [(1 y) (i32+ y 1)]))))
         (: drop-zero (→ 0 i32))
         (define (drop-zero z) 42)
         (: run (→ (⊗ i32 i32)))
         (define (run) (use-twice (values-at 0 10))))))
    (check-regexp-match #rx"br_table" wat)
    (check-regexp-match #rx"export \"run\"" wat)
    (check-false (regexp-match? #rx"export \"use-twice\"" wat))
    (check-false (regexp-match? #rx"export \"drop-zero\"" wat)))

  (for ([bad-sum (in-list '(0 (⊕ 1 1) (⊕ i32 i32)))])
    (reject (format "Multi-slot or zero copyable type ~s cannot instantiate ∀[t : Copy]" bad-sum)
            #rx"dup: type parameter requires a Copy type"
            (append copy-operations
                    `((: bad (→ ,bad-sum (⊗ ,bad-sum ,bad-sum)))
                      (define (bad x) (dup x))))))

  (test-case "Unboxed sums support bidirectional inference, nested tags, linear payloads, and 1-ary match/values-at"
    (define wat
      (compile-datums
       '((: box (∀ (t) (→ t (Box t))))
         (define (box v) (put (ebox) v))
         (: unbox (∀ (t) (→ (Box t) t)))
         (define (unbox b) (let*-values ([(eb v) (take b)]) (debox eb) v))
         (: make-nested (→ Boolean (⊕ (⊕ i32 1) i32)))
         (define (make-nested flag)
           (if flag
               (values-at 0 (values-at 0 7))
               (values-at 0 (values-at 1))))
         (: read-nested (→ (⊕ (⊕ i32 1) i32) i32))
         (define (read-nested s)
           (match/values-at s
             [(0 inner)
              (match/values-at inner
                [(0 x) x]
                [(1) 99])]
             [(1 y) y]))
         (: move-linear (→ (⊕ (Box i32) i32) i32))
         (define (move-linear s)
           (let ([forwarded s])
             (match/values-at forwarded
               [(0 b) (unbox b)]
               [(1 n) n])))
         (: one-ary (→ i32))
         (define (one-ary)
           (match/values-at (ann (values-at 0 41) i32)
             [(0 n) (i32+ n 1)])))))
    (check-regexp-match #rx"br_table" wat)
    (check-regexp-match #rx"export \"one-ary\"" wat))

  (test-case "Live/Dead branch merging supports one Dead arm + one Live arm (including multi-value) and all Dead arms"
    (define wat
      (compile-datums
       '((: one-dead (→ i32 (Box i32) (⊕ 0 i32) (⊗ i32 i32)))
         (define (one-dead flag b s)
           (match/values-at s
             [(0 z) (absurd z)]
             [(1 x)
              (let*-values ([(eb v) (take b)])
                (debox eb)
                (values x (i32+ v flag)))]))
         (: all-dead (→ Boolean (Box i32) 0 (⊗ i32 i32)))
         (define (all-dead flag b z)
           (if flag (absurd z) (match/values-at z)))
         (: side-effect-before-dead (→ (EBox i32) 0 i32))
         (define (side-effect-before-dead eb z)
           (begin (debox eb) (absurd z))))))
    (check-regexp-match #rx"unreachable" wat)
    (check-regexp-match #rx"call [$]free-4" wat))

  (reject "0 is not 1: (match/values-at (values)) is rejected"
          #rx"match/values-at with 0 branches requires a scrutinee of type 0, got 1"
          '((: bad (→ i32))
            (define (bad) (match/values-at (values)))))
  (reject "absurd rejects (values)"
          #rx"match/values-at with 0 branches requires a scrutinee of type 0, got 1"
          '((: bad (→ i32))
            (define (bad) (absurd (values)))))
  (reject "0 has no constructor"
          #rx"cannot construct a value of uninhabited type 0"
          '((: bad (→ 0))
            (define (bad) (values-at 0))))
  (reject "Cannot inject 0 args into arm 0 of (⊕ 0 i32)"
          #rx"values-at 0: expected 1 payload value"
          '((: bad (→ (⊕ 0 i32)))
            (define (bad) (values-at 0))))
  (reject "Unannotated (values-at 0 7) does not degrade to (values 7)"
          #rx"values-at 0: cannot infer sum type"
          '((: bad (→ i32))
            (define (bad) (let ([x (values-at 0 7)]) 0))))
  (reject "Duplicate linear consumption before Dead is still rejected"
          #rx"linear binding already consumed: eb"
          '((: bad (→ (EBox i32) 0 i32))
            (define (bad eb z) (begin (debox eb) (debox eb) (absurd z)))))
  (reject "Linear unboxed sum cannot be leaked"
          #rx"unused linear binding: s"
          '((: bad (→ (⊕ (Box i32) i32) i32))
            (define (bad s) 0)))
  (reject "Linear unboxed sum cannot be duplicated"
          #rx"linear binding already consumed: s"
          '((: bad (→ (⊕ (Box i32) i32) (⊗ (⊕ (Box i32) i32) (⊕ (Box i32) i32))))
            (define (bad s) (values s s))))
  (reject "match/values-at rejects missing tags"
          #rx"non-exhaustive match/values-at; missing tag[(]s[)]: 1"
          '((: bad (→ (⊕ i32 1) i32))
            (define (bad s) (match/values-at s [(0 x) x]))))
  (reject "match/values-at rejects duplicate tags"
          #rx"duplicate match/values-at tag: 0"
          '((: bad (→ (⊕ i32 1) i32))
            (define (bad s) (match/values-at s [(0 x) x] [(0 y) y] [(1) 0]))))
  (reject "match/values-at on 0 rejects non-empty branches"
          #rx"match/values-at on 0 requires 0 branches"
          '((: bad (→ 0 i32))
            (define (bad z) (match/values-at z [(0) 0]))))
  (for ([kw (in-list '(⊕ values-at match/values match/values-at absurd inst-at define-type))])
    (reject (format "~a is reserved as a function name" kw)
            #rx"reserved function name"
            `((: ,kw (→ i32)) (define (,kw) 0))))

  ;; --- Sol review regressions for Issue #14 Slice 1 ---

  (test-case "Dead operands propagate through strict parents and stop lowering trailing operands"
    (define wat
      (compile-datums
       '((: dead-values (→ Boolean 0 i32))
         (define (dead-values flag z)
           (if flag (values (absurd z) 1 2) 42))
         (: dead-call (→ Boolean 0 (⊗ i32 i32)))
         (define (dead-call flag z)
           (if flag (i32+ (absurd z) 1) (values 20 22)))
         (: dead-ann (→ Boolean 0 (⊗ i32 i32)))
         (define (dead-ann flag z)
           (if flag (ann (absurd z) i32) (values 20 22)))
         (: dead-variant (→ Boolean 0 (⊗ i32 i32)))
         (define (dead-variant flag z)
           (if flag (ann (values-at 0 (absurd z) 99) (⊕ (⊗ i32 i32) 1)) (values 20 22)))
         (: dead-if-test (→ Boolean 0 (⊗ i32 i32)))
         (define (dead-if-test flag z)
           (if flag (if (absurd z) 1 2) (values 20 22))))))
    (check-regexp-match #rx"unreachable" wat)
    (check-false (regexp-match? #rx"i32[.]const 99" wat)))

  (test-case "Unary sums normalize before splitting signature channels and variant injects into 0/1/multi channels"
    (check-equal? (normalize-signature #'(→ (⊕ 1))) '(→ (⊕ (⊗)) (⊕ (⊗))))
    (check-equal? (normalize-signature #'(→ (⊕ (⊗ i32 i32)))) '(→ (⊕ (⊗)) (⊕ (⊗ i32 i32))))
    (check-equal? (normalize-signature #'(→ (⊕ 1) i32)) '(→ (⊕ (⊗)) (⊕ (⊗ i32))))
    (check-equal? (normalize-signature #'(→ (⊕ (⊗ i32 i32)) i32)) '(→ (⊕ (⊗ i32 i32)) (⊕ (⊗ i32))))
    (check-not-exn
     (λ ()
       (compile-datums
        '((: unit-sig (→ (⊕ 1)))
          (define (unit-sig) (values))
          (: pair-sig (→ (⊕ (⊗ i32 i32))))
          (define (pair-sig) (values 20 22))
          (: in-unit (→ (⊕ 1) i32))
          (define (in-unit) 7)
          (: in-pair (→ (⊕ (⊗ i32 i32)) i32))
          (define (in-pair a b) (i32+ a b))
          (: inject-unit (→ 1))
          (define (inject-unit) (values-at 0))
          (: inject-scalar (→ i32))
          (define (inject-scalar) (values-at 0 42))
          (: inject-pair (→ (⊗ i32 i32)))
          (define (inject-pair) (values-at 0 20 22)))))))

  (test-case "Contextual expected type is retained across sibling branches and polymorphic calls"
    (check-not-exn
     (λ ()
       (compile-datums
        '((: nothing (∀ (t) (→ (⊕ t 1))))
          (define (nothing) (values-at 1))
          (: id (∀ (t) (→ t t)))
          (define (id x) x)
          (: choose-if (→ Boolean (⊕ i32 1)))
          (define (choose-if flag)
            (if flag (nothing) (values-at 0 (values-at 0 42))))
          (: choose-match-variant (→ (⊕ 1 1) (⊕ i32 1)))
          (define (choose-match-variant s)
            (match/values-at s
              [(0) (nothing)]
              [(1) (values-at 0 (values-at 0 42))]))
          (: choose-match (→ (Box Flag) (⊕ i32 1)))
          (define (choose-match f)
            (match/enum [eb f]
              [(yes) (debox eb) (nothing)]
              [(no) (debox eb) (values-at 0 (values-at 0 42))]))
          (enum Flag (yes) (no))
          (: poly-call (→ i32))
          (define (poly-call) (id (values-at 0 42))))))))

  (test-case "Explicit type evidence from dead arguments and unreachable let-values bindings work"
    (define wat
      (compile-datums
       '((: copy-id (∀ ([t : Copy]) (→ t t)))
         (define (copy-id x) x)
         (: unwrap-sum (→ (⊕ 0 i32) i32))
         (define (unwrap-sum s)
           (match/values-at s
             [(0 z) (copy-id (ann (absurd z) i32))]
             [(1 n) n]))
         (: dead-let (→ 0 i32))
         (define (dead-let z)
           (let ([x (absurd z)]) x))
         (: pair (→ i32 (⊗ i32 i32)))
         (define (pair x) (values x x))
         (: pick (→ (⊕ 0 i32) i32))
         (define (pick s)
           (match/values-at s
             [(0 z) (i32+ (pair (absurd z)) 1)]
             [(1 x) x]))
         (: unannotated-dead-copy (→ (⊕ 0 i32) i32))
         (define (unannotated-dead-copy s)
           (match/values-at s
             [(0 z) (copy-id (absurd z))]
             [(1 n) n]))
         (: probe (→ i32))
         (define (probe) (unwrap-sum (values-at 1 42))))))
    (check-regexp-match #rx"unreachable" wat)
    (check-false (regexp-match? #rx"call [$]f0" wat)))

  (reject "Explicit non-Copy annotation on dead argument still fails Copy kind check"
          #rx"copy-id: type parameter requires a Copy type, got [(]Box i32[)]"
          '((: copy-id (∀ ([t : Copy]) (→ t t)))
            (define (copy-id x) x)
            (: bad (→ (⊕ 0 i32) i32))
            (define (bad s)
              (match/values-at s
                [(0 z) (copy-id (ann (absurd z) (Box i32)))]
                [(1 n) n]))))

  ;; --- Slice 2a: Generalized Box/EBox & heap primitives for 1, ⊗, ⊕ ---

  (test-case "Heap layouts for 1, ⊗, ⊕, and rejection of 0"
    (check-equal? (type-layout '1) (layout 0 4 '()))
    (check-equal? (type-layout '(⊗ i32 i32)) (layout 8 4 '(0 4)))
    (check-equal? (type-layout '(⊕ 1 1)) (layout 4 4 '(0)))
    (check-equal? (type-layout '(⊕ 0 i32)) (layout 8 4 '(0 4)))
    (check-equal? (type-layout '(⊕ 1 (⊗ i32 i32) i32)) (layout 12 4 '(0 4 8)))
    (check-equal? (type-layout '(⊕ (⊕ i32 1) i32)) (layout 12 4 '(0 4 8)))
    (check-false (type-layout '0))
    (check-false (type-layout '(⊗ 0 i32))))

  (test-case "Box 1 / EBox 1 lowers as zero-allocation ZST (i32.const 1 + drop) with no allocator bucket"
    (define wat
      (compile-datums
       '((: unit-cycle (→ 1))
         (define (unit-cycle)
           (let* ([eb (ann (ebox) (EBox 1))]
                  [b (put eb)]
                  [b (peek b)]
                  [b (swap b)]
                  [eb (take b)])
             (debox eb))))))
    (check-regexp-match #rx"[(]i32[.]const 1[)]" wat)
    (check-regexp-match #rx"[(]drop[)]" wat)
    (check-false (regexp-match? #rx"[$]alloc-|[$]free-|[$]free-head-" wat)))

  (test-case "Box (⊗ ...) and Box (⊕ ...) support bidirectional put/swap, multi-word take, and copyable peek"
    (define wat
      (compile-datums
       '((: pair-ops (→ (⊗ i32 i32)))
         (define (pair-ops)
           (let*-values ([(eb) (ann (ebox) (EBox (⊗ i32 i32)))]
                         [(b) (put eb 10 20)]
                         [(b p1 p2) (peek b)]
                         [(b o1 o2) (swap b 30 40)]
                         [(eb n1 n2) (take b)])
             (debox eb)
             (values (i32+ p1 o1) (i32+ n1 n2))))
         (: sum-ops (→ i32))
         (define (sum-ops)
           (let*-values ([(eb) (ann (ebox) (EBox (⊕ 1 (⊗ i32 i32) i32)))]
                         [(b) (put eb (values-at 1 3 4))]
                         [(b s1) (peek b)]
                         [(b s2) (swap b (values-at 0))]
                         [(eb s3) (take b)])
             (debox eb)
             (i32+ (match/values-at s1 [(0) 0] [(1 a b) (i32+ a b)] [(2 x) x])
                (i32+ (match/values-at s2 [(0) 0] [(1 a b) (i32+ a b)] [(2 x) x])
                   (match/values-at s3 [(0) 100] [(1 a b) 0] [(2 x) x])))))
         (: inferred-box-sum (→ (Box (⊕ i32 1))))
         (define (inferred-box-sum)
           (put (ebox) (values-at 0 42)))
         (: inhabited-zero-arm (→ (Box (⊕ 0 i32)) i32))
         (define (inhabited-zero-arm b)
           (let*-values ([(eb s) (take b)])
             (debox eb)
             (match/values-at s
               [(0 z) (absurd z)]
               [(1 n) n]))))))
    (check-regexp-match #rx"[(]call [$]alloc-8[)]" wat)
    (check-regexp-match #rx"[(]call [$]alloc-12[)]" wat)
    (check-regexp-match #rx"i32[.]store offset=8" wat))

  (reject "Box 0 is rejected" #rx"Box and EBox cannot contain uninhabited type 0"
          '((: bad (→ (Box 0) i32)) (define (bad b) 0)))
  (reject "EBox 0 is rejected" #rx"Box and EBox cannot contain uninhabited type 0"
          '((: bad (→ (EBox 0) 1)) (define (bad eb) (debox eb))))
  (reject "Box (⊕) is rejected" #rx"Box and EBox cannot contain uninhabited type 0"
          '((: bad (→ (Box (⊕)) i32)) (define (bad b) 0)))
  (reject "Box (⊗ 0 i32) is rejected" #rx"Box and EBox cannot contain uninhabited type"
          '((: bad (→ (Box (⊗ 0 i32)) i32)) (define (bad b) 0)))

  (reject "peek rejects Box (⊗ (Box i32) i32)"
          #rx"peek: type parameter requires a Copy type, got [(]⊗ [(]Box i32[)] i32[)]"
          '((: bad (→ (Box (⊗ (Box i32) i32)) (Box (⊗ (Box i32) i32))))
            (define (bad b) (let-values ([(b2 x y) (peek b)]) b2))))
  (reject "peek rejects Box (⊕ (Box i32) i32)"
          #rx"peek: type parameter requires a Copy type, got [(]⊕ [(]Box i32[)] i32[)]"
          '((: bad (→ (Box (⊕ (Box i32) i32)) (Box (⊕ (Box i32) i32))))
            (define (bad b) (let-values ([(b2 s) (peek b)]) b2))))

  (reject "Polymorphic box : ∀(t) still rejects non-Word (⊕ i32 1)"
          #rx"box: type parameter requires a Word"
          '((: box (∀ (t) (→ t (Box t))))
            (define (box v) (put (ebox) v))
            (: bad (→ (⊕ i32 1) (Box (⊕ i32 1))))
            (define (bad x) (box x))))
  (for ([non-word (in-list '(1 (⊗ i32 i32) (⊕ i32 1)))])
    (reject (format "Polymorphic keep : ∀(t) rejects non-Word ~s under Box" non-word)
            #rx"keep: type parameter requires a Word"
            `((: keep (∀ (t) (→ (Box t) (Box t))))
              (define (keep b) b)
              (: bad (→ (Box ,non-word) (Box ,non-word)))
              (define (bad b) (keep b)))))

  (test-case "Deferred peek copyability on partially inferred aggregate elements"
    (check-not-exn
     (λ ()
       (compile-datums
        '((: none-box (∀ (t) (→ (Box (⊕ t 1)))))
          (define (none-box) (put (ebox) (values-at 1)))
          (: inspect (→ (⊗ (Box (⊕ i32 1)) (⊕ i32 1))))
          (define (inspect) (peek (none-box)))
          (: inspect-later (→ i32))
          (define (inspect-later)
            (let*-values ([(b s) (peek (none-box))]
                          [(eb _) (take b)])
              (debox eb)
              (match/values-at s
                [(0 n) (i32+ n 1)]
                [(1) 42]))))))))

  (reject "Deferred peek copyability still rejects aggregate element resolved to linear handle"
          #rx"peek: type parameter requires a Copy type"
          '((: none-box (∀ (t) (→ (Box (⊕ t 1)))))
            (define (none-box) (put (ebox) (values-at 1)))
            (: bad (→ (⊗ (Box (⊕ (Box i32) 1)) (⊕ (Box i32) 1))))
            (define (bad) (peek (none-box)))))

  (test-case "Contextual return layout refines partial put destination and dead put allocation"
    (check-not-exn
     (λ ()
       (compile-datums
        '((: empty (∀ (t) (→ (EBox (⊕ t 1)))))
          (define (empty) (ebox))
          (: wrap (→ (Box (⊕ i32 1))))
          (define (wrap) (put (empty) (values-at 0 (values-at 0 42))))))))
    (define dead-wat
      (compile-datums
       '((: dead-put (→ 0 (Box (⊗ i32 i32))))
         (define (dead-put z) (put (ebox) (absurd z) 17)))))
    (check-regexp-match #rx"\\(func \\$f0 \\(result i32\\) \\(call \\$alloc-8\\) \\(unreachable\\)\\)" dead-wat))

  (test-case "Sum with zero-factor product arm has consistent normalization and layout"
    (check-equal? (type-layout '(⊕ (⊗ 0 i32) i32)) (layout 8 4 '(0 4)))
    (define wat
      (compile-datums
       '((: drop-sum (→ (EBox (⊕ (⊗ 0 i32) i32)) 1))
         (define (drop-sum eb) (debox eb))
         (: roundtrip (→ i32))
         (define (roundtrip)
           (let*-values ([(b) (put (ann (ebox) (EBox (⊕ (⊗ 0 i32) i32))) (values-at 1 99))]
                         [(eb s) (take b)])
             (debox eb)
             (match/values-at s
               [(0 z _n) (absurd z)]
               [(1 n) n]))))))
    (check-regexp-match #rx"call \\$alloc-8" wat)
    (check-regexp-match #rx"call \\$free-8" wat))

  (test-case "Dead put layout fallback defers to live constraints regardless of branch order"
    (check-not-exn
     (λ ()
       (compile-datums
        '((: dead-first (→ (⊕ 0 i32) (Box (⊕ i32 1))))
          (define (dead-first s)
            (let ([eb (ebox)])
              (match/values-at s
                [(0 z) (put eb (absurd z))]
                [(1 n)
                 (let*-values ([(b) (put eb n)]
                               [(d n2) (take b)])
                   (debox d)
                   (put (ebox) (values-at 0 n2)))])))
          (: live-first (→ (⊕ 0 i32) (Box (⊕ i32 1))))
          (define (live-first s)
            (let ([eb (ebox)])
              (match/values-at s
                [(1 n)
                 (let*-values ([(b) (put eb n)]
                               [(d n2) (take b)])
                   (debox d)
                   (put (ebox) (values-at 0 n2)))]
                [(0 z) (put eb (absurd z))]))))))))

  (reject "Conflicting dead-put layout fallbacks (i32 before sum) require an explicit annotation"
          #rx"ebox: cannot infer the element type and its static layout"
          '((: f (→ (⊕ 0 0 i32) i32))
            (define (f s)
              (let ([eb (ebox)])
                (match/values-at s
                  [(0 z) (ann (put eb (absurd z)) (Box i32))]
                  [(1 z) (ann (put eb (absurd z)) (Box (⊕ 1 i32)))]
                  [(2 n) (debox eb) n])))))

  (reject "Conflicting dead-put layout fallbacks (sum before i32) require an explicit annotation"
          #rx"ebox: cannot infer the element type and its static layout"
          '((: f (→ (⊕ 0 0 i32) i32))
            (define (f s)
              (let ([eb (ebox)])
                (match/values-at s
                  [(1 z) (ann (put eb (absurd z)) (Box (⊕ 1 i32)))]
                  [(0 z) (ann (put eb (absurd z)) (Box i32))]
                  [(2 n) (debox eb) n])))))

  (test-case "Explicit ebox annotation resolves conflicting dead-put hints in both arm orders"
    (check-not-exn
     (λ ()
       (compile-datums
        '((: f1 (→ (⊕ 0 0 i32) i32))
          (define (f1 s)
            (let ([eb (ann (ebox) (EBox i32))])
              (match/values-at s
                [(0 z) (ann (put eb (absurd z)) (Box i32))]
                [(1 z) (ann (put eb (absurd z)) (Box (⊕ 1 i32)))]
                [(2 n) (debox eb) n])))
          (: f2 (→ (⊕ 0 0 i32) i32))
          (define (f2 s)
            (let ([eb (ann (ebox) (EBox i32))])
              (match/values-at s
                [(1 z) (ann (put eb (absurd z)) (Box (⊕ 1 i32)))]
                [(0 z) (ann (put eb (absurd z)) (Box i32))]
                [(2 n) (debox eb) n]))))))))

  ;; --- values-at/match/values-at, nested ∀ flattening, SOP signatures, inst-at, define-type ---

  (test-case "Nested ∀ schemes flatten into a single binder list and reject duplicate binders"
    (check-equal? (normalize-scheme #'(∀ (a) (∀ (b) (→ a b (⊗ a b)))))
                  '(∀ ([a : Type] [b : Type]) (→ (⊕ (⊗ a b)) (⊕ (⊗ a b)))))
    (check-equal? (normalize-scheme #'(∀ () (∀ ([a : Copy]) (∀ () (→ a a)))))
                  '(∀ ([a : Copy]) (→ (⊕ (⊗ a)) (⊕ (⊗ a)))))
    (check-exn #rx"duplicate type variable: a"
               (λ () (normalize-scheme #'(∀ (a) (∀ ([a : Copy]) (→ a a))))))
    (check-not-exn
     (λ ()
       (compile-datums
        '((: swap-pair (∀ (a) (∀ (b) (→ a b (⊗ b a)))))
          (define (swap-pair x y) (values y x))
          (: probe (→ (⊗ i32 i32)))
          (define (probe) (swap-pair 1 2)))))))

  (test-case "Unified SOP function signatures normalize 0, 1, ⊗, ⊕ without multi-arg distributivity"
    (check-equal? (normalize-signature #'(→ 0 i32))
                  '(→ (⊕) (⊕ (⊗ i32))))
    (check-equal? (normalize-signature #'(→ i32 0))
                  '(→ (⊕ (⊗ i32)) (⊕)))
    (check-equal? (normalize-signature #'(→ 1 1))
                  '(→ (⊕ (⊗)) (⊕ (⊗))))
    (check-equal? (normalize-signature #'(→ (⊕ i32 1) (⊕ 0 (⊗ i32 i32) (⊕ i32 1))))
                  '(→ (⊕ (⊗ i32) (⊗)) (⊕ (⊗ 0) (⊗ i32 i32) (⊗ (⊕ i32 1)))))
    (check-equal? (normalize-signature #'(→ (⊕ i32 1) i32 (⊕ i32 1)))
                  '(→ (⊕ (⊗ (⊕ i32 1) i32)) (⊕ (⊗ i32) (⊗))))
    ;; Idempotent on already-canonical SOP signatures
    (define sop-sig '(→ (⊕ (⊗ i32) (⊗)) (⊕ (⊗ 0) (⊗ i32 i32))))
    (check-equal? (normalize-signature (datum->syntax #f sop-sig)) sop-sig))

  (test-case "Positional inst-at works on user ∀, chained inst-at, heap primitives, and polymorphic enums"
    (define wat
      (compile-datums
       `(,aggregate-declaration
         (enum (a) List-Node (null) (cons a (Box (List-Node a))))
         (: id (∀ (t) (→ t t)))
         (define (id x) x)
         (: pair-flip (∀ (a) (∀ (b) (→ a b (⊗ b a)))))
         (define (pair-flip x y) (values y x))
         (: free-list (→ (Box (List-Node i32)) 1))
         (define (free-list xs)
           (match/enum [eb xs]
             [(null) (debox eb)]
             [(cons _h t) (debox eb) (free-list t)]))
         (: probe (→ i32))
         (define (probe)
           (let*-values ([(x) ((inst-at id 0 i32) 10)]
                         [(eb-agg) ((inst-at ebox 0 Aggregate))]
                         [() (debox eb-agg)]
                         [(eb-unit) ((inst-at ebox 0 1))]
                         [() (debox eb-unit)]
                         [(b-sum) ((inst-at put 0 (⊕ i32 1)) ((inst-at ebox 0 (⊕ i32 1))) (values-at 0 20))]
                         [(b-sum s1) ((inst-at peek 0 (⊕ i32 1)) b-sum)]
                         [(eb-sum s2) ((inst-at take 0 (⊕ i32 1)) b-sum)]
                         [() (debox eb-sum)]
                         [(b1 n1) ((inst-at pair-flip 0 i32) x (put (ebox) 30))]
                         [(n2 b2) ((inst-at (inst-at pair-flip 0 (Box i32)) 0 i32) b1 n1)]
                         [(eb2 v2) (take b2)]
                         [() (debox eb2)]
                         [(xs) ((inst-at null 0 i32))])
             (match/enum [eb xs]
               [(null) (debox eb)
                      (i32+ (i32+ n2 v2)
                         (i32+ (match/values-at s1 [(0 k) k] [(1) 0])
                            (match/values-at s2 [(0 k) k] [(1) 0])))]
               [(cons h t) (debox eb) (free-list t) h]))))))
    (check-regexp-match #rx"call \\$alloc-8" wat)
    (check-regexp-match #rx"call \\$alloc-12" wat))

  (reject "inst-at outside call-head position is rejected"
          #rx"inst-at is only allowed in call-head position"
          '((: id (∀ (t) (→ t t)))
            (define (id x) x)
            (: bad (→ i32))
            (define (bad) (let ([g (inst-at id 0 i32)]) 0))))
  (reject "inst-at rejects out-of-range index"
          #rx"inst-at: type parameter index 1 out of range for id"
          '((: id (∀ (t) (→ t t)))
            (define (id x) x)
            (: bad (→ i32))
            (define (bad) ((inst-at id 1 i32) 42))))
  (reject "inst-at rejects monomorphic function"
          #rx"inst-at: i32[+] has no remaining type parameters"
          '((: bad (→ i32))
            (define (bad) ((inst-at i32+ 0 i32) 1 2))))
  (reject "inst-at rejects over-instantiation"
          #rx"inst-at: id has no remaining type parameters"
          '((: id (∀ (t) (→ t t)))
            (define (id x) x)
            (: bad (→ i32))
            (define (bad) ((inst-at (inst-at id 0 i32) 0 i32) 42))))
  (reject "inst-at enforces Copy kind on user polymorphic functions"
          #rx"dup: type parameter requires a Copy type"
          (append copy-operations
                  '((: bad (→ (Box i32) (⊗ (Box i32) (Box i32))))
                    (define (bad b) ((inst-at dup 0 (Box i32)) b)))))
  (reject "inst-at enforces Word on user ∀ functions"
          #rx"id: type parameter requires a Word"
          '((: id (∀ (t) (→ t t)))
            (define (id x) x)
            (: bad (→ (⊕ i32 1) (⊕ i32 1)))
            (define (bad x) ((inst-at id 0 (⊕ i32 1)) x))))
  (reject "inst-at on peek enforces concrete copyability"
          #rx"peek: type parameter requires a Copy type"
          '((: bad (→ (Box (Box i32)) (⊗ (Box (Box i32)) (Box i32))))
            (define (bad b) ((inst-at peek 0 (Box i32)) b))))
  (reject "inst-at on ebox rejects uninhabited 0"
          #rx"ebox: expected an object with a static layout, got 0"
          '((: bad (→ 1))
            (define (bad) (debox ((inst-at ebox 0 0))))))

  (test-case "Parameterized define-type aliases work across :, ann, inst-at, and mutual enum references"
    (define wat
      (compile-datums
       '((define-type Int i32)
         (define-type Unit 1)
         (define-type (Option a) (⊕ a Unit))
         (define-type (Opt2 a) (Option (Option a)))
         (define-type (Listof a) (Box (List-Node a)))
         (enum (a) List-Node (null) (cons a (Listof a)))

         (: unwrap-opt (→ (Option Int) Int))
         (define (unwrap-opt o)
           (match/values-at o [(0 x) x] [(1) 0]))

         (: unwrap-opt2 (→ (Opt2 Int) Int))
         (define (unwrap-opt2 o)
           (match/values-at o
             [(0 inner) (unwrap-opt inner)]
             [(1) -1]))

         (: rev-onto (∀ (a) (→ (Listof a) (Listof a) (Listof a))))
         (define (rev-onto xs acc)
           (match/enum [eb xs]
             [(null) (debox eb) acc]
             [(cons h t) (rev-onto t (cons-put eb h acc))]))

         (: sum-list (→ (Listof Int) Int))
         (define (sum-list xs)
           (match/enum [eb xs]
             [(null) (debox eb) 0]
             [(cons h t) (debox eb) (i32+ h (sum-list t))]))

         (: probe (→ Int))
         (define (probe)
           (let* ([o (ann (values-at 0 (values-at 0 10)) (Opt2 Int))]
                  [xs (rev-onto (cons 1 (cons 2 ((inst-at null 0 Int)))) ((inst-at null 0 Int)))])
             (i32+ (unwrap-opt2 o) (sum-list xs)))))))
    (check-regexp-match #rx"export \"probe\"" wat))

  (reject "Direct define-type cycle is rejected"
          #rx"cyclic type alias: A"
          '((define-type A A)
            (: f (→ i32)) (define (f) 0)))
  (reject "Indirect define-type cycle is rejected"
          #rx"cyclic type alias"
          '((define-type A B)
            (define-type B A)
            (: f (→ i32)) (define (f) 0)))
  (reject "Parameterized define-type cycle without nominal break is rejected"
          #rx"cyclic type alias: Loop"
          '((define-type (Loop a) (Box (⊕ 1 (⊗ a (Loop a)))))
            (: f (→ i32)) (define (f) 0)))
  (reject "define-type arity mismatch is rejected"
          #rx"type alias Option expects 1 type argument"
          '((define-type (Option a) (⊕ a 1))
            (: f (→ (Option i32 i32) i32)) (define (f x) 0)))
  (reject "Nullary define-type with parentheses is rejected"
          #rx"write the nullary type alias Int without parentheses"
          '((define-type Int i32)
            (: f (→ (Int) i32)) (define (f x) x)))
  (reject "define-type cannot collide with nominal type"
          #rx"type alias conflicts with nominal type: Foo"
          '((define-type Foo i32)
            (enum Foo (foo))
            (: f (→ i32)) (define (f) 0)))
  (reject "define-type cannot collide with function name"
          #rx"function name conflicts with a type alias"
          '((define-type Foo i32)
            (: Foo (→ i32)) (define (Foo) 0)))

  ;; --- Sol review regressions (alias hygiene/validation) & finite type literals ---

  (test-case "Type aliases preserve definition-site nominal bindings under shadowing ∀ binders"
    (define wat
      (compile-datums
       '((struct point ([x : i32] [y : i32]) #:type-name Point)
         (define-type P Point)
         (: alloc (∀ (Point) (→ (EBox P))))
         (define (alloc) (ebox))
         (: probe (→ i32))
         (define (probe) (begin (debox ((inst-at alloc 0 i32))) 42)))))
    (check-regexp-match #rx"call [$]alloc-8" wat)
    (check-regexp-match #rx"call [$]free-8" wat)
    (check-false (regexp-match? #rx"[$]alloc-4" wat)))

  (reject "Type alias parameters cannot capture free nominal names from another alias body"
          #rx"id return: expected [(]Box i32[)], got [(]Box Point[)]"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (define-type P Point)
            (define-type (A Point) P)
            (: id (→ (Box (A i32)) (Box i32)))
            (define (id b) b)))

  (reject "define-type rejects non-identifier parameters after the first parameter"
          #rx"expected [(]define-type Name Body[)]"
          '((define-type (Bad a 3) a)
            (: probe (→ (Bad i32 i32)))
            (define (probe) 42)))

  (reject "define-type validates unused type arguments in caller scope"
          #rx"expected i32"
          '((define-type (Ignore t) i32)
            (: probe (→ (Ignore UnknownType)))
            (define (probe) 42)))

  (test-case "Finite type literals are the canonical form of (⊕ 1 ... 1) across signatures, aliases, inst-at, and heap"
    (check-equal? (normalize-stack-type #'3) 3)
    (check-equal? (normalize-stack-type #'(⊕ 1 1 1)) 3)
    (check-equal? (normalize-stack-type #'2) 2)
    (check-equal? (normalize-stack-type #'(⊕ 1 1)) 2)
    (check-equal? (normalize-stack-type #'1) 1)
    (check-equal? (normalize-stack-type #'0) 0)
    (check-equal? (normalize-stack-type #'1000000) 1000000)
    (check-equal? (normalize-signature #'(→ 3 i32)) '(→ 3 (⊕ (⊗ i32))))
    (check-equal? (normalize-signature #'(→ 3 i32))
                  (normalize-signature #'(→ (⊕ 1 1 1) i32)))
    (check-equal? (type-slots 3) 1)
    (check-equal? (type-slots 1000000) 1)
    (check-equal? (type-layout 3) (layout 4 4 '(0)))
    (check-equal? (type-layout 1000000) (layout 4 4 '(0)))
    (check-true (copyable-type? 3))
    (check-false (word-type? 3))
    (check-not-exn
     (λ ()
       (compile-datums
        '((: make-big (→ 1000000))
          (define (make-big) (values-at 999999))
          (: box-big (→ (Box 1000000)))
          (define (box-big) (put (ebox) (make-big)))))))
    (define wat
      (compile-datums
       '((define-type Tri 3)
         (: index (→ Tri i32))
         (define (index x)
           (match/values-at x
             [(0) 0]
             [(1) 1]
             [(2) 2]))
         (: box-tri (→ i32))
         (define (box-tri)
           (let*-values ([(eb) ((inst-at ebox 0 3))]
                         [(b) ((inst-at put 0 3) eb (values-at 2))]
                         [(b t1) (peek b)]
                         [(eb2 t2) (take b)])
             (debox eb2)
             (i32+ (index t1) (index t2)))))))
    (check-regexp-match #px"[(]func\\s+[$]f0\\s+[(]param [$]v0 i32[)]\\s+[(]result i32[)]" wat)
    (check-regexp-match #rx"call [$]alloc-4" wat))

  (reject "Finite type literal rejects out-of-range values-at tag"
          #rx"values-at tag 3 out of range for 3-arm sum"
          '((: bad (→ 3))
            (define (bad) (ann (values-at 3) 3))))

  (reject "match/values-at on finite type literal 3 requires all three arms"
          #rx"non-exhaustive match/values-at; missing tag[(]s[)]: 2"
          '((: bad (→ 3 i32))
            (define (bad x)
              (match/values-at x
                [(0) 0]
                [(1) 1]))))

  (reject "Negative integer literal in type position is rejected"
          #rx"expected i32"
          '((: bad (→ -1 i32))
            (define (bad x) 0)))

  (test-case "Finite type literal accepts 2^32 boundary (4294967296) with max tag 4294967295"
    (check-not-exn
     (λ ()
       (compile-datums
        '((: max-fin (→ 4294967296))
          (define (max-fin) (values-at 4294967295)))))))

  (reject "Finite type literal rejects values above 2^32 (4294967297)"
          #rx"finite type literal exceeds 32-bit tag limit"
          '((: impossible (→ 4294967297))
            (define (impossible) (values-at 4294967296))))

  ;; --- Issue #22 Stage 1: 0+ field stack-passable nominal structs ---

  (test-case "0-field structs have 0 stack slots, 0B ZST heap layout, and Bool=(⊕ False True) does not fold to 2"
    (define-values (nominals _ops _variants)
      (parse-nominals
       (list #' (struct false () #:type-name False)
             #' (struct true () #:type-name True)
             #' (struct nil () #:type-name Nil)
             #' (struct ascii ([code : i32]) #:type-name ASCII)
             #' (struct owner ([ptr : (Box i32)]) #:type-name Owner)
             #' (struct point ([x : i32] [y : i32]) #:type-name Point)
             #' (struct segment ([tag : Nil] [start : Point] [end : Point]) #:type-name Segment))))
    (define False (list (hash-ref nominals 'False)))
    (define True (list (hash-ref nominals 'True)))
    (define Nil (list (hash-ref nominals 'Nil)))
    (define ASCII (list (hash-ref nominals 'ASCII)))
    (define Owner (list (hash-ref nominals 'Owner)))
    (define Point (list (hash-ref nominals 'Point)))
    (define Segment (list (hash-ref nominals 'Segment)))
    (define Bool `(⊕ ,False ,True))

    ;; 0-field structs: 0 stack slots, 0-byte ZST heap layout, Copy, non-Word.
    (check-equal? (type-slots Nil) 0)
    (check-equal? (layout-size (type-layout Nil)) 0)
    (check-true (zero-slot-object? Nil))
    (check-true (copyable-type? Nil))
    (check-false (word-type? Nil))
    (check-true (stack-type? Nil))

    ;; Bool = (⊕ False True): 1 tag slot, Copy, non-Word, distinct from 2.
    (check-equal? (type-slots Bool) 1)
    (check-true (copyable-type? Bool))
    (check-false (word-type? Bool))
    (check-not-equal? Bool 2)

    ;; Conservative single-Word inheritance.
    (check-true (word-type? ASCII))
    (check-true (copyable-type? ASCII))
    (check-equal? (type-slots ASCII) 1)
    (check-false (scalar-type? ASCII))

    (check-true (word-type? Owner))
    (check-false (copyable-type? Owner))
    (check-equal? (type-slots Owner) 1)

    ;; Multi-field copyable struct: 2 slots, Copy, non-Word.
    (check-false (word-type? Point))
    (check-true (copyable-type? Point))
    (check-equal? (type-slots Point) 2)

    ;; Nested struct with 0-slot and 2-slot fields uses prefix-sum byte offsets.
    (check-equal? (type-slots Segment) 4)
    (check-equal? (layout-size (type-layout Segment)) 16)
    (check-equal? (struct-field-slot-offsets (list Nil Point Point))
                  '(() (0 4) (8 12))))

  (test-case "0-field structs and Bool=(⊕ False True) compile cleanly and stay distinct from 1 and 2"
    (define wat
      (compile-datums
       '((struct false () #:type-name False)
         (struct true () #:type-name True)
         (struct nil () #:type-name Nil)
         (define-type Bool (⊕ False True))
         (: bool->i32 (→ Bool i32))
         (define (bool->i32 b)
           (match/values-at b
             [(0 _f) 0]
             [(1 _t) 1]))
         (: box-nil-probe (→ i32))
         (define (box-nil-probe)
           (let*-values ([(b1) (nil-put (ebox))]
                         [(eb1 n1) (take b1)]
                         [(b2) (put eb1 n1)]
                         [(eb2) (nil-take b2)])
             (debox eb2)
             (bool->i32 (values-at 1 (true))))))))
    (check-regexp-match #rx"[(]i32[.]const 1[)]" wat)
    (check-regexp-match #rx"[(]drop[)]" wat)
    (check-false (regexp-match? #rx"[$]alloc-|[$]free-|[$]free-head-" wat)))

  (reject "0-field structs are nominally distinct from each other"
          #rx"bad return: expected True, got False"
          '((struct false () #:type-name False)
            (struct true () #:type-name True)
            (: bad (→ True))
            (define (bad) (false))))

  (reject "0-field struct Nil is distinct from unit 1"
          #rx"bad return: expected 0 value[(]s[)], got 1"
          '((struct nil () #:type-name Nil)
            (: bad (→ 1))
            (define (bad) (nil))))

  (reject "Bool=(⊕ False True) does not normalize to finite type 2"
          #rx"bad return: expected 2, got [(]⊕ False True[)]"
          '((struct false () #:type-name False)
            (struct true () #:type-name True)
            (define-type Bool (⊕ False True))
            (: bad (→ Bool 2))
            (define (bad b) b)))

  (reject "Finite type 2 cannot stand for Bool=(⊕ False True)"
          #rx"bad return: expected [(]⊕ False True[)], got 2"
          '((struct false () #:type-name False)
            (struct true () #:type-name True)
            (define-type Bool (⊕ False True))
            (: bad (→ 2 Bool))
            (define (bad x) x)))

  (test-case "Conservative single-Word inheritance: ASCII satisfies Copy/Word but is not exported as scalar i32"
    (define mod
      (compile-datums-wasm
       '((struct ascii ([code : i32]) #:type-name ASCII)
         (struct owner ([ptr : (Box i32)]) #:type-name Owner)
         (: keep-copy (∀ ([t : Copy]) (→ t (⊗ t t))))
         (define (keep-copy x) (values x x))
         (: keep-word (∀ (t) (→ t t)))
         (define (keep-word x) x)
         (: ascii-id (→ ASCII ASCII))
         (define (ascii-id a)
           (let-values ([(a1 a2) (keep-copy a)])
             (keep-word a1)))
         (: owner-id (→ Owner Owner))
         (define (owner-id o) (keep-word o))
         (: probe (→ i32))
         (define (probe)
           (let*-values ([(a) (ascii-id (ascii 65))]
                         [(code) (ascii->values a)]
                         [(o) (owner-id (owner (put (ebox) 7)))]
                         [(b) (owner->values o)]
                         [(eb v) (take b)])
             (debox eb)
             (i32+ code v))))))
    ;; Only probe (i32) is auto-exported; ascii-id and owner-id are not scalar i32 signatures.
    (check-equal? (map wasm-export-name (wasm-module-exports mod)) '("probe")))

  (reject "ASCII requires explicit ascii-unpack before scalar +"
          #rx"expected i32, got ASCII"
          '((struct ascii ([code : i32]) #:type-name ASCII)
            (: bad (→ ASCII i32))
            (define (bad a) (i32+ a 1))))

  (reject "Owner(Box i32) is strictly linear and rejected by Copy polymorphism"
          #rx"keep-copy: type parameter requires a Copy type, got Owner"
          '((struct owner ([ptr : (Box i32)]) #:type-name Owner)
            (: keep-copy (∀ ([t : Copy]) (→ t t)))
            (define (keep-copy x) x)
            (: bad (→ Owner Owner))
            (define (bad o) (keep-copy o))))

  (reject "Owner(Box i32) cannot be dropped"
          #rx"unused linear binding: o"
          '((struct owner ([ptr : (Box i32)]) #:type-name Owner)
            (: bad (→ Owner i32))
            (define (bad o) 0)))

  (reject "Owner(Box i32) cannot be duplicated"
          #rx"linear binding already consumed: o"
          '((struct owner ([ptr : (Box i32)]) #:type-name Owner)
            (: bad (→ Owner (⊗ Owner Owner)))
            (define (bad o) (values o o))))

  (reject "Finite type 2 remains non-Word (not equated with type-slots = 1)"
          #rx"keep-word: type parameter requires a Word, got 2"
          '((: keep-word (∀ (t) (→ t t)))
            (define (keep-word x) x)
            (: bad (→ 2 2))
            (define (bad x) (keep-word x))))

  (reject "0-field struct Nil remains non-Word"
          #rx"keep-word: type parameter requires a Word, got Nil"
          '((struct nil () #:type-name Nil)
            (: keep-word (∀ (t) (→ t t)))
            (define (keep-word x) x)
            (: bad (→ Nil Nil))
            (define (bad n) (keep-word n))))

  (reject "Direct inline struct self-cycle is rejected"
          #rx"cyclic inline struct layout: Loop"
          '((struct loop ([next : Loop]) #:type-name Loop)))

  (reject "Mutual inline struct cycle is rejected"
          #rx"cyclic inline struct layout"
          '((struct a ([b : B]) #:type-name A)
            (struct b ([a : A]) #:type-name B)))

  (reject "Inline struct cycle through a define-type alias is rejected"
          #rx"cyclic inline struct layout: Bad"
          '((define-type BadAlias Bad)
            (struct bad ([next : BadAlias]) #:type-name Bad)))

  (reject "Inline struct cycle through an unboxed sum arm is rejected"
          #rx"cyclic inline struct layout: Tree"
          '((struct tree ([child : (⊕ 1 Tree)]) #:type-name Tree)))

  (reject "Parameterized declaration-level inline recursion F(a) -> F(Box a) is rejected"
          #rx"cyclic inline struct layout: Nest"
          '((struct (a) nest ([next : (Nest (Box a))]) #:type-name Nest)))

  (reject "Struct field cannot have uninhabited type 0"
          #rx"struct field cannot have uninhabited type 0"
          '((struct dead ([x : 0]) #:type-name Dead)))

  (test-case "Boxed recursive list (define-type (Listof a) (Box (⊕ Nil (Cons a)))) typechecks cleanly"
    (check-not-exn
     (λ ()
       (compile-datums
        '((struct nil () #:type-name Nil)
          (struct (a) cons ([head : a] [tail : (Listof a)]) #:type-name Cons)
          (define-type (Listof a) (Box (⊕ Nil (Cons a))))
          (: mk-nil (∀ (a) (→ (Listof a))))
          (define (mk-nil)
            (put (ebox) (values-at 0 (nil))))
          (: mk-cons (∀ (a) (→ a (Listof a) (Listof a))))
          (define (mk-cons x xs)
            (put (ebox) (values-at 1 (cons x xs)))))))))

  ;; --- Sol review regressions for Issue #22 Stage 1 ---

  (reject "Later struct referencing an invalid inline cycle reports cycle without hanging"
          #rx"cyclic inline struct layout: Loop"
          '((struct loop ([x : Loop]) #:type-name Loop)
            (struct consumer ([x : Loop]) #:type-name Consumer)))

  (reject "Later struct referencing (Box Loop) of an invalid inline cycle reports cycle without hanging"
          #rx"cyclic inline struct layout: Loop"
          '((struct loop ([x : Loop]) #:type-name Loop)
            (struct consumer ([x : (Box Loop)]) #:type-name Consumer)))

  (test-case "Nominal kind checks are independent of declaration order and propagate binder kinds into wrappers"
    (check-not-exn
     (λ ()
       (compile-datums
        '((struct (t) envelope ([v : t]) #:type-name Envelope)
          (struct use ([v : (Envelope ASCII)]) #:type-name Use)
          (struct ascii ([n : i32]) #:type-name ASCII)
          (struct (a) wrap ([v : a]) #:type-name Wrap)
          (struct (a) double-wrap ([v : (Wrap (Wrap a))]) #:type-name DoubleWrap)
          (struct ([a : Copy]) cwrap ([v : a]) #:type-name CWrap)
          (struct ([a : Copy]) double-cwrap ([v : (CWrap (CWrap a))]) #:type-name DoubleCWrap)
          (: unwrap-use (→ Use i32))
          (define (unwrap-use u)
            (ascii->values (envelope->values (use->values u))))
          (: unwrap-dw (∀ (a) (→ (DoubleWrap a) a)))
          (define (unwrap-dw d)
            (wrap->values (wrap->values (double-wrap->values d))))
          (: copy-dcw (∀ ([a : Copy]) (→ (Box (DoubleCWrap a)) (⊗ (Box (DoubleCWrap a)) (CWrap (CWrap a))))))
          (define (copy-dcw b) (double-cwrap-v b))
          (: probe (→ i32))
          (define (probe)
            (i32+ (unwrap-use (use (envelope (ascii 20))))
               (unwrap-dw (double-wrap (wrap (wrap 22)))))))))))

  (reject "Nested wrapper over non-Copy binder still fails Copy kind bound"
          #rx"CWrap requires a Copy type argument, got [(]Wrap a[)]"
          '((struct (a) wrap ([v : a]) #:type-name Wrap)
            (struct ([a : Copy]) cwrap ([v : a]) #:type-name CWrap)
            (struct (a) bad-wrap ([v : (CWrap (Wrap a))]) #:type-name BadWrap)))

  (reject "Direct tensor field in struct is rejected"
          #rx"struct field must be a single-value type, got [(]⊗ i32 i32[)]"
          '((struct bundle ([components : (⊗ i32 i32)]) #:type-name Bundle)))

  (reject "Direct unit 1 field in struct is rejected"
          #rx"struct field must be a single-value type, got 1"
          '((struct marker ([u : 1]) #:type-name Marker)))

  (test-case "Unboxed sum fields containing 1 and ⊗ arms remain valid single-value struct fields"
    (check-not-exn
     (λ ()
       (compile-datums
        '((struct holder ([s : (⊕ 1 (⊗ i32 i32))]) #:type-name Holder)
          (: probe (→ i32))
          (define (probe)
            (match/values-at (holder->values (holder (values-at 1 19 23)))
              [(0) 0]
              [(1 a b) (i32+ a b)])))))))

  (reject "Struct field validates Box inhabitedness even inside an unused alias argument"
          #rx"Box and EBox cannot contain uninhabited type 0"
          '((define-type (Ignore t) i32)
            (struct sample ([x : (Ignore (Box 0))]))))

  (reject "Struct field validates nominal Copy kind bounds even inside an unused alias argument"
          #rx"CopyWrap requires a Copy type argument, got [(]Box i32[)]"
          '((define-type (Ignore t) i32)
            (struct ([a : Copy]) copy-wrap ([v : a]) #:type-name CopyWrap)
            (struct sample ([x : (Ignore (CopyWrap (Box i32)))]))))

  ;; --- Bare stack constructors, <ctor>->values, and nested irrefutable struct patterns ---

  (reject "Legacy <ctor>-pack name has been removed"
          #rx"unknown function: point-pack"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (: bad (→ Point))
            (define (bad) (point-pack 1 2))))

  (reject "Legacy <ctor>-unpack name has been removed"
          #rx"unknown function: point-unpack"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (: bad (→ Point (⊗ i32 i32)))
            (define (bad p) (point-unpack p))))

  (test-case "Nested irrefutable struct patterns work in multi-arm sums, 1-arm match/values-at, and hygienic macros"
    (check-not-exn
     (λ ()
       (compile-datums
        '((struct nil () #:type-name Nil)
          (struct point ([x : i32] [y : i32]) #:type-name Point)
          (struct segment ([tag : Nil] [start : Point] [end : Point]) #:type-name Segment)
          (struct owner ([ptr : (Box i32)]) #:type-name Owner)
          (define-syntax match-seg
            (syntax-rules ()
              [(_ seg-expr out-x body)
               (match/values-at seg-expr
                 [(0 (segment (nil) (point out-x y) (point z w)))
                  (i32+ body (i32+ y (i32+ z w)))])]))
          (: sum-seg (→ Segment i32))
          (define (sum-seg s)
            (let ([y 1000])
              (i32+ y (match-seg s x x))))
          (: unwrap-owner-sum (→ (⊕ Owner Nil) i32))
          (define (unwrap-owner-sum u)
            (match/values-at u
              [(0 (owner b))
               (let*-values ([(eb v) (take b)])
                 (debox eb)
                 v)]
              [(1 (nil)) 0])))))))

  (reject "Nested struct pattern rejects unknown constructor"
          #rx"match/values-at pattern bogus is not a declared struct constructor"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (: bad (→ Point i32))
            (define (bad p) (match/values-at p [(0 (bogus x y)) (i32+ x y)]))))

  (reject "Nested struct pattern rejects enum variant constructor"
          #rx"match/values-at pattern some is not a declared struct constructor"
          '((enum (a) Option (none) (some a))
            (: bad (→ (Box (Option i32)) i32))
            (define (bad o) (match/values-at o [(0 (some x)) x]))))

  (reject "Nested struct pattern rejects mismatched struct constructor"
          #rx"match/values-at pattern true: expected True, got False"
          '((struct false () #:type-name False)
            (struct true () #:type-name True)
            (define-type Bool (⊕ False True))
            (: bad (→ Bool i32))
            (define (bad b)
              (match/values-at b
                [(0 (true)) 0]
                [(1 (true)) 1]))))

  (reject "Nested struct pattern rejects non-struct scrutinee type"
          #rx"match/values-at pattern point: expected Point, got i32"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (: bad (→ i32 i32))
            (define (bad n) (match/values-at n [(0 (point x y)) (i32+ x y)]))))

  (reject "Nested struct pattern checks field arity"
          #rx"struct pattern point requires 2 field[(]s[)], got 1"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (: bad (→ Point i32))
            (define (bad p) (match/values-at p [(0 (point x)) x]))))

  (reject "Nested struct pattern rejects duplicate leaf binders across sub-patterns"
          #rx"duplicate binding: x"
          '((struct nil () #:type-name Nil)
            (struct point ([x : i32] [y : i32]) #:type-name Point)
            (struct segment ([tag : Nil] [start : Point] [end : Point]) #:type-name Segment)
            (: bad (→ Segment i32))
            (define (bad s)
              (match/values-at s [(0 (segment (nil) (point x y) (point x z))) x]))))

  (reject "Nested struct pattern rejects non-identifier leaf"
          #rx"expected a pattern identifier or [(]ctor pattern ...[)]"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (: bad (→ Point i32))
            (define (bad p) (match/values-at p [(0 (point 1 y)) y]))))

  (reject "Nested struct pattern enforces linear consumption of leaf binders"
          #rx"unused linear binding: b"
          '((struct owner ([ptr : (Box i32)]) #:type-name Owner)
            (: bad (→ Owner i32))
            (define (bad o) (match/values-at o [(0 (owner b)) 0]))))

  (reject "Nested struct pattern forbids duplicating a linear leaf binder"
          #rx"linear binding already consumed: b"
          '((struct owner ([ptr : (Box i32)]) #:type-name Owner)
            (: bad (→ Owner (⊗ (Box i32) (Box i32))))
            (define (bad o) (match/values-at o [(0 (owner b)) (values b b)]))))
  (test-case "Struct patterns contribute type constraints via unification regardless of arm order"
    (check-not-exn
     (λ ()
       (compile-datums
        '((struct cell ([n : i32]) #:type-name Cell)
          (struct (a) mark ([serial : i32]) #:type-name Mark)
          (struct (a) wrap ([val : a]) #:type-name Wrap)
          (: select (∀ (a) (→ (Mark a) (⊕ (Mark a) a))))
          (define (select m) (values-at 0 m))
          (: order-0-1 (→ i32))
          (define (order-0-1)
            (match/values-at (select (mark 42))
              [(0 m) (mark->values (ann m (Mark Cell)))]
              [(1 (cell n)) n]))
          (: order-1-0 (→ i32))
          (define (order-1-0)
            (match/values-at (select (mark 42))
              [(1 (cell n)) n]
              [(0 m) (mark->values (ann m (Mark Cell)))]))
          (: inferred-from-pattern (→ i32))
          (define (inferred-from-pattern)
            (match/values-at (select (mark 42))
              [(1 (cell n)) n]
              [(0 m) (mark->values m)]))
          (: nested-poly-pattern (→ i32))
          (define (nested-poly-pattern)
            (match/values-at (select (mark 7))
              [(1 (wrap (cell n))) n]
              [(0 m) (mark->values m)])))))))

  (reject "Struct pattern still rejects rigid type parameter"
          #rx"match/values-at pattern cell: expected Cell, got a"
          '((struct cell ([n : i32]) #:type-name Cell)
            (: bad (∀ (a) (→ a i32)))
            (define (bad x) (match/values-at x [(0 (cell n)) n]))))

  (reject "Polymorphic struct pattern checks constructor kind bounds on inferred arguments"
          #rx"cwrap: type parameter requires a Copy type, got [(]Box i32[)]"
          '((struct ([a : Copy]) cwrap ([v : a]) #:type-name CWrap)
            (struct (a) mark ([serial : i32]) #:type-name Mark)
            (: select (∀ (a) (→ (Mark a) (⊕ (Mark a) a))))
            (define (select m) (values-at 0 m))
            (: bad (→ i32))
            (define (bad)
              (match/values-at (select (mark 1))
                [(1 (cwrap b))
                 (let*-values ([(eb n) (take b)])
                   (debox eb)
                   n)]
                [(0 m) (mark->values m)]))))

  ;; --- Sequential match/values desugaring to match/values-at ---

  (test-case "match/values supports 0 arms, 1 arm with nested struct patterns, and multi-arm Bool/Listof"
    (check-not-exn
     (λ ()
       (compile-datums
        '((struct false () #:type-name False)
          (struct true () #:type-name True)
          (define-type Bool (⊕ False True))
          (struct nil () #:type-name Nil)
          (struct point ([x : i32] [y : i32]) #:type-name Point)
          (struct segment ([tag : Nil] [start : Point] [end : Point]) #:type-name Segment)
          (struct (a) cons ([head : a] [tail : (Listof a)]) #:type-name Cons)
          (define-type (Listof a) (Box (⊕ Nil (Cons a))))
          (: zero-elim (→ (⊕ 0 i32) i32))
          (define (zero-elim s)
            (match/values s
              [(z) (match/values z)]
              [(n) n]))
          (: bool->i32 (→ Bool i32))
          (define (bool->i32 b)
            (match/values b
              [((false)) 0]
              [((true)) 1]))
          (: seg-sum (→ Segment i32))
          (define (seg-sum seg)
            (match/values seg
              [((segment (nil) (point x y) (point z w)))
               (i32+ (i32+ x y) (i32+ z w))]))
          (: rev-onto (∀ (a) (→ (Listof a) (Listof a) (Listof a))))
          (define (rev-onto xs acc)
            (let-values ([(eb node) (take xs)])
              (match/values node
                [((nil)) (debox eb) acc]
                [((cons h t))
                 (rev-onto t (put eb (values-at 1 (cons h acc))))]))))))))

  (reject "match/values rejects explicit integer tags in arm patterns"
          #rx"expected a pattern identifier or [(]ctor pattern ...[)]"
          '((: bad (→ (⊕ i32 1) i32))
            (define (bad s)
              (match/values s
                [(0 x) x]
                [(1) 0]))))

  (reject "match/values-at still rejects untagged arms"
          #rx"match/values-at tag must be a non-negative integer literal"
          '((struct false () #:type-name False)
            (struct true () #:type-name True)
            (define-type Bool (⊕ False True))
            (: bad (→ Bool i32))
            (define (bad b)
              (match/values-at b
                [((false)) 0]
                [((true)) 1]))))

  (reject "match/values rejects non-exhaustive arms"
          #rx"non-exhaustive match/values: 2-arm sum [(]⊕ False True[)] requires 2 branch[(]es[)], got 1"
          '((struct false () #:type-name False)
            (struct true () #:type-name True)
            (define-type Bool (⊕ False True))
            (: bad (→ Bool i32))
            (define (bad b)
              (match/values b
                [((false)) 0]))))

  (reject "match/values rejects duplicate leaf binders across nested patterns"
          #rx"duplicate binding: x"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (struct seg2 ([a : Point] [b : Point]) #:type-name Seg2)
            (: bad (→ Seg2 i32))
            (define (bad s)
              (match/values s
                [((seg2 (point x y) (point x z))) x]))))

  (reject "match/values requires at least one body expression per branch"
          #rx"match/values branch requires at least one body expression"
          '((: bad (→ i32 i32))
            (define (bad n)
              (match/values n [(x)]))))

  ;; --- Single-value match (sugar over match/values) ---

  (test-case "match eliminates 0, 1-arm structs/scalars, n-arm sums, and unary-call scrutinees"
    (check-not-exn
     (λ ()
       (compile-datums
     '((struct false () #:type-name False)
       (struct true () #:type-name True)
       (define-type Bool (⊕ False True))
       (struct point ([x : i32] [y : i32]) #:type-name Point)
       (struct nil () #:type-name Nil)
       (struct (a) cons ([head : a] [tail : (Box (⊕ Nil (Cons a)))]) #:type-name Cons)
       (define-type (Listof a) (Box (⊕ Nil (Cons a))))

       (: from-zero (→ 0 i32))
       (define (from-zero z)
         (match z))

       (: inc-scalar (→ i32 i32))
       (define (inc-scalar n)
         (match n [x (i32+ x 1)]))

       (: sum-point (→ Point i32))
       (define (sum-point p)
         (match p
           [(point x y) (i32+ x y)]))

       (: make-bool (→ i32 Bool))
       (define (make-bool n)
         (if (i32!= n 0) (values-at 1 (true)) (values-at 0 (false))))

       (: bool->i32 (→ i32 i32))
       (define (bool->i32 n)
         (match (make-bool n)
           [(false) 0]
           [(true) 1]))

       (: rev-onto (∀ (a) (→ (Listof a) (Listof a) (Listof a))))
       (define (rev-onto xs acc)
         (let*-values ([(eb node) (take xs)])
           (match node
             [(nil) (debox eb) acc]
             [(cons h t)
              (rev-onto t (put eb (values-at 1 (cons h acc))))]))))))))

  (reject "match/enum is reserved as a variant name"
          #rx"reserved.*identifier"
          '((enum E (match/enum))))

  (reject "match rejects multi-value scrutinees"
          #rx"match/values-at tag 0 requires 2 field binding[(]s[)], got 1"
          '((: bad (→ i32))
            (define (bad)
              (match (values 1 2) [x x]))))

  (reject "match rejects empty () pattern"
          #rx"expected a pattern identifier or [(]ctor pattern ...[)]"
          '((: bad (→ 2 i32))
            (define (bad b)
              (match b [() 0] [() 1]))))

  (reject "match rejects duplicate leaf binders across nested struct patterns"
          #rx"duplicate binding: x"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (struct seg2 ([a : Point] [b : Point]) #:type-name Seg2)
            (: bad (→ Seg2 i32))
            (define (bad s)
              (match s
                [(seg2 (point x y) (point x z)) x]))))

  (reject "match requires at least one body expression per branch"
          #rx"bad syntax"
          '((: bad (→ i32 i32))
            (define (bad n)
              (match n [x]))))

  ;; --- match/box prelude macro (Box Struct and Box (⊕ ...) + val hygiene) ---

  (test-case "match/box destructures Box Struct and Box (⊕ ...) and stays hygienic around caller val"
    (check-not-exn
     (λ ()
       (compile-datums
        '((struct point ([x : i32] [y : i32]) #:type-name Point)
          (struct nil () #:type-name Nil)
          (struct (a) cons ([head : a] [tail : (Listof a)]) #:type-name Cons)
          (define-type (Listof a) (Box (⊕ Nil (Cons a))))

          (: sum-boxed-point (→ (Box Point) i32))
          (define (sum-boxed-point p)
            (let ([val 100])
              (match/box [eb p]
                [(point x y)
                 (debox eb)
                 (i32+ val (i32+ x y))])))

          (: val-binder-hygiene (→ (Box Point) i32))
          (define (val-binder-hygiene p)
            (match/box [val p]
              [(point x y)
               (debox val)
               (i32+ x y)]))

          (: val-field-hygiene (→ (Box Point) i32))
          (define (val-field-hygiene p)
            (match/box [eb p]
              [(point val y)
               (debox eb)
               (i32+ val y)]))

          (: rev-onto (∀ (a) (→ (Listof a) (Listof a) (Listof a))))
          (define (rev-onto xs acc)
            (match/box [eb xs]
              [(nil) (debox eb) acc]
              [(cons h t)
               (rev-onto t (put eb (values-at 1 (cons h acc))))])))))))

  (reject "match/box is reserved as a variant name"
          #rx"reserved.*identifier"
          '((enum E (match/box))))

  (reject "match/box rejects missing body expression"
          #rx"bad syntax"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (: bad (→ (Box Point) i32))
            (define (bad p)
              (match/box [eb p] [(point x y)]))))

  ;; --- match-let* and match-let*-values prelude macros ---

  (test-case "match-let* handles empty, sequential, nested struct, linear field, and multi-expression bodies"
    (check-not-exn
     (λ ()
       (compile-datums
        '((struct nil () #:type-name Nil)
          (struct point ([x : i32] [y : i32]) #:type-name Point)
          (struct segment ([tag : Nil] [start : Point] [end : Point]) #:type-name Segment)
          (struct owner ([ptr : (Box i32)]) #:type-name Owner)

          (: empty-clauses (→ i32))
          (define (empty-clauses)
            (match-let* ()
              (values)
              42))

          (: nested-and-sequential (→ Segment Owner i32))
          (define (nested-and-sequential seg own)
            (match-let* ([(segment (nil) (point x y) end) seg]
                         [(point ex ey) end]
                         [(owner b) own])
              (values)
              (let*-values ([(eb v) (take b)])
                (debox eb)
                (i32+ (i32+ x y) (i32+ (i32+ ex ey) v))))))))))

  (test-case "match-let*-values destructures multi-value take, 0-value clauses, and sequential dependencies"
    (check-not-exn
     (λ ()
       (compile-datums
        '((struct point ([x : i32] [y : i32]) #:type-name Point)
          (: box-point-sum (→ (Box Point) i32))
          (define (box-point-sum p)
            (match-let*-values ([(eb (point x y)) (take p)]
                                [() (debox eb)]
                                [(sum diff) (values (i32+ x y) (i32- y x))])
              (i32+ sum diff))))))))

  (reject "match-let* rejects refutable multi-arm ⊕ as non-exhaustive"
          #rx"non-exhaustive match/values: 2-arm sum [(]⊕ False True[)] requires 2 branch[(]es[)], got 1"
          '((struct false () #:type-name False)
            (struct true () #:type-name True)
            (define-type Bool (⊕ False True))
            (: bad (→ Bool i32))
            (define (bad b)
              (match-let* ([(false) b]) 0))))

  (reject "match-let*-values rejects refutable multi-arm ⊕ as non-exhaustive"
          #rx"non-exhaustive match/values: 2-arm sum [(]⊕ False True[)] requires 2 branch[(]es[)], got 1"
          '((struct false () #:type-name False)
            (struct true () #:type-name True)
            (define-type Bool (⊕ False True))
            (: bad (→ Bool i32))
            (define (bad b)
              (match-let*-values ([((false)) b]) 0))))

  (reject "match-let* rejects wrong struct constructor"
          #rx"match/values-at pattern other: expected Other, got Point"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (struct other ([a : i32] [b : i32]) #:type-name Other)
            (: bad (→ Point i32))
            (define (bad p)
              (match-let* ([(other a b) p]) (i32+ a b)))))

  (reject "match-let* rejects duplicate leaf binders within a pattern"
          #rx"duplicate binding: x"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (: bad (→ Point i32))
            (define (bad p)
              (match-let* ([(point x x) p]) x))))

  (reject "match-let*-values rejects duplicate leaf binders across pattern elements"
          #rx"duplicate binding: x"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (: bad (→ (Box Point) i32))
            (define (bad p)
              (match-let*-values ([(x (point x y)) (take p)])
                (debox x)
                y))))

  (reject "match-let* rejects missing body expression"
          #rx"bad syntax"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (: bad (→ Point i32))
            (define (bad p)
              (match-let* ([(point x y) p])))))

  (reject "match-let*-values rejects missing body expression"
          #rx"bad syntax"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (: bad (→ (Box Point) i32))
            (define (bad p)
              (match-let*-values ([(eb (point x y)) (take p)])))))

  (for ([kw (in-list '(match-let* match-let*-values))])
    (reject (format "~a is reserved as a function name" kw)
            #rx"reserved function name"
            `((: ,kw (→ i32)) (define (,kw) 0))))

  ;; --- Uninhabited arm omission & type-directed match/values ---

  (test-case "uninhabited-type? identifies 0, zero-factor products, and all-0 sums"
    (check-true (uninhabited-type? '0))
    (check-true (uninhabited-type? '(⊗ 0 i32)))
    (check-true (uninhabited-type? '(⊕ 0 0)))
    (check-true (uninhabited-type? '(⊕ 0 (⊗ 0 i32))))
    (check-false (uninhabited-type? '1))
    (check-false (uninhabited-type? 2))
    (check-false (uninhabited-type? 'i32))
    (check-false (uninhabited-type? '(⊕ 0 i32)))
    (check-false (uninhabited-type? (unknown)))
    (check-false (uninhabited-type? (rigid 'a 'Type))))

  (test-case "Sparse tag sums route omitted uninhabited arms directly to trap in br_table"
    (define wat
      (compile-datums
       '((define-type Sparse (⊕ 0 0 i32 0 0 (Box i32)))
         (: eval-at (→ Sparse i32))
         (define (eval-at s)
           (match/values-at s
             [(2 n) n]
             [(5 b)
              (match-let*-values ([(eb v) (take b)])
                (debox eb)
                v)]))
         (: eval-match (→ Sparse i32))
         (define (eval-match s)
           (match s
             [n n]
             [b
              (match-let*-values ([(eb v) (take b)])
                (debox eb)
                v)])))))
    ;; br_table should have 6 tag entries + default trap, routing tags 0, 1, 3, 4 straight to trap.
    (check-regexp-match #rx"br_table [$]trap[0-9]+ [$]trap[0-9]+ [$]arm[0-9]+ [$]trap[0-9]+ [$]trap[0-9]+ [$]arm[0-9]+ [$]trap[0-9]+" wat))

  (test-case "Result ok 0, zero-factor arms, and all-uninhabited sums work with match/values-at, match, and match-let*"
    (define wat
      (compile-datums
       '((define-type (Result ok err) (⊕ err ok))
         (: unwrap-at (→ (Result i32 0) i32))
         (define (unwrap-at r)
           (match/values-at r [(1 v) v]))
         (: unwrap-match (→ (Result i32 0) i32))
         (define (unwrap-match r)
           (match r [v v]))
         (: unwrap-match-let (→ (Result i32 0) i32))
         (define (unwrap-match-let r)
           (match-let* ([v r]) (i32+ v 1)))
         (: unwrap-generic-2arm (→ (Result i32 0) i32))
         (define (unwrap-generic-2arm r)
           (match r
             [e (absurd e)]
             [v v]))
         (: omit-zero-factor-at (→ (⊕ (⊗ 0 i32) i32) i32))
         (define (omit-zero-factor-at s)
           (match/values-at s [(1 n) n]))
         (: omit-zero-factor-match (→ (⊕ (⊗ 0 i32) i32) i32))
         (define (omit-zero-factor-match s)
           (match s [n n]))
         (: all-dead-at (→ (⊕ 0 0) (Box i32) i32))
         (define (all-dead-at s b)
           (match/values-at s))
         (: all-dead-match (→ (⊕ 0 0) (Box i32) i32))
         (define (all-dead-match s b)
           (match s)))))
    (check-regexp-match #rx"unreachable" wat))

  (reject "Omitting an inhabited arm in match/values-at still fails non-exhaustive check"
          #rx"non-exhaustive match/values-at; missing tag[(]s[)]: 5"
          '((define-type Sparse (⊕ 0 0 i32 0 0 (Box i32)))
            (: bad (→ Sparse i32))
            (define (bad s)
              (match/values-at s [(2 n) n]))))

  (reject "Wrong arm count in match/values on sparse sum (neither K nor N) is rejected clearly"
          #rx"match/values on 6-arm sum [(]⊕ 0 0 i32 0 0 [(]Box i32[)][)] requires 2 inhabited branch[(]es[)] [(]or all 6[)], got 3"
          '((define-type Sparse (⊕ 0 0 i32 0 0 (Box i32)))
            (: bad (→ Sparse i32))
            (define (bad s)
              (match s
                [a 0]
                [b 1]
                [c 2]))))

  ;; --- Zero-allocation ZST boxes ---

  (test-case "zero-slot-object? distinguishes ZSTs from non-ZSTs and multi-variant tag-only enums"
    (define-values (nominals _ops _variants)
      (parse-nominals
       (list #'(struct nil () #:type-name Nil)
             #'(struct pair-nil ([a : Nil] [b : Nil]) #:type-name PairNil)
             #'(struct point ([x : i32] [y : i32]) #:type-name Point)
             #'(enum Unit (unit))
             #'(enum Flag (yes) (no)))))
    (define Nil (list (hash-ref nominals 'Nil)))
    (define PairNil (list (hash-ref nominals 'PairNil)))
    (define Point (list (hash-ref nominals 'Point)))
    (define Unit (list (hash-ref nominals 'Unit)))
    (define Flag (list (hash-ref nominals 'Flag)))
    (check-true (zero-slot-object? '1))
    (check-true (zero-slot-object? Nil))
    (check-true (zero-slot-object? PairNil))
    (check-true (zero-slot-object? `(⊗ ,Nil ,Nil)))
    (check-true (zero-slot-object? Unit))
    (check-false (zero-slot-object? 'i32))
    (check-false (zero-slot-object? 2))
    (check-false (zero-slot-object? Point))
    (check-false (zero-slot-object? Flag))
    (check-false (zero-slot-object? '0))
    (check-false (zero-slot-object? `(⊕ ,Nil ,Nil))))

  (test-case "ZST boxes pass through ∀(t) as 1-Word linear handles with zero allocator buckets"
    (define wat
      (compile-datums
       '((struct nil () #:type-name Nil)
         (struct pair-nil ([a : Nil] [b : Nil]) #:type-name PairNil)
         (enum Unit (unit))
         (: id (∀ (t) (→ t t)))
         (define (id x) x)
         (: zst-poly-probe (→ i32))
         (define (zst-poly-probe)
           (let*-values ([(b1) (id (put (ann (ebox) (EBox 1))))]
                         [(eb1) (id (take b1))]
                         [() (debox eb1)]
                         [(bn) (id (put (ebox) (nil)))]
                         [(ebn _n) (take bn)]
                         [() (debox ebn)]
                         [(bp) (id (pair-nil-put (ebox) (nil) (nil)))]
                         [(bp _a) (pair-nil-a bp)]
                         [(bp) (pair-nil-set-b bp (nil))]
                         [(ebp _a2 _b2) (pair-nil-take bp)]
                         [() (debox ebp)]
                         [(bu) (id (unit))])
             (match/enum [ebu bu]
               [(unit) (debox ebu) 42]))))))
    (check-false (regexp-match? #rx"[$]alloc-|[$]free-|[$]free-head-" wat))
    (check-regexp-match #rx"[(]i32[.]const 1[)]" wat)
    (check-regexp-match #rx"[(]drop[)]" wat)
    (check-regexp-match #rx"export \"zst-poly-probe\"" wat))

  ;; --- Built-in Boolean, tightened if, cond, and 19 trap-free Wasm 32-bit primitives ---

  (test-case "Boolean is a 1-slot Word + Copy non-scalar type distinct from i32 and finite type 2"
    (check-equal? (normalize-stack-type #'Boolean) 'Boolean)
    (check-equal? (type-slots 'Boolean) 1)
    (check-true (word-type? 'Boolean))
    (check-true (copyable-type? 'Boolean))
    (check-true (stack-type? 'Boolean))
    (check-false (scalar-type? 'Boolean))
    (check-false (zero-slot-object? 'Boolean))
    (check-not-equal? 'Boolean 'i32)
    (check-not-equal? 'Boolean 2)

    (define mod
      (compile-datums-wasm
       '((struct flag ([active : Boolean] [code : i32]) #:type-name Flag)
         (: keep-word (∀ (t) (→ t t)))
         (define (keep-word x) x)
         (: dup-copy (∀ ([t : Copy]) (→ t (⊗ t t))))
         (define (dup-copy x) (values x x))
         (: bool-id (→ Boolean Boolean))
         (define (bool-id b)
           (let-values ([(b1 b2) (dup-copy b)])
             (if b1 (keep-word b2) #f)))
         (: bool-probe (→ i32))
         (define (bool-probe)
           (let*-values ([(bb) (put (ebox) (bool-id #t))]
                         [(bb p) (peek bb)]
                         [(eb v) (take bb)]
                         [() (debox eb)]
                         [(f) (flag p 40)]
                         [(act c) (flag->values f)])
             (cond
               [(if act v #f) (i32+ c 2)]
               [else 0]))))))
    ;; Only bool-probe (i32) is auto-exported; bool-id (Boolean -> Boolean) is not scalar-exported.
    (check-equal? (map wasm-export-name (wasm-module-exports mod)) '("bool-probe")))

  (test-case "All 19 trap-free Wasm 32-bit primitives typecheck and lower to expected Wasm instructions"
    (define wat
      (compile-datums
       '((: bool->i32 (→ Boolean i32))
         (define (bool->i32 b) (if b 1 0))
         (: prims-probe (→ i32 i32 i32))
         (define (prims-probe a b)
           (let* ([arith (i32+ (i32- (i32* a b) (i32and a b))
                               (i32xor (i32or a b) (i32shl a b)))]
                  [shifts (i32+ (s32shr a b) (u32shr a b))]
                  [cmps (i32+ (bool->i32 (i32= a b))
                              (i32+ (bool->i32 (i32!= a b))
                                    (i32+ (bool->i32 (s32< a b))
                                          (i32+ (bool->i32 (s32<= a b))
                                                (i32+ (bool->i32 (s32> a b))
                                                      (i32+ (bool->i32 (s32>= a b))
                                                            (i32+ (bool->i32 (u32< a b))
                                                                  (i32+ (bool->i32 (u32<= a b))
                                                                        (i32+ (bool->i32 (u32> a b))
                                                                              (bool->i32 (u32>= a b)))))))))))])
             (i32+ arith (i32+ shifts cmps)))))))
    (for ([op (in-list '("i32.add" "i32.sub" "i32.mul"
                         "i32.and" "i32.or" "i32.xor" "i32.shl"
                         "i32.shr_s" "i32.shr_u"
                         "i32.eq" "i32.ne"
                         "i32.lt_s" "i32.le_s" "i32.gt_s" "i32.ge_s"
                         "i32.lt_u" "i32.le_u" "i32.gt_u" "i32.ge_u"))])
      (check-regexp-match (regexp (regexp-quote op)) wat)))

  (reject "if rejects raw i32 condition"
          #rx"if condition: expected Boolean, got i32"
          '((: bad (→ i32 i32))
            (define (bad x) (if x 1 0))))

  (reject "cond rejects raw i32 test"
          #rx"if condition: expected Boolean, got i32"
          '((: bad (→ i32 i32))
            (define (bad x)
              (cond
                [x 1]
                [else 0]))))

  (reject "cond requires a final else clause"
          #rx"bad syntax"
          '((: bad (→ Boolean i32))
            (define (bad b)
              (cond
                [b 1]))))

  (reject "Boolean is distinct from i32 in arithmetic"
          #rx"expected i32, got Boolean"
          '((: bad (→ Boolean i32))
            (define (bad b) (i32+ b 1))))

  (reject "Boolean is distinct from finite type 2"
          #rx"bad return: expected 2, got Boolean"
          '((: bad (→ Boolean 2))
            (define (bad b) b)))

  (reject "Finite type 2 is distinct from Boolean"
          #rx"bad return: expected Boolean, got 2"
          '((: bad (→ 2 Boolean))
            (define (bad x) x)))

  (reject "Boolean is reserved as a type alias name"
          #rx"reserved type name: Boolean"
          '((define-type Boolean i32)))

  (reject "cond is reserved as a function name"
          #rx"reserved function name"
          '((: cond (→ i32))
            (define (cond) 0)))

  (reject "Legacy + primitive has been removed"
          #rx"unknown function: [+]"
          '((: bad (→ i32))
            (define (bad) (+ 1 2))))

  (reject "Legacy - primitive has been removed"
          #rx"unknown function: -"
          '((: bad (→ i32))
            (define (bad) (- 3 1))))

  (reject "Legacy < primitive has been removed"
          #rx"unknown function: <"
          '((: bad (→ Boolean))
            (define (bad) (< 1 2))))

  ;; --- Typed Racket–aligned arrows (→ / ->), built-in type aliases, and not/and/or ---

  (test-case "Typed Racket–aligned aliases normalize to canonical internal types and interoperate seamlessly"
    (check-equal? (normalize-stack-type #'Void) '1)
    (check-equal? (normalize-stack-type #'Nothing) '0)
    (check-equal? (normalize-stack-type #'(Values)) '1)
    (check-equal? (normalize-stack-type #'(Values i32)) 'i32)
    (check-equal? (normalize-stack-type #'(Values i32 Boolean)) '(⊗ i32 Boolean))
    (check-equal? (normalize-stack-type #'(U)) '0)
    (check-equal? (normalize-stack-type #'(⊎)) '0)
    (check-equal? (normalize-stack-type #'(U i32)) 'i32)
    (check-equal? (normalize-stack-type #'(⊎ i32)) 'i32)
    (check-equal? (normalize-stack-type #'(U 1 1)) 2)
    (check-equal? (normalize-stack-type #'(⊎ 1 1)) 2)
    (check-equal? (normalize-stack-type #'(U i32 i32)) '(⊕ i32 i32))
    (check-equal? (normalize-stack-type #'(⊎ i32 Boolean)) '(⊕ i32 Boolean))
    (check-equal? (normalize-stack-type #'(U (U i32 1) i32)) '(⊕ (⊕ i32 1) i32))
    (check-equal? (normalize-stack-type #'(Boxof i32)) '(Box i32))
    (check-equal? (normalize-stack-type #'(Empty-Boxof i32)) '(EBox i32))
    (check-equal? (normalize-scheme #'(All (t) (-> t (Boxof t))))
                  (normalize-scheme #'(∀ (t) (→ t (Box t)))))
    (check-equal? (normalize-signature #'(-> (Empty-Boxof Void) Void))
                  (normalize-signature #'(→ (EBox 1) 1)))
    (check-equal? (normalize-signature #'(-> (U Nothing i32) (Values i32 i32)))
                  (normalize-signature #'(→ (⊕ 0 i32) (⊗ i32 i32))))
    (check-equal? (normalize-signature #'(-> (⊎ Nothing i32) (Values i32 i32)))
                  (normalize-signature #'(→ (⊕ 0 i32) (⊗ i32 i32))))

    (define wat
      (compile-datums
       '((: mk-box (All (t) (-> t (Boxof t))))
         (define (mk-box x) (put (ebox) x))
         (: free-empty (All (t) (-> (Empty-Boxof t) Void)))
         (define (free-empty eb) (debox eb))
         (: unwrap (All (t) (-> (Box t) t)))
         (define (unwrap b)
           (match-let*-values ([(eb v) (take b)])
             (free-empty eb)
             v))
         (: unwrap-live (-> (U Nothing i32) i32))
         (define (unwrap-live s)
           (match s [n n]))
         (: tr-probe (-> (Values i32 i32)))
         (define (tr-probe)
           (let ([b (mk-box 42)])
             (values (unwrap b)
                     (unwrap-live (values-at 1 7))))))))
    (check-regexp-match #rx"export \"tr-probe\"" wat))

  (reject "Linear arrow ⊸ is reserved and rejected in v0.1 top-level signatures"
          #rx"expected [(]→ Arg ... Ret[)] or [(]-> Arg ... Ret[)]"
          '((: bad (⊸ i32 i32))
            (define (bad x) x)))

  (for ([bad-type-name (in-list '(Boxof Empty-Boxof Values U ⊎ Void Nothing All → -> ⊸))])
    (reject (format "~a is reserved as a type alias name" bad-type-name)
            #rx"reserved type name"
            `((define-type ,bad-type-name i32))))

  (for ([kw (in-list '(define-syntax-rule and or))])
    (reject (format "~a is reserved as a function name" kw)
            #rx"reserved function name"
            `((: ,kw (→ i32)) (define (,kw) 0))))

  (reject "not cannot be redefined as a user function"
          #rx"cannot redefine a primitive"
          '((: not (→ Boolean Boolean))
            (define (not b) b)))

  (test-case "not lowers to i32.eqz and singleton and/or lower via ann with no redundant if"
    (define wat
      (compile-datums
       '((: neg (→ Boolean Boolean))
         (define (neg b) (not b))
         (: id-and (→ Boolean Boolean))
         (define (id-and b) (and b))
         (: id-or (→ Boolean Boolean))
         (define (id-or b) (or b)))))
    (check-regexp-match #rx"[(]i32[.]eqz[)]" wat)
    (check-false (regexp-match? #rx"[(]if " wat)))

  (reject "not rejects non-Boolean argument"
          #rx"not argument 1: expected Boolean, got i32"
          '((: bad (→ i32 Boolean))
            (define (bad x) (not x))))

  (reject "and rejects non-Boolean operand"
          #rx"ann: expected Boolean, got i32"
          '((: bad (→ Boolean i32 Boolean))
            (define (bad b x) (and b x))))

  (reject "singleton and rejects non-Boolean scalar"
          #rx"ann: expected Boolean, got i32"
          '((: bad (→ i32))
            (define (bad) (and 42))))

  (reject "singleton or rejects non-Boolean scalar"
          #rx"ann: expected Boolean, got i32"
          '((: bad (→ i32))
            (define (bad) (or 43))))

  (reject "singleton and rejects multi-value operand"
          #rx"ann: expected 1 value[(]s[)], got 2"
          '((: bad (→ (Values i32 i32)))
            (define (bad) (and (values 7 9)))))

  (reject "singleton or rejects multi-value operand"
          #rx"ann: expected 1 value[(]s[)], got 2"
          '((: bad (→ (Values i32 i32)))
            (define (bad) (or (values 7 9)))))

  (reject "singleton and rejects linear handle"
          #rx"ann: expected Boolean, got [(]Box i32[)]"
          '((: bad (→ (Boxof i32)))
            (define (bad) (and (put (ebox) 19)))))

  (reject "singleton or rejects linear handle"
          #rx"ann: expected Boolean, got [(]Box i32[)]"
          '((: bad (→ (Boxof i32)))
            (define (bad) (or (put (ebox) 19)))))

  (reject "and rejects an outer linear handle consumed only in the short-circuited rhs"
          #rx"if branches consume different linear bindings"
          '((: consume-eb (→ (EBox i32) Boolean))
            (define (consume-eb eb) (debox eb) #t)
            (: bad (→ Boolean (EBox i32) Boolean))
            (define (bad flag eb) (and flag (consume-eb eb)))))

  (reject "or rejects an outer linear handle consumed only in the short-circuited rhs"
          #rx"if branches consume different linear bindings"
          '((: consume-eb (→ (EBox i32) Boolean))
            (define (consume-eb eb) (debox eb) #t)
            (: bad (→ Boolean (EBox i32) Boolean))
            (define (bad flag eb) (or flag (consume-eb eb)))))

)
