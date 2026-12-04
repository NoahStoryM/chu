#lang racket/base

(require racket/match
         rackunit
         "../ast.rkt"
         "../types.rkt"
         "../structs.rkt"
         "support.rkt")

(module+ test
  (define aggregate 'Aggregate)
  (define aggregate-declaration
    '(struct aggregate ([value : i32] [handle : (Box i32)]) #:type-name Aggregate))

  (test-case "Let, let*, and begin lower to the same WAT as explicit core bindings"
    (define (compile-body body)
      (compile-datums `((: example (⊸ i32)) (define (example) ,body))))
    (define examples
      '(((begin 1) 1)
        ((let* () 1) 1)
        ((begin (⊗) (⊗) 1) (let ([(⊗) (⊗)]) (let ([(⊗) (⊗)]) 1)))
        ((let* () (⊗) 1) (let ([(⊗) (⊗)]) 1))
        ((let* ([x 1]) x) (let ([x 1]) x))
        ((let* ([x 1]) (⊗) x) (let ([x 1]) (let ([(⊗) (⊗)]) x)))
        ((let* ([x 1] [y (+ x 2)] [x (+ x y)]) (⊗) (+ x y))
         (let ([x 1])
           (let ([y (+ x 2)])
             (let ([x (+ x y)])
               (let ([(⊗) (⊗)]) (+ x y))))))))
    (for ([example (in-list examples)])
      (match-define (list surface core) example)
      (check-equal? (compile-body surface) (compile-body core))))

  (test-case "Invalid sequencing forms are rejected by the parser"
    (for ([example (in-list
                    (list (list '(let ([x 1] [y 2]) (+ x y)) #rx"let requires exactly one")
                          (list '(let () 1) #rx"let requires exactly one")
                          (list '(let ([x 1]) (⊗) x) #rx"let requires exactly one")
                          (list '(let ([x 1])) #rx"let requires exactly one")
                          (list '(begin) #rx"begin requires at least one")
                          (list '(let* ([x 1])) #rx"let[*] requires.*at least one body")))])
      (match-define (list body message) example)
      (check-exn (λ (exn) (and (exn:fail:syntax? exn) (regexp-match? message (exn-message exn))))
                 (λ () (parse-module (list #'(: bad (⊸ i32)) #`(define (bad) #,body)))))))

  (test-case "Let* and begin are reserved function names"
    (for ([name (in-list '(let* begin))])
      (check-exn #rx"reserved function name"
                 (λ () (parse-module (list #`(: #,name (⊸ i32)) #`(define (#,name) 1)))))))

  (test-case "Surface signatures normalize to binary arrows over tensor bundles"
    (define forms
      '((: start (⊸ i32))
        (define (start) 1)
        (: pair (⊸ i32 i32 (⊗ i32 i32)))
        (define (pair x y) (⊗ x y))
        (: done (⊸ 1))
        (define (done) (⊗))))
    (check-equal? (map definition-scheme
                       (program-definitions (parse-module (map (λ (form) (datum->syntax #f form)) forms))))
                  '((∀ () (⊸ (⊗) (⊗ i32)))
                    (∀ () (⊸ (⊗ i32 i32) (⊗ i32 i32)))
                    (∀ () (⊸ (⊗) (⊗))))))

  (test-case "Scheme normalization expands shorthand and preserves canonical schemes"
    (define expected '(∀ ([t : Type] [u : Type]) (⊸ (⊗ (Dest t) u) (⊗ (Box t) u))))
    (check-equal? (normalize-scheme #'(∀ (t [u : Type]) (⊸ (Dest t) u (⊗ (Box t) u))))
                  expected)
    (check-equal? (normalize-scheme (datum->syntax #f expected)) expected)
    (check-equal? (normalize-scheme #'(⊸ i32 i32 i32))
                  '(∀ () (⊸ (⊗ i32 i32) (⊗ i32)))))

  (test-case "Scheme normalization rejects invalid declarations before instantiation"
    (for ([malformed (in-list (list #'(∀ (t [t : Type]) (⊸ (Dest t)))
                                    #'(∀ ([t : Unrestricted]) (⊸ (Dest t)))
                                    #'(∀ (t) (⊸ (Dest u)))
                                    #'(∀ (t) (⊸ (Dest t t)))))])
      (check-exn exn:fail:syntax? (λ () (normalize-scheme malformed)))))

  (test-case "Schemes preserve explicit kinds and default bare parameters to Type"
    (define scheme (normalize-scheme #'(∀ (a [b : Type] [c : Word] [d : Copy])
                                         (⊸ a b c d (⊗ a b c d)))))
    (define-values (bindings arrow) (scheme-parts scheme))
    (check-equal? bindings '([a : Type] [b : Type] [c : Word] [d : Copy]))
    (check-equal? arrow '(⊸ (⊗ a b c d) (⊗ a b c d)))
    (check-equal? (instantiate-signature scheme values)
                  '(⊸ (⊗ Type Type Word Copy) (⊗ Type Type Word Copy))))

  (test-case "Zero-input signatures accept 1, the empty tensor, or no inputs"
    (for ([source (in-list (list #'(⊸ 1 (Dest i32))
                                 #'(⊸ (⊗) (Dest i32))
                                 #'(⊸ (Dest i32))))])
      (check-equal? (normalize-signature source) '(⊸ (⊗) (⊗ (Dest i32))))))

  (test-case "Word representation and copyability are independent of pointee layout"
    (define-values (nominals _) (parse-structures (list (datum->syntax #f aggregate-declaration))))
    (define object (list (hash-ref nominals aggregate)))
    (check-true (copyable-type? 'i32))
    (for ([type (in-list (list `(Box ,object)
                               `(Dest ,object)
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
    (define-values (nominals _)
      (parse-structures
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
            '((: relay (⊸ (Box Left) (Box Left)))
              (define (relay x) x)
              (struct left ([next : (Dest Right)]) #:type-name Left)
              (struct right ([next : (Box Left)]) #:type-name Right))))))

  (test-case "Explicit structure kinds are preserved and sizes stay independent of type arguments"
    (define-values (types ops)
      (parse-structures (list #'(struct ([a : Copy] [b : Word]) tagged
                                  ([tag : a] [val : b] [salt : i32]) #:type-name Tagged))))
    (define-values (read-binders _) (scheme-parts (structure-operation-scheme (hash-ref ops 'tagged-val))))
    (define-values (ctor-binders _arrow) (scheme-parts (structure-operation-scheme (hash-ref ops 'tagged))))
    (check-equal? read-binders '([a : Copy] [b : Copy]))
    (check-equal? ctor-binders '([a : Copy] [b : Word]))
    (check-equal? (type-layout (cadr (normalize-type #'(Box (Tagged i32 (Box i32))) '() types)))
                  (layout 12 4 '(0 4 8))))

  (test-case "All type keywords are reserved as quantifier names"
    (for ([name (in-list '(i32 Box Dest Struct struct ⊗ ⊸ ∀ Type Word Copy))])
      (check-exn #rx"reserved type name"
                 (λ () (normalize-scheme #`(∀ (#,name) (⊸ i32)))))))

  (test-case "Direct signature instantiation checks the arrow and variable scope"
    (check-exn exn:fail:contract?
               (λ () (instantiate-signature '(∀ () (oops i32)) gensym)))
    (check-exn #rx"substitute-type: unbound type variable"
               (λ () (instantiate-signature '(∀ () (⊸ (⊗) (⊗ (Box t)))) gensym))))

  (test-case "Climb lowers to a single self-recursive Wasm function"
    (match-define `(module ,fields ...) (read (open-input-string (compile-datums climb-program))))
    (define functions (filter (λ (field) (eq? (car field) 'func)) fields))
    (check-equal? (map cadr functions) '($alloc-4 $free-4 $f0 $f1 $f2 $f3))
    (check-regexp-match #rx"[(]call [$]f2[)]" (format "~s" (list-ref functions 4))))

  (test-case "Aggregate handles pass through Word polymorphism and fit in a fixed slot"
    (define wat
      (compile-datums
       `(,aggregate-declaration
         (: identity (∀ (t) (⊸ t t)))
         (define (identity x) x)
         (: relay (⊸ (Box Aggregate) (Dest Aggregate)
                     (⊗ (Box Aggregate) (Dest Aggregate))))
         (define (relay b d)
           (let* ([(⊗ slot handle) (take (put (alloc) (identity d)))])
             (free slot)
             (⊗ (identity b) handle))))))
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
    (define scheme '(∀ ([a : Type] [b : Type]) (⊸ (⊗ (Box (Dest a)) b) (⊗ b (Box a)))))
    (match-define `(⊸ (⊗ (Box (Dest ,a)) ,b) (⊗ ,result-b (Box ,result-a)))
      (instantiate-signature scheme gensym))
    (check-eq? a result-a)
    (check-eq? b result-b)
    (check-not-eq? a b)
    (match-define `(⊸ (⊗ (Box (Dest ,next-a)) ,next-b) ,_)
      (instantiate-signature scheme gensym))
    (check-not-eq? a next-a)
    (check-not-eq? b next-b))

  (test-case "The empty scheme instantiates its monomorphic arrow without fresh variables"
    (define arrow '(⊸ (⊗ (Box i32)) (⊗ (Dest i32) i32)))
    (check-equal? (instantiate-signature `(∀ () ,arrow)
                                         (λ (_) (fail-check "expected no fresh variables")))
                  arrow))

  (test-case "Instantiation requires explicit binders in a signature scheme"
    (for ([noncanonical (in-list '((∀ (t) (⊸ (⊗) (⊗ (Dest t))))
                                    (⊸ (⊗ i32) (⊗ i32))))])
      (check-exn exn:fail:contract? (λ () (instantiate-signature noncanonical gensym)))))

  (test-case "Demo checks and emits scalar-only exports"
    (define wat (demo-wat))
    (check-regexp-match #rx"lifecycle" wat)
    (check-regexp-match #rx"[(]result i32 i32 i32[)]" wat)
    (check-regexp-match #rx"i32.lt_s" wat)
    (check-false (regexp-match? #rx"inc-box|put-abs|replace-inner|Box|Dest" wat)))

  (test-case "inc-box emits a single load and store, with no allocator call"
    (define wat
      (compile-datums
       '((: inc-box (⊸ (Box i32) (Box i32)))
         (define (inc-box b)
           (let ([(⊗ d v) (take b)]) (put d (+ v 1)))))))
    (define function (cadr (regexp-split #rx"[$]f0" wat)))
    (check-equal? (length (regexp-match* #rx"i32.load" function)) 1)
    (check-equal? (length (regexp-match* #rx"i32.store" function)) 1)
    (check-false (regexp-match? #rx"call" function)))

  (test-case "Allocate an explicitly annotated empty slot and free it"
    (define wat
      (compile-datums
       '((: demo (⊸ 1))
         (define (demo) (free (ann (alloc) (Dest (Box i32))))))))
    (check-regexp-match #rx"[$]alloc" wat)
    (check-regexp-match #rx"[$]free" wat))

  (test-case "Infer element types through sequential bindings and a later user call"
    (check-not-exn
     (λ ()
       (compile-datums
        '((: create (⊸ (Box i32)))
          (define (create) (let* ([d (alloc)] [x 42]) (put d x)))
          (: release (⊸ (Dest i32) (⊗)))
          (define (release d) (free d))
          (: main (⊸ i32))
          (define (main)
            (let* ([d (alloc)]
                   [(⊗) (release d)]
                   [(⊗ d n) (take (create))])
              (free d)
              (+ n n))))))))

  (test-case "Branch ownership is compared after the condition"
    (check-not-exn
     (λ ()
       (compile-datums
        '((: condition (⊸ (Dest i32) i32))
          (define (condition scratch) (let ([(⊗) (free scratch)]) -1))
          (: main (⊸ (Dest i32) (Dest i32) (⊗ i32 i32)))
          (define (main scratch d)
            (if (condition scratch)
                (begin (free d) (⊗ 1 2))
                (begin (free d) (⊗ 3 4)))))))))

  (test-case "The two arms may consume the same bindings in different orders"
    (check-not-exn
     (λ ()
       (compile-datums
        '((: dispose (⊸ i32 (Dest i32) (Dest i32) 1))
          (define (dispose flag a b)
            (if flag
                (let ([(⊗) (free a)]) (free b))
                (let ([(⊗) (free b)]) (free a)))))))))

  (define (reject label message forms)
    (test-case label
      (check-exn (λ (exn)
                   (and (exn:fail:syntax? exn)
                        (regexp-match? message (exn-message exn))))
                 (λ () (compile-datums forms)))))

  (for ([body (in-list '((begin (alloc) 1) (begin 42 1) (begin (⊗ 1 2) 3)))])
    (reject (format "Begin rejects the non-unit intermediate in ~s" body)
            #rx"let pattern: expected 0 value[(]s[)]"
            `((: bad (⊸ i32)) (define (bad) ,body))))
  (reject "Let* rejects a linear value in a non-final body position"
          #rx"let pattern: expected 0 value[(]s[)]"
          '((: box (∀ (t) (⊸ t (Box t))))
            (define (box v) (put (alloc) v))
            (: bad (⊸ i32))
            (define (bad) (let* ([b (box 1)]) b 42))))

  (define (reject-aggregate label message forms)
    (reject label message (cons aggregate-declaration forms)))
  (reject "Equal field layouts do not equate nominal types" #rx"expected [(]Box Two[)], got [(]Box One[)]"
          '((struct one ([x : i32]) #:type-name One)
            (struct two ([x : i32]) #:type-name Two)
            (: bad (⊸ (Box One) (Box Two)))
            (define (bad b) b)))
  (reject-aggregate "A zero-argument nominal type is written without parentheses" #rx"without parentheses"
                    '((: bad (⊸ (Box (Aggregate)) i32)) (define (bad b) 0)))
  (reject "A polymorphic nominal type requires the declared arity" #rx"Pair expects 2 type argument"
          '((struct (a b) pair ([fst : a] [snd : b]) #:type-name Pair)
            (: bad (⊸ (Box Pair) (Box Pair))) (define (bad b) b)))
  (reject "Nominal type application checks kind bounds" #rx"Tagged requires a Copy type argument"
          '((struct ([a : Copy] [b : Word]) tagged ([tag : a] [val : b]) #:type-name Tagged)
            (: bad (⊸ (Box (Tagged (Box i32) i32)) i32)) (define (bad b) 0)))
  (reject "Only the selected polymorphic field must be Copy for a read" #rx"pair-snd: type parameter requires a Copy type"
          '((struct (a b) pair ([fst : a] [snd : b]) #:type-name Pair)
            (: bad (⊸ (Box (Pair i32 (Box i32))) (⊗ (Box (Pair i32 (Box i32))) (Box i32))))
            (define (bad p) (pair-snd p))))
  (reject "Copy field overwrites cannot discard a linear payload" #rx"pair-set-snd: type parameter requires a Copy type"
          '((struct (a b) pair ([fst : a] [snd : b]) #:type-name Pair)
            (: bad (⊸ (Box (Pair i32 (Box i32))) (Box i32) (Box (Pair i32 (Box i32)))))
            (define (bad p b) (pair-set-snd p b))))
  (for ([name (in-list '(aggregate-handle aggregate-set-handle))])
    (reject-aggregate (format "Concrete linear fields have no ~a operation" name)
                      (regexp (format "unknown function: ~a" name))
                      `((: bad (⊸ (Box Aggregate) (Box Aggregate))) (define (bad b) (,name b)))))
  (reject-aggregate "An aggregate annotation cannot stand for a Word" #rx"expected a Word type"
                    '((: bad (⊸ i32)) (define (bad) (ann 1 Aggregate))))
  (reject "A structure needs at least one field" #rx"at least one field" '((struct empty ())))
  (reject "Structure names are nominal and unique" #rx"duplicate structure type: T"
          '((struct p ([x : i32]) #:type-name T) (struct q ([x : i32]) #:type-name T)))
  (reject "Field names are unique" #rx"duplicate structure field: x"
          '((struct p ([x : i32] [x : i32]))))
  (reject "Type parameter names are unique" #rx"duplicate type variable: t"
          '((struct (t t) p ([x : t]))))
  (for ([declaration (in-list '((struct alloc ([x : i32]))
                                (struct p ([x : i32]) #:type-name Box)
                                (struct p ([struct : i32]))))])
    (reject (format "Reject reserved structure identifier in ~s" declaration)
            #rx"reserved structure identifier" (list declaration)))
  (reject "Generated operations cannot collide with one another" #rx"conflicting structure operation name: p-set-x"
          '((struct p ([x : i32] [set-x : i32]))))
  (reject "A user definition cannot replace a generated operation" #rx"function name conflicts with a structure operation"
          '((: p-take (⊸ i32)) (define (p-take) 1) (struct p ([x : i32]))))
  (reject-aggregate "An aggregate cannot enter a parameter slot" #rx"expected a Word type"
          `((: bad (⊸ ,aggregate i32)) (define (bad x) 0)))
  (reject-aggregate "An aggregate cannot enter a result slot" #rx"expected a Word type"
          `((: bad (⊸ i32 (⊗ i32 ,aggregate))) (define (bad x) x)))
  (reject "A one-field structure still cannot occupy a Word slot" #rx"expected a Word type"
          '((struct single ([x : i32]))
            (: bad (⊸ single i32)) (define (bad x) 0)))
  (reject-aggregate "An aggregate cannot be a bare field" #rx"expected a Word type"
                    '((struct bad ([value : Aggregate]))))
  (reject "The anonymous structure spelling has been removed" #rx"declared structure type"
          '((: bad (⊸ (Box (Struct i32 i32)) i32)) (define (bad x) 0)))
  (reject-aggregate "An aggregate box handle cannot be duplicated" #rx"linear binding already consumed: b"
          `((: bad (⊸ (Box ,aggregate) (⊗ (Box ,aggregate) (Box ,aggregate))))
            (define (bad b) (⊗ b b))))
  (reject-aggregate "An aggregate destination handle cannot be dropped" #rx"unused linear binding: d"
          `((: bad (⊸ (Dest ,aggregate) 1)) (define (bad d) (⊗))))
  (reject-aggregate "A Word parameter cannot stand for an aggregate under a handle" #rx"keep: type parameter requires a Word"
          `((: keep (∀ (t) (⊸ (Box t) (Box t))))
            (define (keep b) b)
            (: bad (⊸ (Box ,aggregate) (Box ,aggregate)))
            (define (bad b) (keep b))))
  (reject-aggregate "Deferred instantiation errors follow source order" #rx"keep-first: type parameter requires a Word"
          `((: keep-first (∀ (t) (⊸ (Box t) (Box t))))
            (define (keep-first b) b)
            (: keep-second (∀ (t) (⊸ (Box t) (Box t))))
            (define (keep-second b) b)
            (: bad (⊸ (Box ,aggregate) (Box ,aggregate) (⊗ (Box ,aggregate) (Box ,aggregate))))
            (define (bad a b) (⊗ (keep-first a) (keep-second b)))))
  (test-case "Annotated and inferred aggregate allocation use the size-eight bucket"
    (define wat (compile-datums
                 `(,aggregate-declaration
                   (: reserve (⊸ (Dest Aggregate)))
                   (define (reserve) (alloc))
                   (: release (⊸ 1))
                   (define (release) (begin (free (reserve)) (free (ann (alloc) (Dest Aggregate))))))))
    (check-equal? (length (regexp-match* #rx"[(]call [$]alloc-8[)]" wat)) 2)
    (check-equal? (length (regexp-match* #rx"[(]call [$]free-8[)]" wat)) 2)
    (check-false (regexp-match? #rx"[$]free-head-4" wat)))
  (reject-aggregate "Put rejects an aggregate destination" #rx"put: requires.*4-byte fixed-slot layout"
          `((: bad (⊸ (Dest ,aggregate) (Box ,aggregate))) (define (bad d) (put d 0))))
  (reject-aggregate "Take rejects an aggregate box" #rx"take: requires.*4-byte fixed-slot layout"
          `((: bad (⊸ (Box ,aggregate) (Dest ,aggregate)))
            (define (bad b) (let ([(⊗ d payload) (take b)]) d))))
  (reject-aggregate "Swap rejects an aggregate box" #rx"swap: requires.*4-byte fixed-slot layout"
          `((: bad (⊸ (Box ,aggregate) (Box ,aggregate)))
            (define (bad b) (let ([(⊗ next payload) (swap b 0)]) next))))

  (reject "A polymorphic parameter must be consumed" #rx"unused linear binding: x"
          '((: bad (∀ (t) (⊸ t 1)))
            (define (bad x) (⊗))))
  (reject "A polymorphic parameter cannot be duplicated" #rx"linear binding already consumed: x"
          '((: bad (∀ (t) (⊸ t (⊗ t t))))
            (define (bad x) (⊗ x x))))
  (reject "An abstract type cannot be used in scalar arithmetic" #rx"expected i32, got t"
          '((: bad (∀ (t) (⊸ t i32)))
            (define (bad x) (+ x 1))))
  (reject "An abstract type cannot serve as a condition" #rx"if condition: expected i32, got t"
          '((: bad (∀ (t) (⊸ t i32)))
            (define (bad x) (if x 1 0))))
  (reject "An abstract payload cannot be copied out of a box" #rx"peek: type parameter requires a Copy type, got t"
          '((: bad (∀ (t) (⊸ (Box t) (⊗ (Box t) t))))
            (define (bad b) (peek b))))
  (reject "An abstract type cannot be treated as a destination" #rx"free argument 1: expected [(]Dest [?][)], got t"
          '((: bad (∀ (t) (⊸ t 1)))
            (define (bad x) (free x))))
  (reject "Distinct quantified parameters cannot be unified" #rx"bad return: expected b, got a"
          '((: bad (∀ (a b) (⊸ a b)))
            (define (bad x) x)))
  (reject "Type parameter scope ends with its function" #rx"bound type variable"
          '((: identity (∀ (t) (⊸ t t)))
            (define (identity x) x)
            (: bad (⊸ (Dest i32)))
            (define (bad) (ann (alloc) (Dest t)))))
  (reject "An allocation with a cyclic constraint has an infinite type" #rx"put argument 2: infinite type [(]occurs check failed"
          '((: bad (⊸ (Box i32)))
            (define (bad) (let ([d (alloc)]) (put d d)))))

  (reject "A Box cannot be freed" #rx"free argument 1: expected [(]Dest"
          '((: bad (⊸ (Box i32) 1))
            (define (bad b) (free b))))
  (reject "A Dest cannot be taken" #rx"take argument 1: expected [(]Box"
          '((: bad (⊸ (Dest i32) (⊗ (Dest i32) i32)))
            (define (bad d) (take d))))
  (reject "A Dest cannot be peeked" #rx"peek argument 1: expected [(]Box"
          '((: bad (⊸ (Dest i32) (⊗ (Box i32) i32)))
            (define (bad d) (peek d))))
  (reject "A nested box cannot be peeked" #rx"peek: type parameter requires a Copy type, got [(]Box i32[)]"
          '((: bad (⊸ (Box (Box i32)) (⊗ (Box i32) i32)))
            (define (bad b) (peek b))))
  (reject-aggregate "An aggregate payload cannot be peeked" #rx"peek: type parameter requires a Copy type, got Aggregate"
          `((: bad (⊸ (Box ,aggregate) (Box ,aggregate)))
            (define (bad b) (let ([(⊗ b payload) (peek b)]) b))))
  (reject "A Word binding cannot be duplicated" #rx"linear binding already consumed: x"
          '((: bad (∀ ([t : Word]) (⊸ t (⊗ t t))))
            (define (bad x) (⊗ x x))))
  (reject "A Word binding cannot be dropped" #rx"unused linear binding: x"
          '((: bad (∀ ([t : Word]) (⊸ t 1)))
            (define (bad x) (⊗))))
  (reject "A box stays linear even with a Copy payload" #rx"linear binding already consumed: b"
          '((: bad (∀ ([t : Copy]) (⊸ (Box t) (⊗ (Box t) (Box t)))))
            (define (bad b) (⊗ b b))))
  (reject "A Copy bound does not equate a rigid parameter with i32" #rx"bad return: expected i32, got t"
          '((: bad (∀ ([t : Copy]) (⊸ t i32)))
            (define (bad x) x)))

  (for ([payload (in-list (list '(Box i32) '(Dest i32) `(Box ,aggregate) 't 't))]
        [binders (in-list '(() () () ([t : Type]) ([t : Word])))])
    (for ([case (in-list
                 `((dup (⊸ ,payload (⊗ ,payload ,payload)) (x) (dup x))
                   (drop (⊸ ,payload 1) (x) (drop x))
                   (set-box (⊸ (Box ,payload) ,payload (Box ,payload)) (b x) (set-box b x))
                   (peek (⊸ (Box ,payload) (⊗ (Box ,payload) ,payload)) (b) (peek b))))])
      (match-define `(,callee ,arrow ,params ,body) case)
      (reject (format "~a rejects ~s with binders ~s" callee payload binders)
              (regexp (format "~a: type parameter requires a Copy type, got ~a"
                              callee (regexp-quote (format "~s" payload))))
              (cons aggregate-declaration (append copy-operations `((: bad (∀ ,binders ,arrow)) (define (bad ,@params) ,body)))))))
  (reject "A Box parameter cannot leak" #rx"unused linear binding: b"
          '((: bad (⊸ (Box i32) i32))
            (define (bad b) 0)))
  (reject "A Dest let binding cannot leak" #rx"unused linear binding: d"
          '((: bad (⊸ (Box i32) i32))
            (define (bad b) (let ([(⊗ d v) (take b)]) v))))
  (reject "The inner box returned by swap cannot leak" #rx"unused linear binding: old-inner"
          '((: bad (⊸ (Box (Box i32)) (Box i32) (Box (Box i32))))
            (define (bad outer new)
              (let ([(⊗ outer2 old-inner) (swap outer new)]) outer2))))
  (reject "A swap argument cannot alias a value consumed by an earlier argument"
          #rx"linear binding already consumed: b"
          '((: bad (⊸ (Box i32) (⊗ (Box (Box i32)) (Box i32))))
            (define (bad b) (swap (put (alloc) b) b))))
  (reject "A linear value cannot be returned twice" #rx"linear binding already consumed: b"
          '((: bad (⊸ (Box i32) (⊗ (Box i32) (Box i32))))
            (define (bad b) (⊗ b b))))
  (reject "Branches must consume the same bindings" #rx"then only: a; else only: b"
          '((: bad (⊸ i32 (Box i32) (Box i32) (Box i32)))
            (define (bad flag a b) (if flag a b))))
  (reject "A shadowed binding has its own identity" #rx"else only: d"
          '((: bad (⊸ i32 (Dest i32) 1))
            (define (bad flag d)
              (if flag (let ([d (ann (alloc) (Dest i32))]) (free d)) (free d)))))
  (reject "Branch results must have the same Chu types even after identical erasure"
          #rx"if branch result: expected [(]Box"
          '((: bad (⊸ i32 (Box i32) (Box i32)))
            (define (bad flag b)
              (if flag b (let ([(⊗ d v) (take b)]) d)))))
  (reject "A branch condition must produce i32" #rx"if condition: expected i32"
          '((: bad (⊸ (Box i32) i32))
            (define (bad b) (if b 1 0))))
  (reject "A tensor pattern must match the producer arity" #rx"let pattern: expected 1 value"
          '((: bad (⊸ (Box i32) i32))
            (define (bad b) (let ([v (take b)]) 0))))
  (reject "An alloc with unknown element layout needs ann" #rx"alloc: cannot infer the element type and its static layout"
          '((: bad (⊸ 1))
            (define (bad) (let ([d (alloc)]) (free d)))))
  (reject "Conflicting alloc constraints are rejected" #rx"put argument 2: expected [(]Box"
          '((: bad (⊸ (Box (Box i32))))
            (define (bad)
              (let* ([d (alloc)] [d (ann d (Dest (Box i32)))])
                (put d 3))))))
