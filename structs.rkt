#lang racket/base

(require racket/list racket/match "types.rkt")

(provide nominal-declaration? parse-nominals (struct-out nominal-operation)
         (struct-out variant) variant-ref variant-field-types variant-field-offsets)

(struct nominal-operation (scheme action layout offset tag field-index variant-name) #:transparent)
;; A struct or single-variant enum is a single alternative with no tag word.
(struct variant (name tag fields) #:transparent)
(struct declaration (ctor head members source))

(define (variant-ref variants name)
  (findf (λ (variant) (eq? (variant-name variant) name)) variants))

(define (variant-field-types object alternative)
  (define substitutions
    (for/hasheq ([binder (in-list (nominal-bindings (car object)))] [type (in-list (cdr object))])
      (values (car binder) type)))
  (map (λ (field) (substitute-type field substitutions)) (variant-fields alternative)))

(define (variant-field-offsets arity [tagged? #t])
  (if tagged?
      (for/list ([index (in-range 1 (add1 arity))]) (* 4 index))
      (for/list ([index (in-range arity)]) (* 4 index))))

(define (nominal-declaration? source)
  (match (syntax-e source)
    [(cons head _) (memq (syntax-e head) '(struct enum))]
    [_ #f]))

(define (declaration-name source)
  (unless (identifier? source)
    (raise-syntax-error 'chu "expected a nominal declaration identifier" source))
  (define name (syntax-e source))
  (when (reserved-name? name)
    (raise-syntax-error 'chu "reserved structure or enum identifier" source))
  name)

(define (parse-header source)
  (define form (syntax->list source))
  (define (invalid)
    (raise-syntax-error 'chu "expected a struct or enum declaration with a name"
                        source))
  (define-values (bindings tail)
    (match form
      [(cons _ (and tail (cons (? identifier?) _))) (values '() tail)]
      [(list* _ parameters rest) (values (normalize-binders parameters) rest)]
      [_ (invalid)]))
  (if (eq? (syntax-e (car form)) 'enum)
      (parse-enum-header source bindings tail)
      (parse-struct-header source bindings tail)))

(define (parse-enum-header source bindings tail)
  (match tail
    [(cons name raw-variants)
     (when (null? raw-variants)
       (raise-syntax-error 'chu "expected an enum with at least one variant" source))
     (define variants
       (for/list ([raw (in-list raw-variants)])
         (match (syntax->list raw)
           [(cons ctor fields) (cons (declaration-name ctor) fields)]
           [_ (raise-syntax-error 'chu "expected (variant Type ...)" raw)])))
     (define tagged? (>= (length variants) 2))
     (define arity (apply max (map (λ (v) (length (cdr v))) variants)))
     (define storage
       (if tagged?
           (layout (* 4 (add1 arity)) 4 (cons 0 (variant-field-offsets arity #t)))
           (layout (max 4 (* 4 arity)) 4 (variant-field-offsets arity #f))))
     (declaration #f (nominal (declaration-name name) bindings storage) variants source)]
    [_ (raise-syntax-error 'chu "expected (enum [parameters] Name (variant Type ...) ...)" source)]))

(define (parse-struct-header source bindings tail)
  (define-values (ctor raw-fields type-name)
    (match tail
      [(list ctor fields) (values ctor fields ctor)]
      [(list ctor fields (app syntax-e '#:type-name) type-name) (values ctor fields type-name)]
      [_ (raise-syntax-error 'chu "expected (struct [parameters] name ([field : type] ...) [#:type-name TypeName])"
                             source)]))
  (define fields (syntax->list raw-fields))
  (unless (pair? fields)
    (raise-syntax-error 'chu "expected a structure with at least one field" raw-fields))
  (define offsets (for/list ([index (in-range (length fields))]) (* 4 index)))
  (declaration (declaration-name ctor)
               (nominal (declaration-name type-name) bindings (layout (* 4 (length fields)) 4 offsets))
               fields source))

(define (parse-nominals forms [aliases (hasheq)])
  (define declarations
    (for/list ([form (in-list forms)] #:when (nominal-declaration? form))
      (parse-header form)))
  (define nominals
    (for/fold ([types (hasheq)]) ([decl (in-list declarations)])
      (define head (declaration-head decl))
      (define name (nominal-name head))
      (when (hash-has-key? types name)
        (raise-syntax-error 'chu (format "duplicate nominal type: ~a" name) (declaration-source decl)))
      (hash-set types name head)))
  (validate-type-aliases aliases nominals)
  (define operations (make-hasheq))
  (define match-variants (make-hasheq))
  (for ([decl (in-list declarations)])
    (match-define (declaration ctor head members source) decl)
    (define bindings (nominal-bindings head))
    (define storage (nominal-layout head))
    (define object (cons head (map car bindings)))
    (define box `(Box ,object))
    (define ebox `(EBox ,object))
    (define (register! name action inputs outputs #:offset [offset #f]
                       #:bindings [parameters bindings] #:tag [tag #f]
                       #:field-index [field-index #f] #:variant-name [variant-name #f])
      (when (or (reserved-name? name) (hash-has-key? operations name)
                (hash-has-key? aliases name)
                (and (hash-has-key? nominals name)
                     (not (and (eq? name ctor) (eq? (hash-ref nominals name) head)))))
        (raise-syntax-error 'chu (format "conflicting nominal operation name: ~a" name) source))
      (define scheme `(∀ ,parameters (⊸ (⊕ (⊗ ,@inputs)) (⊕ (⊗ ,@outputs)))))
      (hash-set! operations name
                 (nominal-operation scheme action storage offset tag field-index variant-name)))
    (define tagged? (>= (length members) 2))
    (define alternatives
      (if ctor
          (list (register-structure! decl box ebox nominals aliases register!))
          (for/list ([member (in-list members)] [index (in-naturals)])
            (define tag (and tagged? index))
            (define name (car member))
            (define fields (map (λ (field) (normalize-type field bindings nominals aliases)) (cdr member)))
            (register! name 'construct fields (list box) #:tag tag #:variant-name name)
            (register! (suffix-name name "put") 'put (cons ebox fields) (list box)
                       #:tag tag #:variant-name name)
            (variant name tag fields))))
    (hash-set! match-variants head alternatives))
  (values nominals operations match-variants))

(define (suffix-name name suffix)
  (string->symbol (format "~a-~a" name suffix)))

(define (register-structure! decl box ebox nominals aliases register!)
  (match-define (declaration ctor head raw-fields source) decl)
  (define bindings (nominal-bindings head))
  (define storage (nominal-layout head))
  (define fields
    (for/list ([field (in-list raw-fields)])
      (match (syntax->list field)
        [(list name (app syntax-e ':) type)
         (cons (declaration-name name) (normalize-type type bindings nominals aliases))]
        [_ (raise-syntax-error 'chu "expected [field : type]" field)])))
  (define duplicate (check-duplicates (map car fields)))
  (when duplicate
    (raise-syntax-error 'chu (format "duplicate structure field: ~a" duplicate) source))
  (define field-types (map cdr fields))
  (define (operation-name suffix) (suffix-name ctor suffix))
  (register! ctor 'construct field-types (list box) #:variant-name ctor)
  (register! (operation-name "put") 'put (cons ebox field-types) (list box) #:variant-name ctor)
  (register! (operation-name "take") 'take (list box) (cons ebox field-types))
  (for ([field (in-list fields)] [offset (in-list (layout-offsets storage))] [idx (in-naturals)])
    (define field-name (car field))
    (define type (cdr field))
    (register! (operation-name (format "swap-~a" field-name)) 'swap (list box type) (list box type)
               #:offset offset #:field-index idx)
    (when (symbol? type)
      (define parameters
        (for/list ([binding (in-list bindings)])
          (if (eq? (car binding) type) `(,type : Copy) binding)))
      (register! (operation-name field-name) 'read (list box) (list box type)
                 #:offset offset #:bindings parameters #:field-index idx)
      (register! (operation-name (format "set-~a" field-name)) 'set (list box type) (list box)
                 #:offset offset #:bindings parameters #:field-index idx)))
  (variant ctor #f field-types))
