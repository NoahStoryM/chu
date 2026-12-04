#lang racket/base

(require racket/list racket/match "types.rkt")

(provide structure-declaration? parse-structures (struct-out structure-operation))

(struct structure-operation (scheme action layout offset) #:transparent)
(struct declaration (ctor head fields source))

(define (structure-declaration? source)
  (match (syntax-e source)
    [(cons head _) (eq? (syntax-e head) 'struct)]
    [_ #f]))

(define (declaration-name source)
  (unless (identifier? source)
    (raise-syntax-error 'chu "expected a structure identifier" source))
  (define name (syntax-e source))
  (when (reserved-name? name)
    (raise-syntax-error 'chu "reserved structure identifier" source))
  name)

(define (parse-header source)
  (define (invalid)
    (raise-syntax-error 'chu "expected (struct [parameters] name ([field : type] ...) [#:type-name TypeName])"
                        source))
  (define-values (bindings tail)
    (match (syntax->list source)
      [(cons _ (and tail (cons (? identifier?) _))) (values '() tail)]
      [(list* _ parameters rest) (values (normalize-binders parameters) rest)]
      [_ (invalid)]))
  (define-values (ctor raw-fields type-name)
    (match tail
      [(list ctor fields) (values ctor fields ctor)]
      [(list ctor fields (app syntax-e '#:type-name) type-name) (values ctor fields type-name)]
      [_ (invalid)]))
  (define fields (syntax->list raw-fields))
  (unless (pair? fields)
    (raise-syntax-error 'chu "expected a structure with at least one field" raw-fields))
  (define offsets (for/list ([index (in-range (length fields))]) (* 4 index)))
  (declaration (declaration-name ctor)
               (nominal (declaration-name type-name) bindings (layout (* 4 (length fields)) 4 offsets))
               fields source))

(define (parse-structures forms)
  (define declarations
    (for/list ([form (in-list forms)] #:when (structure-declaration? form))
      (parse-header form)))
  (define nominals
    (for/fold ([types (hasheq)]) ([decl (in-list declarations)])
      (define head (declaration-head decl))
      (define name (nominal-name head))
      (when (hash-has-key? types name)
        (raise-syntax-error 'chu (format "duplicate structure type: ~a" name) (declaration-source decl)))
      (hash-set types name head)))
  (define operations (make-hasheq))
  (for ([decl (in-list declarations)])
    (match-define (declaration ctor head raw-fields source) decl)
    (define bindings (nominal-bindings head))
    (define storage (nominal-layout head))
    (define fields
      (for/list ([field (in-list raw-fields)])
        (match (syntax->list field)
          [(list name (app syntax-e ':) type)
           (cons (declaration-name name) (normalize-type type bindings nominals))]
          [_ (raise-syntax-error 'chu "expected [field : type]" field)])))
    (define duplicate (check-duplicates (map car fields)))
    (when duplicate
      (raise-syntax-error 'chu (format "duplicate structure field: ~a" duplicate) source))
    (define field-types (map cdr fields))
    (define object (cons head (map car bindings)))
    (define box `(Box ,object))
    (define dest `(Dest ,object))
    (define (operation-name suffix)
      (string->symbol (format "~a-~a" ctor suffix)))
    (define (register! name action inputs outputs #:offset [offset #f] #:bindings [parameters bindings])
      (when (or (reserved-name? name) (hash-has-key? operations name))
        (raise-syntax-error 'chu (format "conflicting structure operation name: ~a" name) source))
      (define scheme `(∀ ,parameters (⊸ (⊗ ,@inputs) (⊗ ,@outputs))))
      (hash-set! operations name (structure-operation scheme action storage offset)))
    (register! ctor 'construct field-types (list box))
    (register! (operation-name "put") 'put (cons dest field-types) (list box))
    (register! (operation-name "take") 'take (list box) (cons dest field-types))
    (for ([field (in-list fields)] [offset (in-list (layout-offsets storage))])
      (define field-name (car field))
      (define type (cdr field))
      (register! (operation-name (format "swap-~a" field-name)) 'swap (list box type) (list box type)
                 #:offset offset)
      (when (symbol? type)
        (define parameters
          (for/list ([binding (in-list bindings)])
            (if (eq? (car binding) type) `(,type : Copy) binding)))
        (register! (operation-name field-name) 'read (list box) (list box type)
                   #:offset offset #:bindings parameters)
        (register! (operation-name (format "set-~a" field-name)) 'set (list box type) (list box)
                   #:offset offset #:bindings parameters))))
  (values nominals operations))
