#lang racket/base

(require racket/list
         racket/match
         "types.rkt"
         "structs.rkt")

(provide parse-module
         (struct-out program)
         (struct-out definition)
         (struct-out binding)
         (struct-out match-arm)
         (struct-out variant-arm)
         (struct-out expression))

(struct definition (name params scheme body source) #:transparent)
(struct binding (name source) #:transparent)
(struct expression (form source) #:transparent)

(struct program (definitions operations match-variants) #:transparent)
(struct match-arm (name binders body source) #:transparent)
(struct variant-arm (tag binders body source) #:transparent)

(define (parse-binders names source)
  (unless (andmap identifier? names)
    (raise-syntax-error 'chu "expected binding identifiers" source))
  (define symbols (map syntax-e names))
  (define duplicate (check-duplicates symbols))
  (when duplicate
    (raise-syntax-error 'chu (format "duplicate binding: ~a" duplicate) source))
  (map binding symbols names))

(define (extend-scope scope bindings)
  (for/fold ([scope scope]) ([binder (in-list bindings)])
    (hash-set scope (binding-name binder) binder)))

(define (parse-values-binding clause scope type-bindings nominals parse-body)
  (match (syntax->list clause)
    [`(,pattern ,rhs)
     (define names (syntax->list pattern))
     (unless names
       (raise-syntax-error 'chu "expected (id ...)" pattern))
     (define bindings (parse-binders names pattern))
     (expression `(let-values ,bindings ,(parse-expression rhs scope type-bindings nominals)
                              ,(parse-body (extend-scope scope bindings)))
                 clause)]
    [_ (raise-syntax-error 'chu "expected [(id ...) expression]" clause)]))

(define (parse-match-arm source ebox-binder scope type-bindings nominals)
  (match (syntax->list source)
    [(list pattern body)
     (match (syntax->list pattern)
       [(cons (? identifier? variant-name) fields)
        (define binders (parse-binders fields pattern))
        (when (memq (binding-name ebox-binder) (map binding-name binders))
          (raise-syntax-error 'chu (format "duplicate binding: ~a" (binding-name ebox-binder)) pattern))
        (match-arm (syntax-e variant-name) binders
                   (parse-expression body (extend-scope scope binders) type-bindings nominals) source)]
       [_ (raise-syntax-error 'chu "expected (variant field ...)" pattern)])]
    [_ (raise-syntax-error 'chu "expected [(variant field ...) body]" source)]))

(define (parse-variant-arm source scope type-bindings nominals)
  (match (syntax->list source)
    [(list pattern body)
     (match (syntax->list pattern)
       [(cons tag-stx fields)
        (define tag (syntax-e tag-stx))
        (unless (exact-nonnegative-integer? tag)
          (raise-syntax-error 'chu "match/variant tag must be a non-negative integer literal" tag-stx))
        (define binders (parse-binders fields pattern))
        (variant-arm tag binders
                     (parse-expression body (extend-scope scope binders) type-bindings nominals) source)]
       [_ (raise-syntax-error 'chu "expected (tag field ...)" pattern)])]
    [_ (raise-syntax-error 'chu "expected [(tag field ...) body]" source)]))

(define (parse-expression source scope type-bindings nominals)
  (define datum (syntax-e source))
  (define (subexpression sub) (parse-expression sub scope type-bindings nominals))
  (match (or (syntax->list source) datum)
    [(? exact-integer? n)
     (unless (<= (- (expt 2 31)) n (sub1 (expt 2 32)))
       (raise-syntax-error 'chu "integer literal out of i32 range" source))
     (expression `(const ,n) source)]
    [(? symbol? name)
     (define binder
       (hash-ref scope name
                 (λ () (raise-syntax-error 'chu "unbound variable" source))))
     (expression `(var ,binder) source)]
    [`(,head ,parts ...) #:when (eq? (syntax-e head) 'let-values)
     (match parts
       [(list (app syntax->list (list clause)) body)
        (parse-values-binding clause scope type-bindings nominals
                              (λ (body-scope) (parse-expression body body-scope type-bindings nominals)))]
       [_ (raise-syntax-error 'chu
                              "let-values requires exactly one binding and one body expression; use let*-values or begin for sequences"
                              source)])]
    [`(,head ,test ,yes ,no) #:when (eq? (syntax-e head) 'if)
     (expression `(if ,(subexpression test) ,(subexpression yes) ,(subexpression no))
                 source)]
    [`(,head ,parts ...) #:when (eq? (syntax-e head) 'match)
     (match parts
       [(cons (app syntax->list (list eb-id scrutinee)) arms)
        (define ebox-binder (car (parse-binders (list eb-id) (car parts))))
        (define match-scope (extend-scope scope (list ebox-binder)))
        (expression `(match ,ebox-binder ,(subexpression scrutinee)
                            ,(for/list ([arm (in-list arms)])
                               (parse-match-arm arm ebox-binder match-scope type-bindings nominals)))
                    source)]
       [_ (raise-syntax-error 'chu "expected (match [eb expr] [(variant field ...) body ...+] ...)"
                              source)])]
    [`(,head ,parts ...) #:when (eq? (syntax-e head) 'variant)
     (match parts
       [(list* (app syntax-e '#:tag) tag-stx args)
        (define tag (syntax-e tag-stx))
        (unless (exact-nonnegative-integer? tag)
          (raise-syntax-error 'chu "variant #:tag requires a non-negative integer literal" tag-stx))
        (expression `(variant ,tag ,(map subexpression args)) source)]
       [_ (raise-syntax-error 'chu "expected (variant #:tag k expr ...)" source)])]
    [`(,head ,parts ...) #:when (eq? (syntax-e head) 'match/variant)
     (match parts
       [(cons scrutinee arms)
        (expression `(match/variant ,(subexpression scrutinee)
                                    ,(for/list ([arm (in-list arms)])
                                       (parse-variant-arm arm scope type-bindings nominals)))
                    source)]
       [_ (raise-syntax-error 'chu "expected (match/variant expr [(tag field ...) body ...+] ...)"
                              source)])]
    [`(,head ,value ,type) #:when (eq? (syntax-e head) 'ann)
     (expression `(ann ,(subexpression value) ,(normalize-stack-type type type-bindings nominals))
                 source)]
    [`(,head ,args ...) #:when (eq? (syntax-e head) 'values)
     (expression `(values ,(map subexpression args)) source)]
    [`(,(? identifier? head) ,args ...)
     #:when (not (memq (syntax-e head) reserved-forms))
     (expression `(call ,(syntax-e head) ,(map subexpression args)) source)]
    [_ (raise-syntax-error 'chu "invalid expression" source)]))

(define (parse-module forms)
  (define-values (nominals operations match-variants) (parse-nominals forms))
  (define signatures (make-hasheq))
  (define names (make-hasheq))
  (define declarations '())
  (define pending
    (for/fold ([pending '()]) ([source (in-list forms)] #:unless (nominal-declaration? source))
      (match (syntax->list source)
        [`(,head ,(? identifier? name) ,type) #:when (eq? (syntax-e head) ':)
         (define symbol (syntax-e name))
         (when (hash-has-key? signatures symbol)
           (raise-syntax-error 'chu "duplicate function signature" name))
         (hash-set! signatures symbol (normalize-scheme type nominals))
         (set! declarations (cons name declarations))
         pending]
        [`(,head ,header ,body) #:when (eq? (syntax-e head) 'define)
         (match (syntax->list header)
           [`(,(? identifier? name) ,params ...)
            (define symbol (syntax-e name))
            (when (hash-has-key? names symbol)
              (raise-syntax-error 'chu "duplicate function definition" name))
            (when (memq symbol reserved-forms)
              (raise-syntax-error 'chu "reserved function name" name))
            (when (hash-has-key? operations symbol)
              (raise-syntax-error 'chu "function name conflicts with a nominal operation" name))
            (when (hash-has-key? nominals symbol)
              (raise-syntax-error 'chu "function name conflicts with a nominal type" name))
            (hash-set! names symbol #t)
            (cons (list name params body source) pending)]
           [_ (raise-syntax-error 'chu "expected (define (name arg ...) body)" source)])]
        [_ (raise-syntax-error 'chu "expected a function signature or definition" source)])))
  (for ([name (in-list (reverse declarations))])
    (unless (hash-has-key? names (syntax-e name))
      (raise-syntax-error 'chu "signature has no function definition" name)))
  (define definitions
    (for/list ([entry (in-list (reverse pending))])
      (match-define (list name params body source) entry)
      (define symbol (syntax-e name))
      (define scheme
        (hash-ref signatures symbol
                  (λ () (raise-syntax-error 'chu "function requires a signature" name))))
      (define bindings (parse-binders params source))
      (define-values (type-bindings arrow) (scheme-parts scheme))
      (define-values (inputs _) (signature-parts arrow))
      (unless (= (length bindings) (length inputs))
        (raise-syntax-error 'chu "parameter count does not match signature" source))
      (definition symbol bindings scheme
        (parse-expression body (extend-scope (hasheq) bindings) type-bindings nominals)
        source)))
  (program definitions operations match-variants))
