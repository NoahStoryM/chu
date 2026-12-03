#lang racket/base

(require racket/list
         racket/match)

(provide parse-module
         (struct-out definition)
         (struct-out signature)
         (struct-out binding)
         (struct-out expression))

(struct definition (name params signature body source) #:transparent)
(struct signature (inputs outputs) #:transparent)
(struct binding (name source) #:transparent)
(struct expression (form source) #:transparent)

(define (parse-type datum source)
  (match datum
    ['i32 'i32]
    [`(,constructor ,element) #:when (memq constructor '(Box Dest))
     `(,constructor ,(parse-type element source))]
    [_ (raise-syntax-error 'chu "expected i32, (Box T), or (Dest T)" source)]))

(define (parse-signature source)
  (match (syntax->datum source)
    [`(⊸ ,parts ... ,output)
     (signature
      (map (lambda (part) (parse-type part source)) parts)
      (match output
        ['1 '()]
        [`(⊗ ,parts ...) (map (lambda (part) (parse-type part source)) parts)]
        [_ (list (parse-type output source))]))]
    [_ (raise-syntax-error 'chu "expected (⊸ Arg ... Ret)" source)]))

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

(define (parse-pattern source)
  (cond
    [(identifier? source) (parse-binders (list source) source)]
    [else
     (match (syntax->list source)
       [`(,head ,names ...) #:when (eq? (syntax-e head) '⊗)
        (parse-binders names source)]
       [_ (raise-syntax-error 'chu "expected an identifier or (⊗ id ...)" source)])]))

(define (parse-let clauses body scope source)
  (match clauses
    ['() (parse-expression body scope)]
    [(cons clause rest)
     (match (syntax->list clause)
       [`(,pattern ,rhs)
        (define bindings (parse-pattern pattern))
        (expression
         `(let ,bindings ,(parse-expression rhs scope)
            ,(parse-let rest body (extend-scope scope bindings) source))
         clause)]
       [_ (raise-syntax-error 'chu "expected [pattern expression]" source clause)])]))

(define (parse-expression source scope)
  (define datum (syntax-e source))
  (define (subexpression sub) (parse-expression sub scope))
  (match (or (syntax->list source) datum)
    [(? exact-integer? n)
     (unless (<= (- (expt 2 31)) n (sub1 (expt 2 32)))
       (raise-syntax-error 'chu "integer literal out of i32 range" source))
     (expression `(const ,n) source)]
    [(? symbol? name)
     (define binder
       (hash-ref scope name
                 (lambda () (raise-syntax-error 'chu "unbound variable" source))))
     (expression `(var ,binder) source)]
    [`(,head ,clauses ,body) #:when (eq? (syntax-e head) 'let)
     (define bindings (syntax->list clauses))
     (unless bindings (raise-syntax-error 'chu "expected a list of let bindings" clauses))
     (parse-let bindings body scope source)]
    [`(,head ,test ,yes ,no) #:when (eq? (syntax-e head) 'if)
     (expression `(if ,(subexpression test) ,(subexpression yes) ,(subexpression no))
                 source)]
    [`(,head ,value ,type) #:when (eq? (syntax-e head) 'ann)
     (expression `(ann ,(subexpression value) ,(parse-type (syntax->datum type) type))
                 source)]
    [`(,head ,args ...) #:when (eq? (syntax-e head) '⊗)
     (expression `(tensor ,(map subexpression args)) source)]
    [`(,(? identifier? head) ,args ...)
     #:when (not (memq (syntax-e head) '(let if ann define :)))
     (expression `(call ,(syntax-e head) ,(map subexpression args)) source)]
    [_ (raise-syntax-error 'chu "invalid expression" source)]))

(define (parse-module forms)
  (define signatures (make-hasheq))
  (define names (make-hasheq))
  (define declarations '())
  (define pending
    (for/fold ([pending '()]) ([source (in-list forms)])
      (match (syntax->list source)
        [`(,head ,(? identifier? name) ,type) #:when (eq? (syntax-e head) ':)
         (define symbol (syntax-e name))
         (when (hash-has-key? signatures symbol)
           (raise-syntax-error 'chu "duplicate function signature" name))
         (hash-set! signatures symbol (parse-signature type))
         (set! declarations (cons name declarations))
         pending]
        [`(,head ,header ,body) #:when (eq? (syntax-e head) 'define)
         (match (syntax->list header)
           [`(,(? identifier? name) ,params ...)
            (define symbol (syntax-e name))
            (when (hash-has-key? names symbol)
              (raise-syntax-error 'chu "duplicate function definition" name))
            (when (memq symbol '(let if ann ⊗ : define))
              (raise-syntax-error 'chu "reserved function name" name))
            (hash-set! names symbol #t)
            (cons (list name params body source) pending)]
           [_ (raise-syntax-error 'chu "expected (define (name arg ...) body)" source)])]
        [_ (raise-syntax-error 'chu "expected a function signature or definition" source)])))
  (for ([name (in-list (reverse declarations))])
    (unless (hash-has-key? names (syntax-e name))
      (raise-syntax-error 'chu "signature has no function definition" name)))
  (for/list ([entry (in-list (reverse pending))])
    (match-define (list name params body source) entry)
    (define symbol (syntax-e name))
    (define sig
      (hash-ref signatures symbol
                (lambda () (raise-syntax-error 'chu "function requires a signature" name))))
    (define bindings (parse-binders params source))
    (unless (= (length bindings) (length (signature-inputs sig)))
      (raise-syntax-error 'chu "parameter count does not match signature" source))
    (definition symbol bindings sig
      (parse-expression body (extend-scope (hasheq) bindings))
      source)))
