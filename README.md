# Chu

An experimental linear systems language built in Racket, targeting WebAssembly (WAT) linear memory.

`Chu` explores whether a small, strictly linear core—centered on initialized boxes (`Box T`), empty write-once boxes (`EBox T`), and resource exchange (`swap`)—can provide memory safety and zero-overhead lowering to WebAssembly without a garbage collector or a complex borrow checker.

## Context

This repository is the concrete implementation sandbox for the design discussion in `ideal-computing/genesis#20`.

- **`lang-c`** focuses on a minimal byte-addressed machine and C/Wasm backend.
- **`chu`** focuses on linear ownership, destination-passing style (DPS), and static resource conservation above linear memory.

## Run the prototype

Run these commands from the repository root. The core and macro suites need only
Racket and RackUnit. The separate Wasm suite runs when WABT's `wat2wasm` and
`wasm-interp` are on `PATH`.

```sh
raco test tests/
```

Link the package to use `#lang chu`, then run the example to emit its WAT.

```sh
raco pkg install --auto --link "$(pwd)"
racket examples/demo.rkt > /tmp/chu-demo.wat
wat2wasm /tmp/chu-demo.wat -o /tmp/chu-demo.wasm
wasm-interp /tmp/chu-demo.wasm --run-all-exports
```

Requiring a `#lang chu` module from Racket provides `wat` as a string. The
generated Wasm exports monomorphic functions whose inputs and outputs are all scalars,
including functions with zero inputs or multiple scalar outputs. The example
exports `lifecycle`, `abs-demo`, and `nested-demo`.

## Core Model (v0)

Each by-value parameter or result occupies one Wasm `i32` slot. Chu calls this
representation `Word`. Scalars (`i32`) and handles (`Box A` and `EBox A`) are
Word types. `i32` is the only concrete type that allows implicit copying or
dropping. Handles are linear even when they contain a copyable value.

Types use linear logic notation (`⊸`, `⊗`, `1`, `∀`), while terms follow Racket
multi-value conventions (`values`, `let-values`, and prelude macros `let`,
`let*`, `let*-values`, `begin`). All v0 first-order functions and primitives use
linear arrows `(⊸ Arg ... Ret)`, where multiple inputs omit the outer `⊗` and
multiple outputs use `(⊗ ...)`. For zero inputs, use `(⊸ Ret)`, `(⊸ 1 Ret)`, or
`(⊸ (⊗) Ret)`. For zero outputs, use `1` or `(⊗)` in the result position.

Internally, function types use `(⊸ (⊗ Arg ...) (⊗ Result ...))`. The checker
stores callable signatures as `∀` schemes with explicit kinds, for example
`(∀ ([t : Type]) (⊸ (⊗) (⊗ (EBox t))))` for `ebox`. A monomorphic entry uses
an empty binder list, as in `(∀ () (⊸ (⊗ i32 i32) (⊗ i32)))` for `+`.

| Kind | Allowed instances | Use inside a polymorphic body |
| :--- | :--- | :--- |
| `Type` (default) | Word types in v0 | Exactly once |
| `Word` | Types that occupy one four-byte Wasm slot | Exactly once |
| `Copy` | Copyable Word types | May be used more than once or dropped |

A bare binder `t` means `[t : Type]`. `Copy` satisfies both `Word` and `Type`,
so a function can pass a `Copy` value to `box`, `unbox`, or `swap` where the
signature permits it. Each call infers its type arguments by equality and
then checks their kinds. Inside a polymorphic body, each type parameter is a
distinct abstract type and can appear in annotations such as
`(ann (ebox) (EBox t))`. All instances share one Wasm function, including
polymorphically recursive calls.

Primitive declarations use the same compact arrow syntax as user signatures.
When the primitive table is built, `(∀ (t) (⊸ (EBox t)))` expands to the
`ebox` scheme above, and plain arrows are wrapped in an empty `∀`.

| Primitive | Linear Type | Wasm Lowering |
| :--- | :--- | :--- |
| `ebox` | `(∀ (t) (⊸ (EBox t)))` | Reserve an empty block of the inferred object's static size |
| `debox` | `(∀ (t) (⊸ (EBox t) 1))` | Return an empty block to its size class |
| `put` | `(∀ (t) (⊸ (EBox t) t (Box t)))` | Store `t` at address; transition empty box to live box |
| `take` | `(∀ (t) (⊸ (Box t) (⊗ (EBox t) t)))` | Load value; transition live box back to empty box |
| `swap` | `(∀ (t) (⊸ (Box t) t (⊗ (Box t) t)))` | Load old value, store new value, return `(ptr, old)` |
| `peek` | `(∀ ([t : Copy]) (⊸ (Box t) (⊗ (Box t) t)))` | Copy the payload and return it alongside the original box handle |

Scalar arithmetic primitives (`+`, `-`, `<`) are typed as `(⊸ i32 i32 i32)`.
Copy-payload mutation such as `set-box` is derivable directly from `swap` (see
the examples below).

### Core Forms vs. Prelude Macros

Chu keeps a small core AST and defines its surface binding and sequencing forms
as hygienic `syntax-rules` prelude macros.

**Core Forms**:
- Integer literals, lexical variables, and first-order function/primitive calls.
- `(values e ...)` returns zero or more values left to right; `(values)` produces `1`.
- `(let-values ([(id ...) rhs]) body)` binds zero or more results of one
  expression and evaluates a single body.
- `(if test then else)` takes the then branch for any nonzero `i32`; both
  branches must return the same Chu types and consume the same incoming linear
  bindings.
- `(ann expr type)` constrains a single-value expression to `type` (e.g.,
  `(ann (ebox) (EBox i32))` when `(ebox)` has no constraining use).
- `(match [eb expr] [(variant field ...) body ...+] ...)` destructures a `Box`
  of a nominal `enum` or `struct` (see below).

**Prelude Macros** (expanded to core `let-values` before type checking):
- `(begin e ...+)` evaluates one or more expressions in order and returns the
  final expression's results; every earlier expression must return `1`.
- `(let ([id rhs]) body)` is single-value sugar for `(let-values ([(id) rhs]) body)`.
- `(let* ([id rhs] ...) body ...+)` is single-value sequential sugar with an
  implicit `begin` body.
- `(let*-values ([(id ...) rhs] ...) body ...+)` evaluates zero or more
  multi-value bindings in order with an implicit `begin` body.

Function arguments and `values` components evaluate left to right. Arithmetic
wraps at 32 bits, and `<` is signed. Multi-expression `define` and `match`
bodies desugar like `begin`.

### Hygienic Macros (`define-syntax` / `syntax-rules`)

Modules in `#lang chu` can define top-level hygienic macros with
`(define-syntax name (syntax-rules (literal ...) clause ...))`, reusing Racket's
`syntax-rules` transformer and lexical scope system (`...` and `_` are bound at
phase 1):

- Top-level macros may reference each other in any order (forward and mutual
  references are supported).
- Macro-introduced binders are hygienically α-renamed so they never capture
  caller variables or collide across repeated invocations; free identifiers in a
  template cannot capture caller locals.
- Expansion skips type positions (`:`, `ann` types, `struct`, and `enum`
  declarations) and preserves source locations so type and linearity errors
  point to either the offending macro argument or the invoking macro call site.

```racket
#lang chu

(define-syntax update-box
  (syntax-rules ()
    [(_ b val-var expr)
     (let*-values ([(eb val-var) (take b)])
       (put eb expr))]))

(: inc-twice (⊸ (Box i32) (Box i32)))
(define (inc-twice b)
  (let* ([b (update-box b v (+ v 1))]
         [b (update-box b v (+ v 1))])
    b))
```

### Stack representation and heap layout

Top-level `struct` declarations define nominal types. The type name defaults
to the constructor name and can be overridden with `#:type-name`. Write a
monomorphic type as `Point` and a polymorphic instance as `(Pair i32 (Box i32))`.
Structure parameters use the same kind binders as `∀`. A structure needs at
least one field. Every field is a Word, including any reference to the same or
another structure through a `Box` or `EBox` handle. This gives an `n`-field
structure size `4*n`, alignment 4, and field offsets `0, 4, ...` at every
instantiation. A structure crosses function boundaries through its linear
`Box` or `EBox` handle.

Each constructor `s` generates these operations for its declared type `S`:

| Operation | Effect |
| :--- | :--- |
| `s` | Allocate a block and store the fields in order, yielding `Box S` |
| `s-put` | Consume `EBox S` and the fields, then return `Box S` |
| `s-take` | Consume `Box S` and return `EBox S` followed by all fields |
| `s-swap-field` | Consume the box and a replacement value, then return the box and the old field |
| `s-field` | Return the box and a copy of the field |
| `s-set-field` | Overwrite the field and return the box |

Read and overwrite operations are available for `i32` fields and type
parameter fields. For a parameter field, those operations require `Copy` for
the corresponding parameter. Concrete linear handle fields support swaps and
whole-block moves. Calls evaluate arguments left to right before writing.

`ebox` and `debox` accept objects with a statically known layout, including
nominal structures and enums. The standalone `put`, `take`, `swap`, and `peek`
operations work on Word payloads. The allocator shares one bump pointer in a
fixed Wasm page and emits a separate free list for each size used by the
module. A free block stores its next pointer in its first word. Live blocks
hold fields and, for multi-variant enums, the variant tag.
Out-of-space allocation traps.

### Nominal enums and consuming match

An `enum` declares a nonempty, closed set of variants. Each variant takes zero
or more positional Word fields. Type parameters use the same kind syntax as
`struct` and `∀`. An enum can refer to itself or another nominal type through
`Box` and `EBox` handles.

Enums with two or more variants store a four-byte tag at offset 0 (the
variant's zero-based declaration index), with fields starting at offset 4 and
block size four bytes times one plus the largest field count. Single-variant
enums omit the tag—matching `struct` layout—with fields starting at offset 0
and block size `(max 4 (* 4 arity))` so zero-field blocks still hold a free-list
link. In `Listof`, both `null` and `cons` use 12-byte blocks. Bare enum types
stay in memory, including four-byte single-variant or tag-only enums.

A variant `v` generates an allocating constructor `v` and an in-place
constructor `v-put` that takes an empty box first. Both evaluate arguments
left to right. The allocating constructor evaluates every field before
allocating, so a field expression can make room by releasing a block. A
nullary constructor infers its type arguments from context. For an ambiguous
call, use an annotation such as `(ann (null) (Box (Listof i32)))`.

`(match [eb expr] [(variant field ...) body ...+] ...)` consumes a single `Box`
of an enum or struct and binds `eb` to the reclaimed `(EBox object)` across all
branches (`eb` cannot collide with a field name in any branch). An enum match
takes each declared variant exactly once, in any branch order. A struct match
takes one branch named after its constructor, such as `point` for the type
`Point`. Structs and single-variant enums load fields directly starting at
offset 0, with no runtime tag or dispatch. Active fields are loaded before the
branch body starts, so `eb` can be reused or freed immediately. Each branch has
an implicit `begin`, consumes its own linear bindings, and agrees with the
other branches on both outer linear consumption and result types.

```racket
#lang chu

(enum (a) Listof (null) (cons a (Box (Listof a))))

(: rev-onto (∀ (a) (⊸ (Box (Listof a)) (Box (Listof a)) (Box (Listof a)))))
(define (rev-onto xs acc)
  (match [eb xs]
    [(null)           (debox eb) acc]
    [(cons head tail) (rev-onto tail (cons-put eb head acc))]))

(: free-list (∀ ([a : Copy]) (⊸ (Box (Listof a)) 1)))
(define (free-list xs)
  (match [eb xs]
    [(null)           (debox eb)]
    [(cons head tail) (debox eb) (free-list tail)]))

(: reverse-demo (⊸ 1))
(define (reverse-demo)
  (free-list (rev-onto (cons 2 (cons 5 (cons 9 (null)))) (cons 7 (null)))))
```

`rev-onto` turns `[2, 5, 9]` and `[7]` into `[9, 5, 2, 7]` by rewriting the
cons shells in place and freeing the input's null shell.

## Example Functions

```racket
#lang chu

(struct point ([x : i32] [y : i32]) #:type-name Point)
(struct (a b) pair ([fst : a] [snd : b]) #:type-name Pair)
(struct node ([val : i32] [next : (EBox Node)]) #:type-name Node)

(: point-sum (⊸ (Box Point) i32))
(define (point-sum p)
  (match [eb p] [(point x y) (debox eb) (+ x y)]))

(: point-demo (⊸ (⊗ i32 i32)))
(define (point-demo)
  (let*-values ([(p) (point-put (ann (ebox) (EBox Point)) 3 4)]
                [(p old) (point-swap-x p 5)]
                [(p x) (point-x p)]
                [(p) (point-set-x p 6)]
                [(eb final-x y) (point-take p)])
    (debox eb)
    (values x final-x)))

(: box (∀ (t) (⊸ t (Box t))))
(define (box v) (put (ebox) v))

(: unbox (∀ ([t : Type]) (⊸ (Box t) t)))
(define (unbox b)
  (let-values ([(eb v) (take b)])
    (begin (debox eb) v)))

(: set-box (∀ ([t : Copy]) (⊸ (Box t) t (Box t))))
(define (set-box b v)
  (let-values ([(b2 _old) (swap b v)])
    b2))

(: inc-box (⊸ (Box i32) (Box i32)))
(define (inc-box b)
  (let-values ([(eb v) (take b)])
    (put eb (+ v 1))))

(: put-abs (⊸ (EBox i32) i32 (Box i32)))
(define (put-abs eb x)
  (if (< x 0)
      (put eb (- 0 x))
      (put eb x)))

(: replace-inner (⊸ (Box (Box i32)) (Box i32) (Box (Box i32))))
(define (replace-inner outer new-inner)
  (let*-values ([(outer2 old-inner) (swap outer new-inner)]
                [(eb _v) (take old-inner)])
    (debox eb)
    outer2))

(: nested-demo (⊸ i32))
(define (nested-demo)
  (unbox (unbox (replace-inner (box (box 11)) (box 23)))))
```

## First Milestones

1. **In-place update (`inc-box`)**: Transform a boxed value via `take` → compute → `put` without `Option` sentinels or reallocation, lowering to a single `load` + `store`.
2. **Branch-consistent environments (`put-abs`)**: Verify that both arms of `if` consume the exact same set of linear handles.
3. **Nested linear ownership (`replace-inner`)**: Swap a `Box i32` inside a `Box (Box i32)` and explicitly `take` + `debox` the displaced inner box, ensuring nested linear resources cannot be silently overwritten or leaked.
4. **Compile-time rejection suite**: Reject deboxing a full `Box`, reading an `EBox`, peeking a non-scalar `Box (Box i32)`, leaking a handle, aliasing the same `Box` in `swap`, and mismatched branch consumption.

## Explicit Non-Goals for v0

- Splitting an empty box into independently owned field empty boxes
- Full classical linear logic (`⅋` / general linear continuations $A^\perp$)
- Separate non-linear function type `→`, first-class closures, and LNL / GC hosting
- Region-indexed empty boxes (`EBox r T`) for TRMC list construction
- General borrow checking or shared read-only views

These will be evaluated only after the `Box`/`EBox` linear memory core is working and verified against WAT output.
