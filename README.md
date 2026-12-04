# Chu

An experimental linear systems language built in Racket, targeting WebAssembly (WAT) linear memory.

`Chu` explores whether a small, strictly linear core—centered on initialized boxes (`Box T`), uninitialized write-once destinations (`Dest T`), and resource exchange (`swap`)—can provide memory safety and zero-overhead lowering to WebAssembly without a garbage collector or a complex borrow checker.

## Context

This repository is the concrete implementation sandbox for the design discussion in `ideal-computing/genesis#20`.

- **`lang-c`** focuses on a minimal byte-addressed machine and C/Wasm backend.
- **`chu`** focuses on linear ownership, destination-passing style (DPS), and static resource conservation above linear memory.

## Run the prototype

Run these commands from the repository root. The core suite needs only Racket
and RackUnit. The separate Wasm suite runs when WABT's `wat2wasm` and
`wasm-interp` are on `PATH`.

```sh
raco test tests/core.rkt
raco test tests/wasm.rkt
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
representation `Word`. Scalars (`i32`) and handles (`Box A` and `Dest A`) are
Word types. `i32` is the only concrete type that allows implicit copying or
dropping. Handles are linear even when they contain a copyable value.

All v0 first-order functions and primitives use linear arrows `(⊸ Arg ... Ret)`, where multiple inputs omit the outer `⊗` and multiple outputs use `(⊗ ...)`. For zero inputs, use `(⊸ Ret)`, `(⊸ 1 Ret)`, or `(⊸ (⊗) Ret)`. For zero outputs, use `1` or `(⊗)` in the result position.

Internally, function types use `(⊸ (⊗ Arg ...) (⊗ Result ...))`. The checker
stores callable signatures as `∀` schemes with explicit kinds, for example
`(∀ ([t : Type]) (⊸ (⊗) (⊗ (Dest t))))` for `alloc`. A monomorphic entry uses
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
`(ann (alloc) (Dest t))`. All instances share one Wasm function, including
polymorphically recursive calls.

Primitive declarations use the same compact arrow syntax as user signatures.
When the primitive table is built, `(∀ (t) (⊸ (Dest t)))` expands to the
`alloc` scheme above, and plain arrows are wrapped in an empty `∀`.

| Primitive | Linear Type | Wasm Lowering |
| :--- | :--- | :--- |
| `alloc` | `(⊸ (Dest T))` | Reserve a block of the inferred object's static size |
| `put` | `(⊸ (Dest T) T (Box T))` | Store `T` at address; transition empty slot to live box |
| `swap` | `(⊸ (Box T) T (⊗ (Box T) T))` | Load old value, store new value, return `(ptr, old)` |
| `take` | `(⊸ (Box T) (⊗ (Dest T) T))` | Load value; transition live box back to empty slot |
| `free` | `(⊸ (Dest T) 1)` | Return an empty block to its size class |
| `peek` | `(∀ ([t : Copy]) (⊸ (Box t) (⊗ (Box t) t)))` | Copy the payload and return it alongside the original box handle |

Scalar arithmetic primitives (e.g., `+`, `-`, `<`) are typed as `(⊸ i32 i32 i32)`.

- `(let ([pattern rhs]) body)` binds one expression and evaluates one body.
  A tensor pattern such as `(⊗ d v)` binds multiple results of that expression.
- `(let* ([pattern rhs] ...) body ...+)` evaluates zero or more bindings in
  order, with each binding in scope for the rest. Its body is an implicit
  `begin`.
- `(begin e ...+)` evaluates one or more expressions in order and returns the
  final expression's results. Every earlier expression must return zero values
  (`1`). A sequence expands to single bindings with the empty tensor pattern
  `[(⊗) e]`, which checks that no result is discarded.

Function arguments and tensor components evaluate left to right. Expressions
can return multiple values with `(⊗ e ...)` and zero values with `(⊗)`. In a
result type, `1` also denotes zero values. Arithmetic wraps at 32 bits, `<` is
signed, and `if` takes the then branch for any nonzero `i32`. Both branches
must return the same Chu types and consume the same incoming linear bindings.

The element type of `(alloc)` is inferred from constraints within its
function, including uses of a `let`-bound destination. When those constraints
leave the type undetermined, use a single-value annotation such as
`(ann (alloc) (Dest i32))`.

### Stack representation and heap layout

Top-level `struct` declarations define nominal types. The type name defaults
to the constructor name and can be overridden with `#:type-name`. Write a
monomorphic type as `Point` and a polymorphic instance as `(Pair i32 (Box i32))`.
Structure parameters use the same kind binders as `∀`. A structure needs at
least one field. Every field is a Word, including any reference to the same or
another structure through a `Box` or `Dest` handle. This gives an `n`-field
structure size `4*n`, alignment 4, and field offsets `0, 4, ...` at every
instantiation. A structure crosses function boundaries through its linear
`Box` or `Dest` handle.

Each constructor `s` generates these operations for its declared type `S`:

| Operation | Effect |
| :--- | :--- |
| `s` | Allocate a block and store the fields in order, yielding `Box S` |
| `s-put` | Consume `Dest S` and the fields, then return `Box S` |
| `s-take` | Consume `Box S` and return `Dest S` followed by all fields |
| `s-swap-field` | Consume the box and a replacement value, then return the box and the old field |
| `s-field` | Return the box and a copy of the field |
| `s-set-field` | Overwrite the field and return the box |

Read and overwrite operations are available for `i32` fields and type
parameter fields. For a parameter field, those operations require `Copy` for
the corresponding parameter. Concrete linear handle fields support swaps and
whole-block moves. Calls evaluate arguments left to right before writing.

`alloc` and `free` accept objects with a statically known layout, including
nominal structures and enums. The standalone `put`, `take`, `swap`, and `peek` operations
work on Word payloads. The allocator shares one bump pointer in a fixed Wasm
page and emits a separate free list for each size used by the module. A free
block stores its next pointer in its first word. Live blocks hold fields and,
for enums, the variant tag.
Out-of-space allocation traps.

### Nominal enums and consuming match

An `enum` declares a nonempty, closed set of variants. Each variant takes zero
or more positional Word fields. Type parameters use the same kind syntax as
`struct` and `∀`. An enum can refer to itself or another nominal type through
`Box` and `Dest` handles.

Every enum instance uses a four-byte tag at offset 0. The tag is the variant's
zero-based declaration index. Fields start at offset 4, and all variants use
the same block size, four bytes times one plus the largest field count. The
tag is present even in a single-variant enum. In `Listof`, both `null` and
`cons` use 12-byte blocks. Bare enum types stay in memory, including tag-only
enums whose layout happens to occupy four bytes.

A variant `v` generates an allocating constructor `v` and an in-place
constructor `v-put` that takes a destination first. Both evaluate arguments
left to right. The allocating constructor evaluates every field before
allocating, so a field expression can make room by releasing a block. A
nullary constructor infers its type arguments from context. For an ambiguous
call, use an annotation such as `(ann (null) (Box (Listof i32)))`.

`match` consumes a single `Box` of an enum or struct. An enum match takes each
declared variant exactly once, in any branch order. A struct match takes one
branch named after its constructor, such as `point` for the type `Point`. Its
fields are loaded directly starting at offset 0, with no runtime tag or dispatch.
The pattern binds the original empty destination first and then the active
fields. The fields are loaded before the body starts, so the destination can be
reused or freed immediately. Each branch has an implicit `begin`, consumes its
own linear bindings, and agrees with the other branches on both outer linear
consumption and result types.

```racket
#lang chu

(enum (a) Listof (null) (cons a (Box (Listof a))))

(: rev-onto (∀ (a) (⊸ (Box (Listof a)) (Box (Listof a)) (Box (Listof a)))))
(define (rev-onto xs acc)
  (match xs
    [(null d) (free d) acc]
    [(cons d head tail) (rev-onto tail (cons-put d head acc))]))

(: free-list (∀ ([a : Copy]) (⊸ (Box (Listof a)) 1)))
(define (free-list xs)
  (match xs
    [(null d) (free d)]
    [(cons d head tail) (free d) (free-list tail)]))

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
(struct node ([val : i32] [next : (Dest Node)]) #:type-name Node)

(: point-sum (⊸ (Box Point) i32))
(define (point-sum p)
  (match p [(point d x y) (free d) (+ x y)]))

(: point-demo (⊸ (⊗ i32 i32)))
(define (point-demo)
  (let* ([p (point-put (ann (alloc) (Dest Point)) 3 4)]
         [(⊗ p old) (point-swap-x p 5)]
         [(⊗ p x) (point-x p)]
         [p (point-set-x p 6)]
         [(⊗ d final-x y) (point-take p)])
    (free d)
    (⊗ x final-x)))

(: box (∀ (t) (⊸ t (Box t))))
(define (box v) (put (alloc) v))

(: unbox (∀ ([t : Type]) (⊸ (Box t) t)))
(define (unbox b)
  (let ([(⊗ d v) (take b)])
    (begin (free d) v)))

(: set-box (∀ ([t : Copy]) (⊸ (Box t) t (Box t))))
(define (set-box b v)
  (let ([(⊗ b2 _old) (swap b v)])
    b2))

(: inc-box (⊸ (Box i32) (Box i32)))
(define (inc-box b)
  (let ([(⊗ d v) (take b)])
    (put d (+ v 1))))

(: put-abs (⊸ (Dest i32) i32 (Box i32)))
(define (put-abs d x)
  (if (< x 0)
      (put d (- 0 x))
      (put d x)))

(: replace-inner (⊸ (Box (Box i32)) (Box i32) (Box (Box i32))))
(define (replace-inner outer new-inner)
  (let* ([(⊗ outer2 old-inner) (swap outer new-inner)]
         [(⊗ d _v) (take old-inner)])
    (free d)
    outer2))

(: nested-demo (⊸ i32))
(define (nested-demo)
  (unbox (unbox (replace-inner (box (box 11)) (box 23)))))
```

## First Milestones

1. **In-place update (`inc-box`)**: Transform a boxed value via `take` → compute → `put` without `Option` sentinels or reallocation, lowering to a single `load` + `store`.
2. **Branch-consistent environments (`put-abs`)**: Verify that both arms of `if` consume the exact same set of linear handles.
3. **Nested linear ownership (`replace-inner`)**: Swap a `Box i32` inside a `Box (Box i32)` and explicitly `take` + `free` the displaced inner box, ensuring nested linear resources cannot be silently overwritten or leaked.
4. **Compile-time rejection suite**: Reject freeing a full `Box`, reading a `Dest`, peeking a non-scalar `Box (Box i32)`, leaking a handle, aliasing the same `Box` in `swap`, and mismatched branch consumption.

## Explicit Non-Goals for v0

- Splitting a destination into independently owned field destinations
- Full classical linear logic (`⅋` / general linear continuations $A^\perp$)
- Separate non-linear function type `→`, first-class closures, and LNL / GC hosting
- Region-indexed destinations (`Dest r T`) for TRMC list construction
- General borrow checking or shared read-only views

These will be evaluated only after the `Box`/`Dest` linear memory core is working and verified against WAT output.
