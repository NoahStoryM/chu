# Chu

An experimental linear systems language built in Racket, targeting WebAssembly (WAT) linear memory.

`Chu` explores whether a small, strictly linear core—centered on initialized boxes (`Box T`), uninitialized write-once destinations (`Dest T`), and resource exchange (`swap`)—can provide memory safety and zero-overhead lowering to WebAssembly without a garbage collector or a complex borrow checker.

## Context

This repository is the concrete implementation sandbox for the design discussion in `ideal-computing/genesis#20`.

- **`lang-c`** focuses on a minimal byte-addressed machine and C/Wasm backend.
- **`chu`** focuses on linear ownership, destination-passing style (DPS), and static resource conservation above linear memory.

## Core Model (v0)

At run time, every v0 value (`i32`, `Box T`, and `Dest T`) lowers to a plain Wasm `i32` with no extra metadata. At compile time, the type checker enforces strict single-use discipline for linear types (`Box T` and `Dest T`), while copyable scalars (`i32`) act as comonoid objects that may be implicitly duplicated or dropped.

All v0 first-order functions and primitives use linear arrows `(⊸ Arg ... Ret)`, where multiple inputs omit the outer `⊗`, multiple outputs use `(⊗ ...)`, and empty output is `1` (i.e., `(⊗)`).

| Primitive | Linear Type | Wasm Lowering |
| :--- | :--- | :--- |
| `alloc` | `(⊸ (Dest T))` | Request 4 bytes from linear memory |
| `put` | `(⊸ (Dest T) T (Box T))` | Store `T` at address; transition empty slot to live box |
| `swap` | `(⊸ (Box T) T (⊗ (Box T) T))` | Load old value, store new value, return `(ptr, old)` |
| `take` | `(⊸ (Box T) (⊗ (Dest T) T))` | Load value; transition live box back to empty slot |
| `free` | `(⊸ (Dest T) 1)` | Return empty slot address to allocator |
| `peek` | `(⊸ (Box i32) (⊗ (Box i32) i32))` | Copy scalar value without emptying the box |

Scalar arithmetic primitives (e.g., `+`, `-`, `<`) are typed as `(⊸ i32 i32 i32)`. `let` evaluates bindings sequentially (like `let*-values`) and destructures tensor values explicitly via `(⊗ ...)`, e.g., `(let ([(⊗ d v) (take b)]) ...)` and `(let ([(⊗) (free d)]) ...)`.

## Surface Syntax Sketch

```racket
#lang chu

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
  (let ([(⊗ outer2 old-inner) (swap outer new-inner)]
        [(⊗ d _v) (take old-inner)]
        [(⊗) (free d)])
    outer2))
```

## First Milestones

1. **In-place update (`inc-box`)**: Transform a boxed value via `take` → compute → `put` without `Option` sentinels or reallocation, lowering to a single `load` + `store`.
2. **Branch-consistent environments (`put-abs`)**: Verify that both arms of `if` consume the exact same set of linear handles.
3. **Nested linear ownership (`replace-inner`)**: Swap a `Box i32` inside a `Box (Box i32)` and explicitly `take` + `free` the displaced inner box, ensuring nested linear resources cannot be silently overwritten or leaked.
4. **Compile-time rejection suite**: Reject freeing a full `Box`, reading a `Dest`, peeking a non-scalar `Box (Box i32)`, leaking a handle, aliasing the same `Box` in `swap`, and mismatched branch consumption.

## Explicit Non-Goals for v0

- Multi-field structs / aggregate layout and field offsets
- Full classical linear logic (`⅋` / general linear continuations $A^\perp$)
- Separate non-linear function type `→`, first-class closures, and LNL / GC hosting
- Region-indexed destinations (`Dest r T`) for TRMC list construction
- General borrow checking or shared read-only views

These will be evaluated only after the `Box`/`Dest` linear memory core is working and verified against WAT output.
