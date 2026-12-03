# Chu

An experimental linear systems language built in Racket, targeting WebAssembly (WAT) linear memory.

`Chu` explores whether a small, strictly linear core—centered on initialized boxes (`Box T`), uninitialized write-once destinations (`Dest T`), and resource exchange (`swap`)—can provide memory safety and zero-overhead lowering to WebAssembly without a garbage collector or a complex borrow checker.

## Context

This repository is the concrete implementation sandbox for the design discussion in `ideal-computing/genesis#20`.

- **`lang-c`** focuses on a minimal byte-addressed machine and C/Wasm backend.
- **`chu`** focuses on linear ownership, destination-passing style (DPS), and static resource conservation above linear memory.

## Core Model (v0)

At run time, both `Box T` and `Dest T` lower to plain Wasm `i32` addresses with no extra metadata. At compile time, the type checker enforces strict single-use discipline for linear types (`Box T`, `Dest T`, and structs containing linear fields), while copyable scalars (`i32`) may be implicitly duplicated or dropped.

All v0 first-order functions and primitives use linear arrows `(⊸ Arg ... Ret)`, where multiple inputs omit the outer `⊗`, multiple outputs use `(⊗ ...)`, and empty output is `1` (i.e., `(⊗)`).

| Primitive | Linear Type | Wasm Lowering |
| :--- | :--- | :--- |
| `alloc` | `(⊸ (Dest T))` | Request `sizeof(T)` bytes from linear memory |
| `put` | `(⊸ (Dest T) T (Box T))` | Store `T` at address; transition empty slot to live box |
| `swap` | `(⊸ (Box T) T (⊗ (Box T) T))` | Load old value, store new value, return `(ptr, old)` |
| `take` | `(⊸ (Box T) (⊗ (Dest T) T))` | Load value; transition live box back to empty slot |
| `free` | `(⊸ (Dest T) 1)` | Return empty slot address to allocator |
| `peek` | `(⊸ (Box i32) (⊗ (Box i32) i32))` | Copy scalar value without emptying the box |

Scalar arithmetic primitives (e.g., `+`, `-`, `<`) are typed as `(⊸ i32 i32 i32)`. Tensor values are destructured explicitly in `let` via `(⊗ ...)`, e.g., `(let ([(⊗ d v) (take b)]) ...)` and `(let ([(⊗) (free d)]) ...)`.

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

(struct Pair ([fst : i32] [snd : i32]))

(: init-pair (⊸ (Dest Pair) i32 i32 (Box Pair)))
(define (init-pair d x y)
  (put-struct Pair d
    [fst x]
    [snd y]))
```

## First Milestones

1. **In-place update (`inc-box`)**: Transform a boxed value via `take` → compute → `put` without `Option` sentinels or reallocation, lowering to a single `load` + `store`.
2. **Branch-consistent environments (`put-abs`)**: Verify that both arms of `if` consume the exact same set of linear handles.
3. **Multi-field struct initialization (`init-pair`)**: Initialize a `Dest Pair` in place via structured field filling (`put-struct`) without allowing arbitrary address recombination.
4. **Compile-time rejection suite**: Reject freeing a full `Box`, reading a `Dest`, leaking a handle, aliasing the same `Box` in `swap`, and mismatched branch consumption.

## Explicit Non-Goals for v0

- Full classical linear logic (`⅋` / general linear continuations $A^\perp$)
- Separate non-linear function type `→`, first-class closures, and LNL / GC hosting
- Region-indexed destinations (`Dest r T`) for TRMC list construction
- General borrow checking or shared read-only views

These will be evaluated only after the `Box`/`Dest` linear memory core is working and verified against WAT output.
