# Chu

An experimental linear systems language built in Racket, targeting WebAssembly (WAT) linear memory.

`Chu` explores whether a small, strictly linear core—centered on initialized boxes (`Box T`), uninitialized write-once destinations (`Dest T`), and resource exchange (`swap`)—can provide memory safety and zero-overhead lowering to WebAssembly without a garbage collector or a complex borrow checker.

## Context

This repository is the concrete implementation sandbox for the design discussion in `ideal-computing/genesis#20`.

- **`lang-c`** focuses on a minimal byte-addressed machine and C/Wasm backend.
- **`chu`** focuses on linear ownership, destination-passing style (DPS), and static resource conservation above linear memory.

## Core Model (v0)

At run time, both `Box T` and `Dest T` lower to plain Wasm `i32` addresses with no extra metadata. At compile time, the type checker enforces strict single-use discipline over five primitives:

| Primitive | Linear Type | Wasm Lowering |
| :--- | :--- | :--- |
| `alloc` | `1 ⊸ Dest T` | Request `sizeof(T)` bytes from linear memory |
| `fill` | `Dest T ⊗ T ⊸ Box T` | Store `T` at address; transition empty slot to live box |
| `swap` | `Box T ⊗ T ⊸ Box T ⊗ T` | Load old value, store new value, return `(ptr, old)` |
| `unfill` | `Box T ⊸ Dest T ⊗ T` | Load value; transition live box back to empty slot |
| `free` | `Dest T ⊸ 1` | Return empty slot address to allocator |

For copyable scalars (e.g., `i32`), `peek : Box i32 ⊸ Box i32 ⊗ i32` provides non-destructive reads.

## First Milestones

1. **In-place `update`**: Transform a linear value via `unfill` → transform → `fill` without `Option` sentinels or reallocation.
2. **TRMC list construction (`map-double`)**: Build a linked list in a single pass using `Dest` slots, exercising branch-consistent linear environments (`if`).
3. **Multi-field struct initialization**: Split a `Dest` into field slots, initialize in place, and reassemble into a `Box`.
4. **Compile-time rejection suite**: Reject freeing a full `Box`, reading a `Dest`, leaking a handle, aliasing the same `Box` in `swap`, and mismatched branch consumption.

## Explicit Non-Goals for v0

- Full classical linear logic (`⅋` / general linear continuations $A^\perp$)
- LNL / higher-level GC hosting
- General borrow checking or shared read-only views

These will be evaluated only after the `Box`/`Dest` linear memory core is working and verified against WAT output.
