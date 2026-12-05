# Chu Architecture & Language Tower

Chu is organized as a three-tier Racket-style **Language Tower** (`chu/kernel` → `chu/base` → `chu/main`) backed by a single shared implementation in `private/`. Each tier exposes a strictly defined public surface language (`#lang chu/kernel`, `#lang chu/base`, `#lang chu`) while sharing one compiler and verification pipeline with zero duplicated compiler logic.

```mermaid
flowchart TB
  subgraph Public["Public Language Tower"]
    direction TB
    Main["chu/main (#lang chu)<br/>High-level heap ADTs: enum, match/enum"]
    Base["chu/base (#lang chu/base)<br/>Macros, define-type, Fin n, match, match/box, match/values, fast-path ops"]
    Kernel["chu/kernel (#lang chu/kernel)<br/>Irreducible linear core &amp; 0+ field stack structs"]
    Main --> Base --> Kernel
  end

  subgraph Private["Shared Implementation (private/)"]
    direction LR
    Expand["expand.rkt"] --> Ast["ast.rkt"] --> Check["check.rkt"]
    Check --> Lower["lower.rkt"] --> Wat["wat.rkt (Path C)"]
    Check --> Eval["eval.rkt (Path A)"]
  end

  Public --> Private
```

---

## Layer 1: `chu/kernel` (`#lang chu/kernel`)

The irreducible linear core. Every higher-level construct in Chu either desugars into `chu/kernel` or is a fast-path lowering over the exact same linear memory and value semantics.

| Category | Public Forms / Operators | Role |
| :--- | :--- | :--- |
| **Kinds** | `Type`, `Word`, `Copy` | Polymorphic quantifier bounds (`Type` / `Word` = 1 Wasm `i32` slot; `Copy` = copyable `Word`) |
| **Types** | `i32`, `Boolean`, `Box`, `EBox`, `⊸`, `∀`, `0`, `1`, `⊗`, `⊕` | 32-bit integers, built-in booleans (`#f`/`#t`), linear heap handles, linear arrows, Word polymorphism, additive zero/sums, unit/products |
| **Declarations** | `:`, `define`, `struct` | Function signatures, first-order definitions, 0+ field stack-passable nominal products |
| **Struct Ops** | `<ctor>`, `<ctor>->values` | Zero-allocation stack construction and unpacking of nominal `struct` values |
| **Core Terms** | `#f`, `#t`, `values`, `values-at`, `let-values`, `match/values-at`, `if`, `ann`, `inst-at` | Boolean literals, multi-value channels, explicit tagged sum injection/elimination (with nested irrefutable struct patterns and optional omission of uninhabited `0` arms), `Boolean`-conditioned branching, type annotations, positional type instantiation |
| **Primitives** | `i32+`, `i32-`, `i32*`, `i32and`, `i32or`, `i32xor`, `i32shl`, `i32=`, `i32!=`, `s32shr`, `s32<`, `s32<=`, `s32>`, `s32>=`, `u32shr`, `u32<`, `u32<=`, `u32>`, `u32>=`, `ebox`, `debox`, `put`, `take` | Trap-free Wasm 32-bit arithmetic/bitwise/shift/comparison primitives (`i32` sign-agnostic, `s32` signed, `u32` unsigned; comparisons return `Boolean`), explicit linear heap allocation/release and box fill/empty |

---

## Layer 2: `chu/base` (`#lang chu/base`)

Re-exports all of `chu/kernel` and adds hygienic macros, type aliases, sequential sum matching, finite type literals, and derivable fast-path heap/struct operations.

| Category | Public Forms / Operators | Implementation Basis | Role |
| :--- | :--- | :--- | :--- |
| **Macros** | `define-syntax`, `syntax-rules`, `(for-syntax ... _)` | Front-end expander (`private/expand.rkt`) | Top-level hygienic macro definitions |
| **Prelude Macros** | `begin`, `let`, `let*`, `let*-values`, `cond` (`else`), `absurd`, `match`, `match/box`, `match-let*`, `match-let*-values` | Derivable `syntax-rules` sugar (`chu/kernel` `let-values`, `if`, `take`, `match/values` / `match/values-at`) | Sequencing, single/sequential bindings, total multi-way branching (`cond`), `0`-elimination, single-value stack matching (`match`), boxed value/sum matching with `EBox` reclamation (`match/box`), and sequential irrefutable pattern binding (`match-let*`, `match-let*-values`) |
| **Sum Matching** | `match/values` | Type-directed tag resolution (`private/check.rkt`) | Multi-value untagged sequential matching that automatically skips uninhabited `0` arms when `K` inhabited arms are given (while still accepting all `N` arms) |
| **Type System** | `define-type` | Derivable sugar (transparent alias expansion) | Nullary and parameterized type aliases |
| **Finite Types** | `2`, `3`, ... (`n ≤ 2^32`) | Derivable from `(⊕ 1 ... 1)` (fast-pathed in `O(1)` space) | Canonical `n`-way unit sums occupying 1 `i32` tag slot |
| **Heap Fast Paths** | `swap`, `peek` | Derivable from `take` + `put` (fast-pathed in `private/lower.rkt`) | In-place box replacement and copyable box reads without intermediate `EBox` churn |
| **Struct Fast Paths** | `<ctor>-put`, `<ctor>-take`, `<ctor>-<field>`, `<ctor>-set-<field>`, `<ctor>-swap-<field>` | Derivable from `put`/`take` + `<ctor>`/`<ctor>->values` (fast-pathed in `private/lower.rkt`) | Direct field-offset loads/stores on `Box S` / `EBox S` without copying untouched fields |

---

## Layer 3: `chu/main` (`#lang chu`)

Re-exports all of `chu/base` and adds heap-allocated nominal sum types with fused empty-box reclamation.

| Category | Public Forms / Operators | Implementation Basis | Role |
| :--- | :--- | :--- | :--- |
| **Nominal ADTs** | `enum` (`<variant>`, `<variant>-put`) | Derivable from `(Box (⊕ S0 ... Sn-1))` + `put`/`ebox` (fast-pathed in `private/`) | Heap-allocated nominal sums with Word fields and in-place `<variant>-put` reuse |
| **Fused Match** | `match/enum` (`(match/enum [eb expr] [(variant field ...) body ...+] ...)`) | Derivable from `take` + `match/values` (fast-pathed in `private/lower.rkt`) | Consumes `Box` of nominal `enum`/`struct`, snapshots active fields, and binds reclaimed `EBox` in one fused dispatch |
| **Programmatic API** | `compile-chu`, `compile-chu-wasm`, `compile-chu-checked` (`main.rkt`); `chu/wasm-ir`, `chu/eval`, `chu/wat` | Racket host entry points (re-exporting `private/` IR, evaluator, and WAT serializer) | Compile syntax forms to WAT text, structured `wasm-module` IR, or `checked-module` (accepts optional `#:tier 'kernel \| 'base \| 'main`), inspect IR, and run Path A |

---

## Compilation & Verification Pipeline (`private/`)

All three tiers execute through the same parameterized pipeline in `private/language.rkt`:

1. **`private/expand.rkt`** — Hygienic `syntax-rules` expansion, prelude macros (`begin`, `let`, `let*`, `let*-values`, `cond`, `absurd`, `match`, `match/box`, `match-let*`, `match-let*-values`), and lexical α-renaming.
2. **`private/types.rkt` & `private/structs.rkt`** — Type normalization (shallow SOP), `define-type` alias validation, inline struct cycle checking, and nominal operation registration.
3. **`private/ast.rkt`** — Core AST construction.
4. **`private/check.rkt`** — Bidirectional type/kind inference, unification, dead-branch propagation, and static linearity checking.
5. **Path C (`private/lower.rkt` → `private/wasm-ir.rkt` → `private/wat.rkt`)** — Single lowering pass to a structured `wasm-module` IR (fixed-page bucket allocator, zero-allocation `i32.const 1` + `drop` lowering for ZST boxes, `br_table` sum dispatch, prefix-sum struct offsets) followed by pure WAT serialization.
6. **Path A (`private/eval.rkt`)** — Independent source-level evaluator over `checked-module` with an abstract generation-tracked linear heap and dynamic ownership/zero-leak oracle, compared against WABT (`wat2wasm` / `wasm-validate` / `wasm-interp`) in `tests/diff.rkt`.
