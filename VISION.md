# PreRacket: Toward a Pure, Linear Computing System

This document describes the long-term research vision of PreRacket. It is not a language specification, a release roadmap, or a claim that the proposed system already exists. See [README.md](README.md) and [ARCHITECTURE.md](ARCHITECTURE.md) for the current prototype and language tower.

## 1. Pure systems programming

PreRacket explores a model of computing in which computation is expressed as transformations of explicitly managed linear resources, without requiring a garbage collector in the core language.

Purity need not imply physical immutability. An exclusively owned resource can be consumed and replaced by a new logical value while its physical storage is updated in place. The existing distinction between `Box T` and `EBox T`, together with `put`, `take`, `swap`, and scoped read-only views, provides a concrete starting point for this idea. Destination-passing style makes storage reuse explicit.

The long-term goal is to preserve compositional reasoning and predictable resource use while retaining the control necessary to implement low-level systems. Allocation failure, resource identity, divergence, and interaction with the outside world must have explicit semantics; linearity alone does not establish referential transparency.

## 2. A typed machine abstraction

Rather than exposing only registers, addresses, and unrestricted mutation, a future PreRacket computing system could expose typed resources and their legal transformations.

Memory regions, page pools, execution budgets, communication endpoints, storage, and device capabilities are possible examples. Ownership, initialization state, and access authority could be represented by types, with operations that consume, return, split, combine, or transfer resources.

For example, the following are schematic signatures, not current PreRacket APIs:

```text
allocate : PagePool -> PagePool ⊗ (Page ⊕ OutOfMemory)
release  : PagePool ⊗ Page -> PagePool
```

When multiple pools exist, a `Page` would need to remain bound to its originating `PagePool` (for example via pool identity or region indexing) so it cannot be released into a different pool. A resource conservation discipline would account for resources across these transformations. Allocation and release would be understood relative to an explicitly defined resource supply. External creation, destruction, sharing, and revocation would require their own rules.

The present prototype's implicit allocator is a useful implementation abstraction. Hosting allocators themselves, or multiple independent environments, may require explicit allocation contexts, region-indexed resources, and bounded memory.

## 3. Composable virtual machines

An independent computing environment could be constructed from a program, a collection of resources, and an execution budget rather than by emulating an entire conventional computer.

```text
Resources
  ├── Resources A -> Machine A
  │                    ├── Machine A.1
  │                    └── Machine A.2
  └── Resources B -> Machine B
```

A machine could itself be an owned resource. A parent could delegate a subset of its resources to a child, communicate through explicitly provided channels, and recover resources either cooperatively on exit or via forced reclamation after a fault or budget exhaustion. Schematically (not current PreRacket APIs):

```text
spawn   : Program ⊗ Resources -> Machine
step    : Machine ⊗ Budget    -> Paused Machine ⊕ Done Resources ⊕ Faulted Resources
reclaim : Machine             -> Resources
```

In such an interface, `Budget` accounting must specify whether the granted slice is consumed in full or split into spent and remaining shares; `Faulted Resources` recovers only the still-reclaimable share (resources already transferred externally or tied to completed external effects must be settled separately); and forced `reclaim` presupposes that the guest is halted and all of its descendants remain within the parent's reclamation boundary.

This suggests a recursive model of computing environments in which some distinctions between functions, processes, sandboxes, and virtual machines become differences in resource scope, lifetime, scheduling, and isolation rather than fundamentally different abstractions.

The research question is whether isolation and virtualization can emerge from resource composition without unnecessary machine-emulation overhead. This requires more than linear types: resource capabilities must be unforgeable, boundaries enforced, execution bounded where necessary, and reclamation safe even after failure or forced termination. In particular, revoking a delegated capability mid-flight is in tension with strict linear transfer and likely requires indirection (such as revocable caretakers, generation-checked handles, or parent-owned resource arenas).

In the longer term, this model also points toward decoupling a user's persistent personal computing environment from any particular physical device. Rather than binding everyday workflows and state to a single phone or laptop—or emulating an entire conventional OS image in a heavyweight cloud PC—a personal virtual computer could be represented as an explicit, portable graph of typed resources hosted in the cloud, on a personal server, or migrated across hosts, while physical devices act primarily as interchangeable I/O terminals supplying display, input, and network capabilities. Realizing such portability requires separating durable, serializable resource state (checkpointed at quiescent boundaries or via serializable continuations) from ephemeral, detachable device capabilities, alongside durable storage protocols, latency-tolerant host interfaces, and strong authentication and transport security.

## 4. Interactive linear computing

Inspired by the interactive environments of Lisp machines and Emacs, PreRacket could become not only an implementation language but also a language for interacting with a running computing system.

A listener could maintain a persistent definition environment and a linear resource context. Evaluating an expression would transform that context, consuming old bindings and introducing new ones. A resource inspector could expose types, ownership, and available operations, using read-only views where appropriate.

Incremental compilation, dynamic loading, and interpretation are alternative implementation strategies. A self-hosted interpreter is not a prerequisite. Preserving ownership across evaluation boundaries, supporting safe code replacement, and defining recovery from interrupted or trapped computations are open design problems.

Such an environment could also support simulation and deterministic replay of computations whose external inputs and nondeterministic choices are captured. Deterministic replay and branching require all nondeterminism (clocks, scheduling, I/O) to cross explicit capability boundaries and require separating duplicable recorded transcripts from live linear external handles; irreversible external actions are not automatically reversible.

## 5. WebAssembly as a first machine model

WebAssembly is the primary near-term compilation target. Its structured instruction representation, fixed-width values, linear memory, and multi-value functions make it a practical platform for experimenting with PreRacket's semantics.

A browser-hosted environment could provide virtual display, input, storage, and other services through explicitly mediated host interfaces. Standalone Wasm runtimes provide another deployment option.

The existing source evaluator (Path A) and Wasm lowering (Path C) provide a starting point for testing semantic correspondence. Over time, the same resource abstractions might be implemented over other machine models, including native hardware, without making Wasm-specific representation choices part of the essential resource semantics.

A Wasm sandbox is a useful additional boundary, not a substitute for source-level ownership guarantees or a secure host interface. Conversely, source-level linear checking applies only to guests checked by PreRacket and lowered by a trusted backend; an arbitrary third-party Wasm module can freely duplicate any integer handle it observes, so a host running untrusted Wasm must independently enforce handle authority, generations, domains, and quotas at the boundary.

## 6. A complementary relationship with Racket

PreRacket and Racket need not compete to be complete general-purpose languages at the same abstraction level.

Racket can provide the high-level environment for compiler construction, macro expansion, optimization, and experimentation. PreRacket can explore the complementary role of implementing storage management, garbage collectors, language runtimes, and other low-level components.

One possible long-term experiment is to replace parts of the C runtime of Chez Scheme with PreRacket, eventually supporting a Racket environment capable of building the PreRacket toolchain itself. This would be a form of system-level bootstrapping, not necessarily a compiler written in its own source language. Achieving it would require suitable backend, ABI, runtime, and platform support, as well as a clear bridge between linear ownership and a cyclic, garbage-collected heap (such as modeling the heap as an owned linear region or confining raw aliasing behind a minimal, explicit unsafe boundary). A practical intermediate milestone is testing whether an "externally unique, internally aliased" model can express a small cyclic heap inside an owned arena before attempting to replace parts of a production runtime.

## 7. Security and human–AI interaction

A system built around explicit resources could aim for no ambient authority: programs receive only the capabilities required for their tasks. A linear resource context could provide humans and AI agents with a machine-checkable description of available resources and permissible transformations.

This may be particularly useful for untrusted extensions, dynamically generated programs, isolated computation, and interactive system administration. Static resource checking could reject some invalid actions before execution, while explicit interfaces could reduce the amount of implicit system state that users and agents must understand.

Taken further, a long-lived AI agent could itself be embodied as such a typed virtual machine—an owned, portable resource graph serving as the deterministic, inspectable harness for its persistent memory, activity log, granted capabilities, and execution budget, while external model inference acts as an untrusted, effectful planner. Each interaction would advance that machine state along an explicit history rather than scattering state across ad-hoc host services, while humans could observe it through read-only views and grant bounded or single-use capabilities at clear boundaries.

These are hypotheses, not demonstrated security or performance advantages. Linearity cannot by itself prevent denial of service, information leakage, side channels, malicious or prompt-injected misuse of granted authority, or compiler defects. A credible system would need a defined threat model (distinguishing PreRacket-checked guests from arbitrary third-party Wasm), capability enforcement, resource budgets, fault isolation, and a minimal, audited trusted computing base (encompassing the type and linearity checker, backend or verifier, host capability bridge, and any low-level unsafe primitives).

## 8. Research principles and open questions

The guiding principles are:

- Preserve a small, compositional semantic core and pure reasoning wherever possible.
- Make resource ownership, allocation, transfer, and external interaction explicit.
- Derive higher-level mechanisms from simpler primitives where practical.
- Separate logical resource semantics from physical representation and backend choices.
- Prefer testable, independently useful experiments over premature architectural commitments.
- Distinguish proven guarantees from design intentions and empirical observations.
- **Mechanism–policy separation:** provide composable resource mechanisms without prescribing a single operating system or resource-management policy.
- **Recursive composability:** investigate whether computing environments can construct and host other computing environments under the same resource semantics, subject to explicit isolation and resource constraints.
- **Resource-aware semantics:** explore how computational costs and resource budgets can become explicit, composable aspects of computation, without assuming that all costs can be determined statically.
- **Human comprehensibility at the interface:** prioritize the complexity that users must understand to operate, predict, and compose the finished system, rather than requiring them to understand every implementation detail.

### User-facing simplicity and implementation complexity

A system should be understandable to its users through a coherent model of its observable behavior: what operations mean, which resources and permissions they require, what they cost, and what happens on failure. The complexity of that model matters more to everyday use than the complexity of the code implementing it. Just as users of a high-level language need not read the generated assembly, users of a computing environment need not master its internal implementation to use it effectively.

Inspired by *Structure and Interpretation of Computer Programs* (SICP), PreRacket treats primitives, means of combination, and means of abstraction as tools for managing complexity at every level of a computing system. System libraries and their APIs establish abstraction barriers: a caller should need to understand the contract of an abstraction, not the machinery beneath it. Each layer can offer a richer vocabulary while preserving coherent rules for composition.

**Minimize the conceptual complexity of the system, not necessarily the complexity of its implementation. Rich behavior should emerge from a small set of coherent, composable abstractions.**

The public interfaces of the language, runtime, and system libraries provide concrete places to evaluate this goal. Useful criteria include:

- **Conceptual vocabulary:** how many independent concepts, rules, and exceptional cases must a user learn?
- **Consistency and orthogonality:** do similar operations obey similar contracts, and can mechanisms be combined without unexpected interactions?
- **Composability and closure:** can composite resources and computing environments participate in the same operations as their simpler constituents, where appropriate?
- **Local reasoning and abstraction barriers:** can users predict the behavior, resource requirements, authority, and failure modes of an operation without understanding unrelated components or internal representations?

These are qualitative design criteria rather than a single numerical complexity metric. API count and implementation size are imperfect proxies: a large family of operations derived from a small, consistent set of rules may be easier to understand than a small collection of unrelated special cases. Complexity should not merely be hidden; abstractions must preserve the information users need to make informed decisions, including relevant costs, effects, and limitations.

A particularly important research question is whether the same resource-transformation principles can remain recognizable across layers, from boxes and memory regions to system services, virtual machines, and capability delegation. If so, knowledge acquired at one level can transfer to another rather than requiring users to learn an entirely different computational model.

As AI-assisted engineering advances, increasingly sophisticated implementations may become practical behind simple, stable abstractions. AI can assist in constructing, analyzing, and maintaining those implementations; type checkers, tests, and proof assistants can help discharge precisely stated correctness obligations. This shifts the emphasis of human understanding toward specifying intended behavior, choosing policies, understanding guarantees and limitations, and inspecting the consequences of actions.

This is not a license for arbitrary implementation complexity or an assumption that AI-generated code is correct. Implementation complexity still affects the trusted computing base, verification effort, performance, and maintainability. Formal proofs establish properties relative to their specifications and assumptions, not the correctness of every user intention. The aim is to make necessary complexity tractable through abstraction and machine-checkable evidence, while keeping the system's user-facing semantics coherent and intelligible.

Key open questions include:

- **Revocation vs. linearity**: how to revoke delegated capabilities or reclaim resources from a faulted or preempted child without violating linear conservation.
- **Migration and quiescence**: how to separate serializable linear state from host-bound device capabilities, and whether live migration relies on quiescent checkpoints or serializable continuations.
- **Replay and branching**: how duplicable snapshots and recorded capability transcripts coexist with unique linear external handles.
- **Linearity and low-level runtimes**: what region abstractions or minimal unsafe boundaries are needed for allocator bootstrapping, region splitting/merging, concurrency, and cyclic garbage collectors.
- **Minimal TCB and guest trust model**: what must be trusted across the compiler, runtime, and host interface, and how boundaries differ between PreRacket-checked guests and arbitrary third-party Wasm modules.
- **Formal soundness and isolation cost**: what runtime overhead composable isolation and execution budgets incur compared to conventional sandboxes.

The immediate priority remains developing and validating the linear language core and its Wasm implementation. A browser-based interactive environment, runtime experiments, and eventually native execution are possible extensions, not requirements for the current release.

The central question is whether a pure, linear resource calculus can serve as the foundation of an interactive computing system in which resource management, isolation, and virtual machines are composable aspects of computation itself.

## Scenario sketches

Exploratory, non-normative scenario notes elaborating specific long-term applications and their technical tensions live under `docs/vision/`:

- [Portable personal virtual computers & long-term archiving](docs/vision/portable-personal-vm.md)
- [Embodied AI agents & multi-party capability delegation](docs/vision/embodied-ai-agents.md)
- [Live computational media & untrusted-by-default documents](docs/vision/live-computational-media.md)
- [Deterministic simulation, zero-copy pipelines & GC-free runtimes](docs/vision/deterministic-systems-and-pipelines.md)
