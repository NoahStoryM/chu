# Scenario Sketch: Deterministic Simulation, Zero-Copy Pipelines & GC-Free Runtimes

> Exploratory, non-normative scenario note accompanying [VISION.md](../../VISION.md). None of the signatures below are current PreRacket APIs.

## The scenario

Beyond personal environments and interactive media, a pure linear resource calculus with explicit execution budgets and no mandatory garbage collector is worth testing across three systems-level workloads—keeping **zero-copy transfer**, **predictable latency / density**, and **deterministic replay** distinct as independently measurable hypotheses rather than automatic consequences of linear types:

1. **Deterministic simulation and reproducible testing**: Distributed-system fault-injection frameworks, agent-based economic or scientific simulations, and rollback game engines benefit from reproducible replay and high node density. Eliminating mandatory GC removes one source of latency spikes, while forcing nondeterministic inputs (clocks, RNG, network drops) through explicit capability boundaries creates a foundation for replay—though actual node density, tail latency, and bit-exact reproducibility still depend separately on scheduling, allocation, host interfaces, and input/budget recording.
2. **Zero-copy protocol and edge pipelines**: Linear types correspond closely to session-typed state machines for tracking buffer ownership and legal protocol transitions (preventing use-after-close or buffer leaks). However, passing an `i32` between two isolated Wasm instances does not by itself transfer backing storage: achieving zero-copy across isolated micro-VM stages (parser -> filter -> router -> handler) additionally requires shared arenas, mediated handles, or backend support, together with clear rules for who may access a buffer while in transit.
3. **GC-free real-time loops and hosted language runtimes**: Soft real-time domains (audio DSP, control loops) and low-level runtime components (allocators, storage engines, or parts of a Chez Scheme / Racket runtime) benefit from explicit storage reuse and bounded memory.

## Linear mechanism sketch

```text
step_sim : SimWorld ⊗ RecordedEvent ⊗ Budget -> SimWorld ⊗ TraceEntry
enqueue  : PacketBuf ⊗ ConnOpen              -> (ConnOpen ⊗ SendTicket) ⊕ (PacketBuf ⊗ ConnClosed)
```

For `step_sim`, meaningful replay comparisons require recording the same initial state, event stream, scheduling order, and budget policy. For `enqueue`, ownership of `PacketBuf` transfers cleanly to the transport/queue owner upon enqueue (or returns intact if the connection is already closed); if an asynchronous send later fails, the queue owner reports completion, failure, or an indeterminate outcome rather than simultaneously promising no remote side effects and unconditional buffer return.

## Key tensions

- **Branching replay vs. linear external handles**: Replaying or forking a simulation from an earlier checkpoint implicitly duplicates prior machine state, which conflicts with unique live external capabilities. Replayable worlds must therefore run against recorded or mocked capability transcripts rather than live host handles.
- **Deterministic concurrency**: Running multiple communicating linear VMs concurrently requires an explicit scheduler and message-ordering discipline so concurrency does not reintroduce hidden nondeterminism.
- **Bridging linearity and cyclic heaps**: Implementing a conventional cyclic garbage collector (such as Chez Scheme's) or low-level pointer-manipulating runtime inside a linear language requires either modeling the heap as an owned linear slab with internal indices or isolating raw aliasing behind a minimal, explicitly audited unsafe boundary.
