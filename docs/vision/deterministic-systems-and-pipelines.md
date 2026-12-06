# Scenario Sketch: Deterministic Simulation, Zero-Copy Pipelines & GC-Free Runtimes

> Exploratory, non-normative scenario note accompanying [VISION.md](../../VISION.md). None of the signatures below are current PreRacket APIs.

## The scenario

Beyond personal environments and interactive media, a pure linear resource calculus with explicit execution budgets and no mandatory garbage collector maps naturally onto three systems-level workloads where conventional stacks force awkward trade-offs:

1. **Deterministic simulation and reproducible testing**: Distributed-system fault-injection frameworks, agent-based economic or scientific simulations, and rollback game engines need bit-exact replay, predictable latency, and high node density. Hosting thousands of isolated linear micro-VMs inside a single process avoids GC pauses while forcing every nondeterministic input (clocks, RNG, network drops) through explicit capability boundaries.
2. **Zero-copy protocol and edge pipelines**: Linear types correspond closely to session-typed state machines. In network proxies, edge workers, or embedded gateways, packet buffers and connection endpoints can move linearly across isolated micro-VM stages (parser -> filter -> router -> handler) without cross-process copying, while types enforce legal protocol transitions and prevent use-after-close or buffer leaks.
3. **GC-free real-time loops and hosted language runtimes**: Soft real-time domains (audio DSP, control loops) and low-level runtime components (allocators, storage engines, or parts of a Chez Scheme / Racket runtime) benefit from explicit storage reuse and bounded memory.

## Linear mechanism sketch

```text
step_sim : SimWorld ⊗ RecordedEvent ⊗ Budget -> SimWorld ⊗ TraceEntry
forward  : PacketBuf ⊗ ConnOpen              -> ConnSent ⊕ (PacketBuf ⊗ ConnClosed)
```

In `forward`, ownership of `PacketBuf` is either consumed by a successful send (transitioning the endpoint from `ConnOpen` to `ConnSent`) or returned intact to the caller on close, enforcing conservation on both paths.

## Key tensions

- **Branching replay vs. linear external handles**: Replaying or forking a simulation from an earlier checkpoint implicitly duplicates prior machine state, which conflicts with unique live external capabilities. Replayable worlds must therefore run against recorded or mocked capability transcripts rather than live host handles.
- **Deterministic concurrency**: Running multiple communicating linear VMs concurrently requires an explicit scheduler and message-ordering discipline so concurrency does not reintroduce hidden nondeterminism.
- **Bridging linearity and cyclic heaps**: Implementing a conventional cyclic garbage collector (such as Chez Scheme's) or low-level pointer-manipulating runtime inside a linear language requires either modeling the heap as an owned linear slab with internal indices or isolating raw aliasing behind a minimal, explicitly audited unsafe boundary.
