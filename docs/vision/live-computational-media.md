# Scenario Sketch: Live Computational Media & Untrusted-by-Default Documents

> Exploratory, non-normative scenario note accompanying [VISION.md](../../VISION.md). None of the signatures below are current PreRacket APIs.

## The scenario

Interactive media visions—from Dynabook and Smalltalk to Emacs Org-mode and computational notebooks—aim to make documents, spreadsheets, and editor extensions live, programmable artifacts. In practice, they collide with a security dilemma: static formats like PDF are safe to open but inert, whereas executable notebooks and plugins typically run with ambient access to the user's filesystem, network, or host runtime.

If a document, interactive figure, editor plugin, or AI-generated micro-tool is packaged as a self-contained linear micro-VM, **opening a document and running untrusted code can unify safely**. The host grants the document only a drawing surface, a bounded execution budget, and scoped read-only views of explicitly selected data. Combined with a browser-hosted Wasm target and an interactive linear listener, users could inspect, compose, and run third-party or dynamically generated tools without trusting their authors.

## Linear mechanism sketch

```text
mount   : UntrustedDoc ⊗ View Data ⊗ Canvas ⊗ Budget -> LiveDoc
render  : LiveDoc ⊗ Event ⊗ Budget                   -> LiveDoc ⊗ Frame ⊕ Faulted Canvas
unmount : LiveDoc                                    -> Canvas
```

Read-only views allow the document to inspect host data without mutating or retaining ownership of it, while explicit budgets ensure a misbehaving document traps cleanly and returns the host's `Canvas` resource.

## Key tensions

- **View lifetimes and information leakage**: Scoped read-only views prevent mutation and dangling references, but linearity alone does not prevent a document with any output channel from exfiltrating viewed data or exploiting timing side channels.
- **Interactive state evolution and live code replacement**: Supporting Emacs- or Lisp-style live editing of a running environment requires preserving linear ownership across incremental evaluations and defining clean recovery when an interactive expression traps.
- **Minimal host interface**: Running inside a browser or standalone Wasm runtime still depends on keeping the host capability bridge small and well-audited so embedded documents cannot reach ambient browser or OS APIs.
