# Scenario Sketch: Live Computational Media & Untrusted-by-Default Documents

> Exploratory, non-normative scenario note accompanying [VISION.md](../../VISION.md). None of the signatures below are current PreRacket APIs.

## The scenario

Interactive media visions—from Dynabook and Smalltalk to Emacs Org-mode and computational notebooks—aim to make documents, spreadsheets, and editor extensions live, programmable artifacts. In practice, conventional formats force an awkward split between mostly inert document viewers (which still carry parser attack surfaces) and executable notebooks or plugins that run with broad ambient access to the user's filesystem, network, or host runtime.

If a document, interactive figure, editor plugin, or AI-generated micro-tool is packaged as a bounded linear micro-VM, the host can grant it only explicit per-frame drawing authority, an execution budget, and scoped read-only views of selected data—reducing ambient authority relative to host-privileged scripts under a defined threat model (a minimal vetted host bridge, plus either PreRacket-checked guest code or host-enforced Wasm handle validation). Combined with a browser-hosted Wasm target and an interactive linear listener, users could inspect, compose, and run third-party or dynamically generated tools with explicit capability boundaries.

## Linear mechanism sketch

```text
mount   : UntrustedDoc ⊗ Budget                    -> LiveDoc ⊕ Failed
render  : LiveDoc ⊗ View Data ⊗ DrawGrant ⊗ Budget -> (LiveDoc ⊗ Frame) ⊕ Faulted
unmount : LiveDoc                                  -> Unit
```

Two boundary choices keep lifetimes and fault recovery sound:
- **Per-frame borrowed views**: If `mount` reads host data, it may store only allowed summaries. When subsequent events need live host data, `render` passes a fresh short-lived `View Data` per frame rather than smuggling a scoped borrow into a long-lived `LiveDoc` (which would require an additional lifetime protocol).
- **Host-owned `Canvas` and trap recovery**: `Faulted` models *controlled* failure. Because a true Wasm trap aborts execution without letting the guest construct a return value, the host retains ultimate ownership of `Canvas` and lends only a per-frame `DrawGrant` (with explicit commit semantics—such as whole-frame atomic commit vs. incremental command streaming). On trap or budget exhaustion, the host reclaims drawing authority directly and rejects stale handles.

## Key tensions

- **View lifetimes and information leakage**: Scoped read-only views prevent mutation and dangling references, but linearity alone does not prevent a document with any output channel from exfiltrating viewed data or exploiting timing side channels.
- **Interactive state evolution and live code replacement**: Supporting Emacs- or Lisp-style live editing of a running environment requires preserving linear ownership across incremental evaluations and defining clean recovery when an interactive expression traps.
- **Minimal host interface and guest trust boundary**: Running inside a browser or standalone Wasm runtime depends on keeping the host capability bridge small and well-audited—and on the host independently checking handle authority, generations, and quotas whenever executing arbitrary third-party Wasm rather than PreRacket-checked code.

## Concrete first experiment

A focused validation target for this model is a two-event interactive document that observes host data through per-frame read-only views: frame 1 succeeds, while frame 2 exhausts its budget after emitting partial drawing commands. Under whole-frame commit semantics, the contract requires that the display retains only frame 1, the host reclaims drawing authority exactly once, reuse of stale handles is rejected, and replaying from a snapshot with the same inputs, code version, and budget produces an identical frame log while committing to the real device only once.
