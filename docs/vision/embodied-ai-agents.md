# Scenario Sketch: Embodied AI Agents & Multi-Party Capability Delegation

> Exploratory, non-normative scenario note accompanying [VISION.md](../../VISION.md). None of the signatures below are current PreRacket APIs.

## The scenario

Today's long-lived AI agents typically scatter state across ad-hoc host files, databases, and cloud APIs while holding broad, copyable credentials (API keys, OAuth tokens, shell access). Similarly, collaboration between different users—or between different owners' AI agents—usually forces everyone onto a centralized SaaS platform because conventional operating systems make it difficult to lend a tightly bounded slice of local state and authority to an untrusted party.

Under PreRacket's resource model, two related patterns emerge:

1. **Embodied AI agents**: A persistent agent is represented as an owned, portable linear VM holding its memory, append-only activity log, granted capabilities, and execution budget. The linear VM serves as the deterministic, inspectable *harness*, while neural model inference sits outside as an untrusted, effectful *planner* whose proposed actions must pass through typed transitions.
2. **Programmable multi-party delegation**: One user's personal VM can split off a bounded sub-resource (for example, a scoped workspace slice, a read-only view, or a single-use action capability) and delegate it to a collaborator or external agent, reclaiming the resource cleanly when the task ends or the budget expires.

## Linear mechanism sketch

```text
turn     : AgentVM ⊗ Input ⊗ CapOnce ⊗ Budget -> AgentVM ⊗ Output ⊗ LeftoverBudget
delegate : Workspace ⊗ Quota                  -> WorkspaceRest ⊗ SharedSlice
reclaim  : WorkspaceRest ⊗ SharedSlice        -> Workspace
```

Two structural invariants must hold beyond raw linearity:
- **`CapOnce` scope and single-history bound**: Plain linear transfer does not prevent an agent from storing `CapOnce` inside `AgentVM` to use in a later turn; enforcing single-turn scope requires making `CapOnce` a non-storable turn capability (or having the host invalidate it when the turn ends). Moreover, linearity prevents replay only within a *single checked execution history*—restoring twice from a pre-action snapshot would let both branches consume `CapOnce`, so cross-recovery at-most-once execution requires the external authority or host to record consumption outside rollbackable state (alongside idempotency or failure semantics for remote services).
- **Generative delegation pairing**: `WorkspaceRest` and `SharedSlice` must remain bound to the same delegation (for example via a generative token or region index) so two equal-sized splits cannot be cross-recombined, and cooperative return must be distinguished from forced reclamation on lease or budget expiry.

## Key tensions

- **Structural containment vs. semantic misuse**: Linear capabilities can enforce quantitative and lifecycle bounds (single-use within a checked history, budgeted, scoped to a specific resource), but cannot judge whether the *content* of an authorized action is benign (for instance, prompt injection misusing a legitimately granted message capability).
- **Mid-flight revocation vs. strict linearity**: Once a linear capability is transferred to a running agent or external collaborator, revoking it before cooperative return requires an indirection layer (such as a revocable caretaker/membrane, generation-checked handle, or parent-owned arena boundary).
- **External inference boundary**: Calling an external LLM introduces latency, monetary cost, and nondeterminism; auditing an agent requires logging both model proposals and the VM's typed state transitions across an explicit effect boundary.
