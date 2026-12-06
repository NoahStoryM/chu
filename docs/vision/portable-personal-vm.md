# Scenario Sketch: Portable Personal Virtual Computers & Long-Term Archiving

> Exploratory, non-normative scenario note accompanying [VISION.md](../../VISION.md). None of the signatures below are current PreRacket APIs.

## The scenario

Most personal computing environments are still coupled either to a specific physical device (a laptop or phone whose loss or upgrade disrupts live workflows) or to a heavyweight cloud VM that emulates an entire conventional OS image.

In a pure, linear virtual machine model, a user's personal computing environment could instead be represented as an explicit, portable graph of typed resources hosted on a personal server, in the cloud, or migrated across hosts. Physical devices—laptops, phones, tablets, or shared terminals—would act primarily as interchangeable I/O terminals supplying display, input, and network capabilities.

A secondary consequence of decoupling personal state and tools from large OS ABIs is **long-term digital preservation**. Today, personal software, research notebooks, and interactive works suffer from bit-rot as OS libraries and SaaS platforms disappear. Packaging a tool or notebook as a small linear VM over a minimal, stable typed capability interface could allow it to be archived and booted decades later without preserving a multi-gigabyte disk image.

## Linear mechanism sketch

Portability requires explicitly separating durable, serializable VM state (`PortableVM`) from ephemeral, host-bound device capabilities (`DeviceIO`):

```text
attach   : PortableVM ⊗ DeviceIO -> LiveVM
detach   : LiveVM                -> PortableVM ⊗ DeviceIO
snapshot : PortableVM            -> Snapshot ⊗ PortableVM
```

When a user switches devices or migrates hosts, the current terminal detaches its `DeviceIO` capabilities, leaving a self-contained `PortableVM` that can be serialized, archived, or reattached to another terminal's display and input handles.

## Key tensions

- **Quiescent checkpoints vs. live execution state**: Serializing a linear data graph is relatively direct, whereas migrating a mid-flight computation requires either pausing at explicit quiescent step/event boundaries or supporting serializable continuations and content-addressed code identities.
- **Non-portable external handles**: Open network sockets, local hardware keys, and GPU surfaces cannot be serialized across machines. The resource discipline must define clean detach, lease-expiry, or reconnect semantics without breaking linear conservation.
- **Systems and security boundaries**: Practical device independence still demands durable storage protocols, latency-tolerant host UI interfaces, strong authentication, and encrypted transport—none of which follow automatically from linear types alone.
