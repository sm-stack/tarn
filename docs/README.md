# Adder documentation

Start with the [user guide](user-guide.md) or [add a worked example](starting-an-example.md).
The [typed entry example](../examples/highlevel/s3/src/Main.lean) derives its Solidity interface from Lean.

## Reference

| Topic | Reading |
| --- | --- |
| Design and trust | [Architecture](design/architecture.md) · [Layers](design/layers.md) · [Kernel check](design/kernel-check.md) |
| Source programs | [Language](design/language.md) · [Reader](design/reader.md) · [Surface DSL](design/ux-surface-dsl.md) · [SWAR](design/swar-library.md) |
| Execution | [Memory](design/memory.md) · [Calls](design/calls.md) · [Control flow](design/control-flow.md) |
| Bytecode | [Layout](design/layout.md) · [Automatic partitioning](design/auto-partitioning.md) · [Verbatim](design/verbatim.md) |
| Shipping | [Testing](design/testing.md) · [Packaging](design/packaging.md) |

## Recent milestones

- [s-3 · Verification trees and inferred ABI](design/verify-tree-s3.md)
- [s-2 · Verification measurements](design/verify-speed-s2.md) and [s-1 · Build speed](design/build-speed-s1.md)
- [f-7 · Readable frontend](design/readable-frontend-f7.md) and [p-2 · Precompiles](design/precompiles-p2.md)
- [c-11 · Compiler optimization](design/compiler-opt-c11.md) and [h-2 · Security hardening](design/security-hardening-h2.md)

## Projects and earlier work

The [Broadcaster](../benchmarks/broadcaster/), [Falcon-512](../benchmarks/falcon512/) and
[leanSPHINCS](../benchmarks/lean-sphincs/) projects live in `benchmarks/`.
See the [surface migration](design/surface-polish-f9.md) and the
[leanSPHINCS report](design/lean-sphincs.md). The [archive](archive/)
contains older stage reports, experiments and historical measurements.
