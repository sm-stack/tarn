# Compiler regression fixtures

These projects share the checkout's Adder library. Their paths have the same
depth as the public [high-level examples](../../examples/highlevel/).
The Lake package here imports those examples and the calldata and Merkle
packages for equivalence proofs.

| Directory | Coverage |
| --- | --- |
| [f5](f5/) | Typed inputs, nominal representations and refinement |
| [f6](f6/) | Mixed static and dynamic returns |
| [f7](f7/) | Nested calldata and error decoding |
| [c10](c10/) | Control flow, arrays and split deployments |
| [c11](c11/) | Guarded arithmetic and selector isolation |
| [c12b](c12b/) | Profile-guided split placement |
| [p2](p2/) | Osaka precompiles |
| [legacy](legacy/) | Reference kernels, input generators and expected outputs |

The [do-notation tests](../do/) compare against the calldata, Merkle and exp64
reference packages in [legacy](legacy/). The constants in
[Exp64.Pow](legacy/exp64/formal/Exp64/Pow.lean) come from yieldspace-tv at
`850faa47` (GPL-3.0-or-later).

The scalar [live loop](c10/live/src/Main.lean) checks for a break before
the revert. With the reverse order the optimizer can emit a break before
the proof generator has established the required condition. The tests are
mutually exclusive because the loop runs over indices 0–3 and the revert
requires 5. The [array variant](c10/heaplive/src/Main.lean) checks the
revert first.

From the root, `make check` runs the kernel suites, examples and shared
harness. Then `make -C tests/fixtures bench` compares graphs, runtime bytes,
outputs and gas. Run `make -C tests/fixtures/p2 check` separately for the
precompile suite. Rust integration tests live in [smoke.rs](../../src/project/smoke.rs)
and [regression.rs](../../src/regression.rs).
