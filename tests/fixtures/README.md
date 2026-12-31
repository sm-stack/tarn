# Compiler regression fixtures

These projects share the checkout's Tarn library. Their paths have the same
depth as the public [high-level examples](../../examples/highlevel/).
Each active fixture has its own Lake package under `src/`. The comparison
uses the calldata and Merkle reference bytecode in `legacy/`.

| Directory | Coverage |
| --- | --- |
| [typed-abi](typed-abi/) | Typed inputs, nominal representations and refinement |
| [mixed-returns](mixed-returns/) | Mixed static and dynamic returns |
| [nested-calldata](nested-calldata/) | Nested calldata and error decoding |
| [control-arrays](control-arrays/) | Control flow, arrays and split deployments |
| [checked-square](checked-square/) | Checked squares, merged overflow guards and panic order |
| [guarded-arith](guarded-arith/) | Guarded arithmetic and selector isolation |
| [split-pgo](split-pgo/) | Profile-guided split placement |
| [inlining](inlining/) | Function inlining and split calls |
| [satellite-loop](satellite-loop/) | A satellite's counted loop over a word leaf |
| [unrolled-loop](unrolled-loop/) | `tarn.unroll` on loops with a count of the call |
| [precompiles](precompiles/) | Osaka precompiles |
| [forge-lines](forge-lines/) | The Lean line of each kind of revert in a failed Forge test |
| [narrow-answers](narrow-answers/) | A `U256` that the signature returns as `uint24`, `uint128` or `uint160` |
| [call-chain](call-chain/) | One body with 32 calls in a row, linked in time linear in them |
| [legacy](legacy/) | Reference kernels, input generators and expected outputs |

The [do-notation tests](../do/) compare against the calldata, Merkle and exp64
reference packages in [legacy](legacy/). The constants in
[Exp64.Pow](legacy/exp64/formal/Exp64/Pow.lean) come from yieldspace-tv at
`850faa47` (GPL-3.0-or-later).

The scalar [live loop](control-arrays/live/src/Main.lean) checks for a break before
the revert. With the reverse order the optimizer can emit a break before
the proof generator has established the required condition. The tests are
mutually exclusive because the loop runs over indices 0–3 and the revert
requires 5. The [array variant](control-arrays/heaplive/src/Main.lean) checks the
revert first.

Run `make -C tests/fixtures check` for the typed ABI and mixed-return
projects. The `bench` target compares outputs and reports runtime sizes
and gas for lengths 0 through 32. Run `make -C tests/fixtures/precompiles check` separately for the
precompile suite. Rust integration tests live in [smoke.rs](../../src/project/smoke.rs)
and [regression.rs](../../src/regression.rs).

Run `make -C tests/fixtures roundtrip` to build the mixed-return runtime
and check 20 calls through Cast, Osaka revm and Cast's ABI decoder.
