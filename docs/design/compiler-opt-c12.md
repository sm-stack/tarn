# Stage c-12 · Compiler optimization and benchmark tests

The [leanSPHINCS verifier](../../benchmarks/lean-sphincs/src/Main.lean) saves **1,303 execution gas per valid call** and 678 runtime bytes. **The ZeroDev target remains open by 479 gas on each call.** Broadcaster and Falcon-512 each save one gas on the requested fixture.

## Release measurements

Gas includes dispatch and memory expansion and excludes transaction and calldata charges. The starting figures come from [s-4](build-speed-s4.md), [f-9](surface-polish-f9.md) and [c-11](compiler-opt-c11.md). The compiler started at `b1ad764`. No old benchmark build was needed.

| Project and input | Prior gas | c-12 gas | Change | Runtime bytes |
| --- | ---: | ---: | ---: | ---: |
| leanSPHINCS key0_0 | 72,463 | 71,160 | −1,303 | 22,675 |
| leanSPHINCS kat | 72,450 | 71,147 | −1,303 | 22,675 |
| Broadcaster mainnet-slot-2 | 209,840 | 209,839 | −1 | 3,762 |
| Falcon-512 KAT 16 | 831,083 | 831,082 | −1 | 4,678 |
| c11/guarded successful swap | 550 | 549 | −1 | 599 |
| c11/guarded isqrt(0) | 158 | 157 | −1 | 599 |
| c11/guarded all 25 calls | 9,172 | 9,147 | −25 | 599 |
| f7 five successes | 17,025 | 17,020 | −5 | 2,095 |
| f7 all ten calls | 30,916 | 30,906 | −10 | 2,095 |

### Where the SPHINCS gas went

A revm trace of the final code splits the two calls at the WOTS+ function boundaries in the emitted plan, PCs `[11052, 20846)` in decimal. Both calls execute 812 KECCAK256 instructions. The s-4 control uses the corresponding function in each runtime.

| Code | c-12 key0_0 / kat | ZeroDev key0_0 / kat | Remaining per call |
| --- | ---: | ---: | ---: |
| WOTS+ | 45,203 / 45,205 | 45,064 / 45,066 | 139 |
| Elsewhere | 25,957 / 25,942 | 25,617 / 25,602 | 340 |
| Total | 71,160 / 71,147 | 70,681 / 70,668 | 479 |

The valid calls each execute three NOTs, 105 direct SUB dispatches and three table BYTE instructions. The packed candidate cost 143,567 gas across the two calls at 22,255 bytes. The selected stride layout cost 142,307 at 22,675 bytes, saving 630 per call and leaving 1,901 bytes below EIP-170. In a separate comparison on the same graph, the one-byte hash rewrite cut 23,655 bytes to 22,675 with **unchanged** valid-call gas. The 52-gas memory target did not materialize. The peephole estimates overlap other changes, so the table reports whole-program measurements.

Inlining both paths fit, but the best inlined trial cost 142,625 gas at 23,171 bytes. Its best tested argument rotation brought weighted SWAP gas down from 1,569 to 1,503. In the shared version a rotation reduced SWAP gas from 1,305 to 1,287 but failed the individual-call gas check. The original stack convention won.

## Compiler changes and limits

- [Simplify.lean](../../formal/Adder/Simplify.lean) proves the complement identity bit by bit for a bounded word, a low mask of width `k` and `s + k ≤ 256`. The [Rust trial](../../src/simplify.rs) requires at least two distinct live slices of one word in a unit. Interning shares their NOT. It schedules independent switch inputs in hash order and preserves the equality tests needed to recognize switches.
- The measured scalar search competes the existing power-of-two stride encoder against a forced packed table on the factored graph. For a 16-byte stride the encoder folds the scale into the shift and mask. The stride must be no slower on each measured input when the packed candidate fits. All candidates must pass the project size limits and the workload checks. Those gas comparisons apply to the measured workload only.
- Shared scalar frames compete reversed and rotated argument orders and a reversed return order. The plan carries the order through the proof generator. Each candidate must strictly reduce executed SWAP gas summed across the linked call traces with workload weights, and no measured call may slow down against its matching convention. Search uses a common order across the stack frames. Measured leaf inlining credits the removed shared copy, reserves a small layout allowance and continues to charge every expanded node against the 2,048-node cap.
- [Rewrite.lean](../../formal/Adder/Rewrite.lean) compares the actual bytes of a literal hash slice to its prefix, replacement byte and suffix. Scratch reuse requires matching source words and byte indices. The scheduler restores overwritten spans, invalidates residency on calls and copies, and keeps only unchanged dominating bytes across both sides of a join. A low byte can be stored directly even at offset zero. This optimization targets literal hash spans. It does not infer arbitrary dynamic deltas between precompile inputs.
- The scalar trial removes neutral additions for bounded operands, removes neutral ORs and lowers eligible equality-to-zero tests to ISZERO. The stack pass moves a push after a complete run of dead slots and replaces a DUP of a tracked CALLDATASIZE with a second two-gas read and its witness.
- The generator splits large rewrite tries and batches their checked decisions. An initial Broadcaster proof build exposed private trie declarations sorted after their users. Fixing the generator's declaration order allowed the subsequent proof and audit to complete.

## Source, vectors and Foundry

The three pre-polish exports match the final `Export.graph` files byte for byte. Broadcaster and Falcon runtime comparisons also matched. SPHINCS produced identical runtime bytes before and after the anonymous section and Merkle-root renames. Re-emitting each winning layout with the final compiler reproduced its runtime, plan, rewrite, facts and IR byte for byte.

- **leanSPHINCS** matched the official verifier on 696/696 inputs, including 12 reverts. The two valid signatures returned one. On the full mixed corpus c-12 averaged 72,577 gas versus 59,409 for the official verifier. Valid-call gains do not generalize to that distribution.
- **Broadcaster** passed the 45 project vectors and Lean replay. The upstream comparison reports five expected differences encoded in [vectors.cjs](../../benchmarks/broadcaster/vectors.cjs). Adder accepts the inline-only proof and rejects bad padding, a trailing node, an integer with a leading zero and a value with a trailer. Foundry reads both proofs from [mainnet.json](../../benchmarks/broadcaster/mainnet.json), checks slots 2 and 5, and confirms a changed block hash raises `WrongHeader`. Slot 2 costs 209,839 execution gas in both Foundry and revm.
- **Falcon-512** passed 100 KATs (830,260–835,558 gas, mean 832,670.15), 5,000 differential cases (1,250 accepted and 3,750 rejected), basis and boundary checks and four source replays.

Run `adder build -j 2` before `forge test -vv --gas-report` in each benchmark. The tests deploy the generated Solidity library's creation code and check success and failure paths. The logged verifier execution gas comes from Foundry's last call, excluding fixture parsing. All ten tests passed (four SPHINCS, three Broadcaster, three Falcon). The two existing f7 Foundry tests also passed.

## Checks

The formal Lake build passed 97 jobs. The release workspace built successfully. The Rust suites passed 238 library tests, 63 binary tests, 100 differential seeds and five regressions. A separate three-argument, two-result frame fixture passed Lean verification with argument rotation and reversed returns together.

After rebuilding the high-level projects, both checked decoder offsets fell by exactly one gas for every length 0–32. The [bench](../../examples/highlevel/bench.py) now requires the tighter deltas of `62` and `92 + 3*(n % 4) - 3*(n // 4)`. All 71 same-policy comparisons passed with identical bytes and gas.

The runs used `LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2`, default optimizer parallelism and `-j 2` for each benchmark. Times are elapsed seconds for the final runs on this machine and include cache effects and concurrent work.

| Benchmark | Build | Verify | Fresh audit |
| --- | ---: | ---: | ---: |
| leanSPHINCS | 401.03 | 839.16 | 874.85 |
| Broadcaster | 112.45 | 82.65 | 158.51 |
| Falcon-512 | 57.70 | 37.21 | 118.25 |

All three projects passed `adder verify -j 2` and `adder audit -j 2` with only `[propext, Quot.sound]`. Each audit checked the compiled kernel type, ran `leanchecker --fresh AuditReplay` and passed both tamper checks (truncation and a changed first opcode). SPHINCS used 140 proof modules. The SHA-256 of each decoded runtime matched both logs.

| Project | SHA-256 |
| --- | --- |
| leanSPHINCS | `6e089bf534757e62541b1d7046449a9e9a29d084b4b50ce11040f2ef6b9c82bc` |
| Broadcaster | `e572d171979a09860b980b3f4ed67d1b0102b00d21ccb1748026c12d4ce8118f` |
| Falcon-512 | `5783f08e7d83420f8a36f86a8e53ed99c28afff5a0b0ea08fd9d594d99fff6a5` |

The diff is empty for `formal/Adder/{Lang,Plain,Evm}.lean` against `55f6ba9` and for `formal/Adder/Check.lean` and `build.rs` against `df6ec75`. The added-line scan found none of the prohibited tokens.
