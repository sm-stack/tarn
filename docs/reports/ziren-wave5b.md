# Wave 5b · Ziren CompactShrink

[Surface source](../../benchmarks/ziren/src/Main.lean) · [Reproduction](../../benchmarks/ziren/README.md) · [Osaka receipts and trace totals](../../benchmarks/ziren/osaka.json)

Wave 5b fits in two contracts. It saves 2,212,576 raw deployment gas and
10,080 runtime bytes over c-8, but spends 828,796 more gas per proof in
either encoding. OPSuccinct costs 14.01× as much to deploy for raw calls
and 13.63× for Mode 3. It still executes both faster.

## Osaka comparison

Each pair is raw / Mode 3. Execution excludes the 21,000 base and calldata
charges. Deploy sums separate transaction receipts, including initcode,
code deposit and the deterministic deployer calls. The Adder counts exclude
the separate Mode 3 wrapper from the satellite column and include it in
Mode 3 deployment and bytes.

| Verifier | Execution gas | Deploy gas | Runtime bytes | Satellites |
|---|---:|---:|---:|---:|
| c-7 original | 11,598,892 / 11,942,482 | 11,175,925 / 11,462,798 | 51,183 / 52,255 | 2 |
| c-7 rebuilt with c-8 | 11,679,026 / 12,022,616 | 12,223,413 / 12,510,286 | 56,051 / 57,123 | 2 |
| c-8 | 11,420,977 / 11,764,567 | 12,532,344 / 12,819,217 | 57,489 / 58,561 | 2 |
| OPSuccinct | 10,580,055 / 10,790,610 | 144,547,894 / 144,547,894 | 658,679 / 658,679 | 48 auxiliaries |
| **Wave 5b** | **12,249,773 / 12,593,363** | **10,319,768 / 10,606,629** | **47,409 / 48,481** | **1** |

The original c-7 row is from [osaka-z2.json](../../benchmarks/ziren/baselines/osaka-z2.json)
under `c-7`. The [standalone c-7 run](../../benchmarks/ziren/baselines/osaka-c7.json) is also retained. The [c-8 record](../../benchmarks/ziren/baselines/osaka-c8.json) contains the
second c-7 row, c-8 at top level and OPSuccinct under `stock`. OPSuccinct
integrates transport and deploys 49 runtimes including three constructor
children. All historical figures come from those files.

Raw execution is 7.26% above c-8 and 15.78% above OPSuccinct (+1,669,718).
Mode 3 is 7.04% above c-8 and 16.71% above OPSuccinct (+1,802,753).
These are measurements of one real CompactShrink proof. The same proof
drives profile-guided layout selection.

| Wave 5b transaction | ABI bytes | Calldata gas | Total gas incl. 21,000 | Below Osaka cap of 2²⁴ by |
|---|---:|---:|---:|---:|
| Raw | 206,852 | 3,174,224 | 15,444,997 | 1,332,219 |
| Mode 3 | 181,636 | 2,835,220 | 15,449,583 | 1,327,633 |

ZeroRuns saves 339,004 calldata gas, spends 343,590 extra execution gas
and adds 4,586 to the transaction. Both receipts exceed the EIP-7623 floor.
The wrapper forwards exactly the raw ABI bytes in one STATICCALL. Main
makes nine STATICCALLs to the same satellite in either case, six to route
6 and one each to 64, 85 and 103.

## Where the gas went

The revm opcode totals reconcile with both Anvil receipts after removing
base and calldata charges. Forge's named execution and deploy logs match
those measurements. Forge adjusts the warm deployment-time EXTCODEHASH
by 2,500 gas for the cold pin in the separate Main deployment transaction.

| Opcode group | Raw gas | Mode 3 gas | Raw change vs c-8 |
|---|---:|---:|---:|
| PUSH, DUP, SWAP, POP and copies | 6,711,345 | 6,951,177 | +461,029 |
| Arithmetic and remaining operations | 4,204,393 | 4,256,448 | +216,125 |
| Control flow | 817,504 | 862,462 | +138,325 |
| Memory loads, stores and size | 293,411 | 297,556 | +15,717 |
| Keccak | 219,720 | 219,720 | 0 |
| Calls | 3,400 | 6,000 | −2,400 |

In raw execution PUSH instructions alone cost 2,450,334 gas, DUP costs
2,051,079 and SWAP costs 1,946,310. The largest individual opcode is
PUSH1 with 422,326 executions costing 1,266,978 gas. The trace identifies
where the regression appears. This run changed both source and compiler,
so it cannot isolate the effect of any one optimization.

## Deployed code

SHA-256 covers decoded runtime bytes. Both Adder runtimes match their
generated Lean literals, and Main also matches the literal in Statements.

| Runtime | Bytes | Deploy gas | SHA-256 |
|---|---:|---:|---|
| Main | 23,543 | 5,140,682 | `7534873380445ea6caa7de61fa24aa62278096b60fdb61468e9b615b5687231e` |
| sat_0 | 23,866 | 5,179,086 | `0a8fca039a3a8ce79c85f9e170c7123cb3dbeb67dfc468b602f634949692081d` |
| ZeroRuns (outside proof) | 1,072 | 286,861 | `4d10f4384b9878c41288c8e6837c1cd8b6174b566fb60ec98b8055c44404448f` |

Main's constructor checks EXTCODEHASH at
`0x0c01dc72d770da07dbbd29bee86e1ef47c9b36f5` against
`0xf710bff67a447005d77a5cdcfffaf829fa1fd4fce61e76c4a7dacfffbd739409`.
Forge first redeploys Main successfully via CREATE, then replaces the
satellite code and checks that the same initcode fails. This avoids a
false positive from a CREATE2 address collision.

## Source and compiler

The [profile](../../benchmarks/ziren/src/Params.lean) fixes the ABI, program
root, wire offsets and dimensions. The arithmetic uses KoalaBear with
p = 0x7f000001 and X⁴ = 3. The [entry](../../benchmarks/ziren/src/Main.lean)
checks the packet, public output, GKR, AIR, jagged PCS and WHIR. The
[manifest](../../benchmarks/ziren/Adder.toml) selects the frame boundaries.
The Solidity adapter reconstructs the raw call for Mode 3.

The manifest lists 92 frame boundaries. With 200 optimizer runs and
automatic splitting, the release build searched three sets of six layouts
and selected inlining that saved 892,689 gas over the fast test layout.
The 46,867-byte object became 47,409 bytes after splitting. Two candidate
proofs failed generation at rewrite 10/13, where SHR operands `[4, 10]`
did not match `[4, 8]`. The build fell back to the reported layout.
This array bundle uses `Adder.GenBundle`. The scalar balanced proof tree
is a different path. The log gives no per-pass counts for lazy spilling
or individual peepholes.

Three issues blocked the port on `414ab7c`.

- The Lean reader's tag attribute rejected manifest frames defined in
  imported modules. A label extension supports those declarations. Pure
  Surface helpers also needed independent normalization and equality
  proofs to avoid inlining their arithmetic into callers. The generated
  proof wrappers are noncomputable. The source remains executable.
- The IR validator rejected an array projection kept live for loop
  failure ordering as a scalar result. The compiler now passes those
  extra roots to ordering separately. The existing failing-array-loop
  regression reproduced this with `ADDER_VERIFY_IR=1`.
- Literal bounds caused the kernel to reduce nested AIR loops during
  elaboration. The bounds in Params add a runtime word masked by zero.
  Using calldata length everywhere made the arithmetic depend on the
  call and prevented partitioning. Independent frames use a local value
  or array length. WHIR needed explicit boundaries for the out-of-domain
  transcript and for reads before in-place updates. In the chip transcript
  only the digest and cursor need conditional updates. Branching over the
  array continuation also caused the loop proof generator to refuse it.

## What the checks cover

For every modeled call `cd` where `cd.chain.codeAt` at the pinned address
equals `ArtifactSat0.code`, Lean proved the following result in `Verified.bytecode`.

```lean
Adder.Runs cd Verified.code (Adder.Outcome.of (verify.asWords cd))
```

This covers successful returns and reverts. The satellite proof establishes
its own entry semantics and four dispatch lemmas. Main uses them under
the code pin. The model takes hashing from the chain and does not bound
physical memory or gas. The claim is source-to-runtime correspondence.
It leaves STARK soundness, the Solidity transport and deployment outside
the theorem.

- Native Lean accepted the raw proof and reconstructed it byte for byte
  from Mode 3. It rejected 16 raw mutations and four forwarded mutations.
  The independent decoder rejected four malformed transports.
- Arithmetic parity covered 49 edge products and 10,000 seeded products.
  WHIR parity covered 81 fixture rows, 81 maximum-value rows, 2,592 seeded
  rows and 14 corrupted terminal slots.
- Both Adder manifest cases passed in revm. All five Forge tests passed
  with gas reporting. Forge and Anvil each checked both valid calls and
  all 24 reverts on the release bundle.
- The disposable [tamper harness](../../benchmarks/ziren/tamper.py) caught
  11 changes across the two runtime files, manifest sizes, addresses,
  hashes, missing or empty satellite information and a satellite supplied
  as Main.
- The Lean library build passed 97 jobs. With `ADDER_VERIFY_IR=1`, all
  312 Rust library and binary tests passed, as did the imported-frame
  project regression. The only compiler edits are in `formal/Adder/Read.lean`,
  `src/main.rs`, `src/words.rs` and `src/project/smoke.rs`.

## Verification and timing

All four commands passed on Lean 4.33.0 with `LEAN_NUM_THREADS=2`,
`CHECK_JOBS=1` and `CARGO_BUILD_JOBS=2`. Wall times are from one local
run on trunk `414ab7c` plus this change. The library and source export
were warm. The release build followed the fast tests and could reuse
their layout. Native test compilation overlapped part of verification.

| Command | Wall seconds | Result |
|---|---:|---|
| `adder test` | 84.43 | Valid proof at 13,142,462 gas and missing packet at 93 gas |
| `adder build -j 2` | 598.79 | Optimized Main and one satellite |
| `adder verify -j 2` | 647.03 | 16 satellite and 32 Main proof modules |
| `adder audit -j 2` | 474.43 | Compiled type check and fresh kernel replay |

Audit reused proof generation and ran `leanchecker --fresh AuditReplay`
over the full import closure. Its 71 direct imports include all 48 proof
modules, 21 source modules, Planned (including Main) and Statements.
The compiled theorem matched both runtime byte strings under the pin.
Only `[propext, Quot.sound]` were reported. Both instruction table checks
passed for empty code and a first opcode replaced by INVALID. The statement
SHA-256 is `852d6daf317aad16f1cdb28591c2c18333180c141082d81813b4fdd62c404fd7`.

**Zero protected-file diff.** Git found no changes in
`formal/Adder/{Lang,Plain,Evm}.lean` against `55f6ba9` or in
`formal/Adder/Check.lean` and `build.rs` against `df6ec75`.
The audit source scan passed for 22 project files and four core files.
