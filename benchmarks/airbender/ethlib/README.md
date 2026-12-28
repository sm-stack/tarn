# Airbender in a frame of EthLib

[The theorem](Composition.lean) · [Premises on the satellite](Satellite.lean) · [The scan](Guarded.lean) · [What it refuses](Negative.lean)

`Verified.bytecode` says what the runtime of Airbender returns under Tarn's
own EVM. This package says it for the
[EthLib interpreter at 8af1eef](https://github.com/ethereum/EthLib/tree/8af1eef8b3de9fdff4fffbb64de9d969cf6f5b9e),
at Osaka:

```lean
theorem AirFrame.frame_result
    (eth : Osaka.Executes msg s u g z) (code : Verified.code = bytes msg.code)
    (satellite : ArtifactSat0.code = bytes callee)
    (hosted : Hosted sat callee (start msg s u g) z)
    (success : z.error = none) :
    ∃ ws, verify.asWords (input msg) = .ok ws ∧ bytes z.output = wordsBytes ws
```

A frame that runs the 21,290 bytes of Main and ends without an error has
returned the words that the Lean function `verify` computes on the frame's
calldata and value. Contrapositively, where `verify` reverts no frame
succeeds. Hashes are EthLib's Keccak-256 and not a parameter.

## Premises

- `eth`: the frame ran in EthLib, from any state and with any gas.
- `code`: the frame runs these bytes. `satellite` names the 22,153 bytes of
  the satellite. Their digests are [below](#the-two-runtimes).
- `hosted.code`: at each call that Main makes, the account
  `0xb565f1bda372a69158b97e2d0445f839daf52786` has the satellite's code. This
  is asked at the calls and not derived from the state at the start.
- `hosted.map`: the transaction does not map that address to a precompile.
- `success`: the frame ended without an error. No bound on gas is asked, since
  Main reverts where a call of the satellite fails.

## The two runtimes

| Runtime | In the theorem | Bytes | SHA-256 |
|---|---|---:|---|
| Raw Main | `Verified.code` | 21,290 | `16cbd244c94cc6fe3ad67786c95e327d61fa4387700d5c5c7e2e453cdbbea575` |
| Satellite | `ArtifactSat0.code` | 22,153 | `9e1f235502e5189ba4d21de0359c41f649a72f3aa38b8671bdb3602a8fb21146` |

The digests are of the raw bytes in `.tarn/out/airbender.hex` and
`.tarn/out/sat_0.hex`. The theorem names the bytes, not the digests.

## What it does not say

- The statement still names the Lean source `verify`, the runtime and the
  types `Call` and `Chain` of Tarn. It drops `Machine.lean`, not the source.
  The compositions of `lean-sphincs-160` and `lean-xmss-160` say more: they
  end at an upstream specification.
- It does not say that `verify` is the upstream Airbender protocol, or that the
  protocol is sound. The [ArkLib bridge](../bridge/README.md) has the
  component identities that are proved. The two packages are not joined.
- A frame that fails is outside it, out of gas included. So is whether a valid
  proof is accepted with a given amount of gas.
- It starts at the frame, after message setup. EthLib's `processMessage`, the
  transaction, the deployment and the wrapped adapter are outside.

## How it is proved

`Osaka.successful_run_agrees` carries `Verified.stock` over to EthLib once
`Matching` and `Discipline` hold for each frame that the run visits.

1. `guarded` reads Main once. Each STATICCALL has to follow
   `PUSH20 satellite, PUSH0, NOT` and be followed by a jump over
   `PUSH0, PUSH0, REVERT`, and no EXTCODECOPY may be in reach. Main has two
   such calls. `guarded` is proved sound for every step of EthLib.
2. `flowCode` of the EthLib bridge reads the 2,377 bytes of instructions at the
   head of the satellite and finds no call. Its table is found while the module
   is compiled, by code that is not trusted, and the kernel runs the pass.
3. Both passes are one `decide +kernel` each. No frame of EthLib is evaluated.

`Negative.lean` has nine codes that `guarded` refuses, among them a call of
another account, one with less gas, one without the revert and a jump onto
the call.

## Reproduce

From the repository root, one Lean process at a time:

```sh
export LEAN_NUM_THREADS=1
bridges/ethlib/fetch.sh
(cd benchmarks/airbender && tarn build)
make -C benchmarks/airbender check-composition
```

The target runs `lake build Composition` and then `leanchecker` on `Guarded`,
`Satellite`, `Composition` and `Negative`. `leanchecker` replays these four
modules and takes their imports as compiled. `tarn audit` replays the
contract's own proof. Neither `make check` nor CI runs this package.

| Step, with the imports already built | Wall time | Peak RSS |
|---|---:|---:|
| `lake build Composition` | 24 s | 2,396 MB |
| `leanchecker Guarded` | 3 s | 1,289 MB |
| `leanchecker Satellite` | 3 s | 336 MB |
| `leanchecker Composition` | 12 s | 2,148 MB |
| `leanchecker Negative` | 2 s | 349 MB |

`#guard_msgs` holds `frame_result` to
`[propext, Classical.choice, Quot.sound]`. `Classical.choice` comes from
EthLib and its bridge. The contract's own proof does not use it.
