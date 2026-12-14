# Wave 2b · Readable Lean on Osaka

The starting point is `83f63e4`. Gas below counts direct Osaka revm execution, excluding intrinsic gas, calldata and deployment. Runtime size is in bytes. The bytecode theorem relates execution to the Lean entry with chain-supplied hashes. It does not prove the cryptographic algorithms or a gas bound.

## Osaka results

| Runtime | Before gas / bytes | Wave 2b gas / bytes | Reference gas |
| --- | ---: | ---: | ---: |
| Broadcaster compact | 224,671 / 3,150 | 217,561 / 4,024 | 796,502 Solidity |
| Broadcaster automatic | 206,105 / 5,909 (unverified b-1) | 217,561 / 4,024 | 796,502 Solidity |
| Falcon-512 fast, KAT 16 | 949,720 / 3,728 | 947,727 / 3,742 | |
| Falcon-512 release, KAT 16 | 862,806 / 4,889 | 860,708 / 4,899 | |
| leanSPHINCS release, key0_0 | 70,609 / 22,640 | 71,194 / 23,667 | 81,822 official, 70,681 ZeroDev |
| leanSPHINCS release, kat | 70,596 / 22,640 | 71,181 / 23,667 | 81,770 official, 70,668 ZeroDev |

Solidity uses **3.66× as much execution gas** as Broadcaster (936,558 vs 357,617 including transaction costs). Automatic placement retains the shared frames. The current planner excludes helpers with revert requirements or nested loop effects, so it did not reproduce the older inlining result. I stopped a separate experiment removing the frame annotations on `item` and `compact` when the Lean export reached a 21.6 GiB memory footprint. Falcon improved by 2,098 gas in release and 1,993 in fast mode.

On valid signatures, leanSPHINCS saves **12.99% and 12.95%** against the official verifier. It costs **513 gas more** than ZeroDev on each and has 909 bytes of EIP-170 headroom. The improvement is specific to valid inputs. Across all 696 differential cases, including invalid signatures, outcomes matched with 12 reverts and mean gas was 72,609 vs 59,409 official.

## What changed

| Contract | Before | After |
| --- | --- | --- |
| Broadcaster | `let child := choose branch scan.2 path.1` | `let child := if branch then scan.selected else first.stop` |
| Broadcaster | `if a.1 == 0 then revert! 12` | `let some found ← walk accounts accountKey state \| revert! MissingAccount` |
| Falcon | `require! !(sign && !mag)` | `require! !(negative && mag == 0)` |
| Falcon | `choose (r > 6144) (Falcon-r) r` | `if r > 6144 then Falcon-r else r` |
| leanSPHINCS | `choose side other node` | `if right then sibling else node` |
| leanSPHINCS | `wand (wand o0 (wand o1 o2)) …` | `firstSum == 340 && secondSum == 340 && thirdSum == 340 && …` |

The starting Falcon already used `for i in [0:512]`. Its packed tables and modular arithmetic are unchanged. A per-group reverting check passed the vectors but failed proof generation before loop 49. Counting valid groups and requiring all 32 passed the proof.

The three entries use `[CallCtx]`. The opt-in `Adder.Surface.WordOps` scope gives Nat indices and packed words EVM arithmetic while leaving Lean comparisons and Boolean operators intact. Typed ABI values use `U256`, `Bytes32` and `Address`. The reader specializes shared context helpers with a kernel-checked equation and preserves local bindings in long hash chains. The regression in `Adder.PreludeTest` calls a reverting record helper before a loop.

## Where the gas went

**Broadcaster.** The benchmark is `mainnet-slot-2` with nine account nodes and seven storage nodes. The Solidity wrapper used 796,502 execution gas and 936,558 transaction gas. Lean and Adder bytecode passed all 45 vectors in both builds, comparing the returned word or a revert. The new custom errors change revert data. As in b-1, 40 outcomes match Solidity. Adder follows the embedded child in `inline-only` and rejects `bad-padding`, `trailing-node`, `integer-zero-prefix` and `value-trailer`. The reader accepts three shared reverting helpers. The RLP decoder also has an inline form for guarded paths. `Surface.readScalar` centralizes the shift bound proof after the caller checks the RLP length. The optimizer now drops bounds that would need separate branch certificates at a joined loop stop.

**Falcon-512.** Both layouts passed 100 KATs, 5,000 differential cases (1,250 accepted), 512 basis and inverse checks, 512 monomials, boundary and rejection tests and four Lean replays. Release gas across the 100 KATs ranged from 859,846 to 865,352.

**leanSPHINCS.** Both original signatures returned one. The official and ZeroDev runtimes measured 11,582 and 23,198 bytes. The initial bounded build used 5,879 bytes and 105,249 / 105,240 gas. Specializing the sixteen possible WOTS+ lengths with `Adder.uptoFrom` brought that to 81,921 / 81,914 gas with shared helpers. Removing the bounded setting and simplifying the parent test gave 79,731 / 79,722. The remaining saving came from expanding WOTS+ chains and FORS trees inside their shared callers, with the checksum and leaf address bound before the endpoints. This gives the compiler access to constant indices and common hash suffixes.

The initial parent test emitted two redundant equality nodes per selection condition. A proved rewrite now feeds the masked bit directly to both selections. The backend uses one conditional fork to order the two children. The emitted IR folds endpoint addresses, byte offsets (4, 22, 40, …), digit shifts (252, 248, 244, …), tree offsets and digest shifts (246, 236, …). The earlier c-8 graph pipeline also used a separate prefix multiplication pass.

## Verification

Every row passed `adder verify -j 2` and `adder audit -j 2` with `[propext, Quot.sound]`, both tamper checks and independent kernel replay. The supplied runtime matched the proved bytes in every audit.

| Runtime | Proof modules | Runtime SHA-256 |
| --- | ---: | --- |
| Broadcaster, both release settings | 9 | `b4054304eca2032207f305ead51140e098f70df6d0f0cdbeff73f6ca8cea3fd9` |
| Falcon fast | 3 | `479b33eba4a46f29238962f7b2edb302252dbc4b19e01a1d39febbdb5ea45b02` |
| Falcon release | 7 | `777952eab9056c68bb680a6b59b10bb9af5d48011555cb654951d7ada273a2e2` |
| leanSPHINCS release | 35 | `0283227c32aa22cd62b1cd5b15270be0d66a76cebc960c97e508f942ccc59fd1` |

`make test` passed (297 passed, 25 ignored). `lake build Adder.PreludeTest` passed in `formal`. The diff against `55f6ba9` for Lang, Plain, Evm and Check is empty.

## Reproduction

Build the release tools at the repository root with `make build`. With `target/release` on PATH, run `adder build -j 2` from each project directory (add `--fast` for Falcon fast, remove the Broadcaster `[build]` section for automatic placement), then `adder verify -j 2` and `adder audit -j 2`. Use `make vectors bench` for Broadcaster and `make vectors` for Falcon after preparing the upstream fixtures per their Makefiles. The SPHINCS manifest embeds the two original selector-prefixed calls as selector and argument words. Use `adder profile` for the selected runtime. The additional 696-case comparison used `evmrun diff` with the local c-8 corpus.

Historical comparisons come from [Broadcaster b-1](broadcaster-b1.md), [c-9](compiler-opt-c9.md) and [c-10](completeness-c10.md).
