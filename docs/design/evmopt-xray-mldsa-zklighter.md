# Pre-Wave-5b compiler audit on Osaka

At `5623b0b`, the largest measured win is restoring lazy spills when the default layout fails. This saves **104,597 gas** on today's unbounded ML-DSA seed and ties the verified bounded build byte for byte. For PLONK, Adder wins by **1,209 gas** because two fewer Modexp calls more than pay for its extra EVM work.

## Lighter batch 293213

I replayed the same 1,348 bytes from the [batch 293213 fixture](../../benchmarks/zklighter/Adder.toml) against the mainnet-key Adder runtime and the deployed runtime obtained from the pinned mainnet Solidity creation code. Both returned one. The repository's default GitHub key returns zero for that proof. See [key provenance](zklighter-bls12381-plonk.md).

The revm inspector recorded actual child gas used at `call_end` and the parent gas balance at each continuation after unused gas came back. Instruction totals reconcile to execution gas excluding transaction intrinsic and calldata charges.

| Component | Solidity calls | Solidity gas | Adder calls | Adder gas |
| --- | ---: | ---: | ---: | ---: |
| SHA-256 `02` | 9 | 1,908 | 9 | 1,908 |
| Modexp `05` | 6 | 13,692 | 4 | 9,128 |
| BLS12-381 G1 MSM `0c` | 4 | 223,668 | 4 | 223,668 |
| BLS12-381 pairing `0f` | 1 | 102,900 | 1 | 102,900 |
| **Inside precompiles** | **20** | **342,168** | **18** | **337,604** |
| Warm STATICCALL charges | | 2,000 | | 1,800 |
| Memory expansion | | 269 | | 1,422 |
| Other opcode costs | | 12,637 | | 15,039 |
| **EVM subtotal** | | **14,906** | | **18,261** |
| **Execution** | | **357,074** | | **355,865** |

For these payloads the precompiles consume 95.83% of Solidity gas and 94.87% of Adder gas. Gross STATICCALL costs are 344,168 / 339,404 with zero expansion at the calls. Peak memory is 85 / 380 words. Adder saves 500 + 4,064 in Modexp and spends 3,355 more on EVM logic.

### Where the extra 2,385 gas came from

I replayed the earlier 9,146-byte GitHub-key candidate (decoded SHA-256 `8e1826f9384b4aaf6088e9d4e4be40f4af6ce7a2ccefd4677eb5b56f3c7cfaa3`) against the final GitHub-key build. Both returned zero. The earlier static layout failed proof generation. The subsequent heap fences and frame changes took execution from 353,480 to 355,865, with **337,604 child gas in both**. The eight byte clamps already ran in both. The later View cleanup preserved the exported graph and the clamp shuffle guard preserved the final bytes.

The earlier build shared frames (5 static call sites versus 18, both executing 18 calls). The final build inlined calls and executed 4,621 instructions versus 4,061. The gas deltas by opcode, including expansion where charged, are CODECOPY +932 (13 more copies), DUP +705, ADD +567, SWAP +495, MLOAD +87, MSTORE −67, jumps and destinations −288, pushes −119, POP/NOT/SHL +73. Memory growth accounts for 67 of the net increase. These traces isolate the cost to layout but cannot price the fence and inlining independently.

## Full-block X-ray

I used the [S4 procedure](build-speed-s4.md#local-oracle) and local [evmopt at 7154fe5](https://github.com/msooseth/evmopt/tree/7154fe5598254c8c2ed95c2ee4d34d390aff9add). CFG blocks start at entry, JUMPDEST or after a terminator. The oracle cuts at destinations, control transfers and unsupported instructions, including CODECOPY and STATICCALL. Each distinct nonempty interior, including singletons, got one `evmopt --fork osaka optimize` run with a two-second process timeout. PUSH2 destinations use symbolic tags. I checked the echo and original byte count on every completion, mapped results to every occurrence and checked uniform revm PC visits within each interior.

| Metric | ML-DSA seed | PLONK mainnet |
| --- | ---: | ---: |
| Deployed bytes | 19,494 | 10,676 |
| Executable bytes | 16,582 | 10,676 |
| CFG blocks / executed / visits | 75 / 66 / 2,675 | 75 / 38 / 38 |
| Executed instructions | 358,581 | 4,621 |
| Oracle interiors / distinct / bytes | 83 / 76 / 16,469 | 119 / 82 / 10,520 |
| Completed / distinct / bytes | 62 / 55 / 2,833 | 103 / 66 / 4,097 |
| Timeouts / distinct / bytes | 21 / 21 / 13,636 | 16 / 16 / 6,423 |
| Gas in timed-out interiors | 1,026,288 | 9,865 |
| Improved sites / visits | 8 / 14 | 42 / 41 |
| Completed static gas | 3,131 → 3,024 | 5,128 → 4,583 |
| Completed bytes | 2,833 → 2,730 | 4,097 → 3,829 |
| **Net bytes saved** | **103** | **268** |
| **Gas saved × actual visits, summed** | **164** | **539** |
| **Share of end-to-end gas** | **0.0144%** | **0.1515%** |

ML-DSA ends executable code with JUMP at `40c5`. The last 2,912 bytes are ROM starting at `40c6`. The 22,996-byte seed reaches the kernel through the adapter. The kernel alone costs 1,129,508 gas and the adapter adds 11,514. The X-ray covers only the kernel. Both PLONK keys gave the same oracle totals. The 539 gas is 2.95% of Adder's EVM subtotal. **No completed interior in either benchmark reduced its MLOAD or MSTORE count.**

Savings are local suggestions before relocation, proof checks and replay. A timeout leaves the saving unknown. In particular **90.86% of ML-DSA kernel gas** and **54.02% of PLONK EVM gas** lie in timed-out interiors. The completed results cannot establish an optimization ceiling.

### ML-DSA patterns

| Interior PCs (hex) | Change | Net bytes saved | Seed gas saved |
| --- | --- | ---: | ---: |
| `1637`, `1bb8` | Pop dead lanes first, replace PUSH32 all-ones with PUSH0 NOT and reorder decrement | 69 | (8 + 11) × 4 = 76 |
| `0199` | Remove eight PUSH0 XOR identities and reorder packed byte swaps | 18 | 46 |
| `1116` | Drop dead words early instead of repeated SWAP1 POP | 10 | 27 |
| `32f4`, `007e`, `0264`, `3fe1` | Shorter shuffles and literal reuse | 6 | 15 |

The seed executes 6,008 MLOADs and 4,798 MSTOREs, including array accesses. At `0264` the optimizer removes just the SWAP1 after DUP1, leaving the spill traffic intact. At `0199` it keeps the stores and reloads too. The hot interiors `13e8`, `167d`, `1a24` alone cost 166,144 + 214,912 + 159,488 gas. All three timed out, as did the 84-visit Keccak interiors `34fa`, `380f`, `3cb9`.

### PLONK patterns

| Interior examples | Change | Sites | Net bytes saved | Proof gas saved |
| --- | --- | ---: | ---: | ---: |
| `08ff`, `09bc`, … | SHA return, `DUP2 PUSH0 ADD MLOAD SWAP2 SWAP1 SWAP1 POP DUP1` → `DUP1 SWAP2 MLOAD SWAP2` before the tag | 8 | 40 | 104 |
| `183c`, `1fad`, `244c`, `25e6` | MSM return, consume the lane-zero pointer directly with MLOAD | 4 | 28 | 76 |
| `08f4`, `1831`, … | Shorter call setup, e.g. `PUSH1 20 DUP2 SWAP4 SWAP1 SWAP3` → `DUP1 SWAP3 PUSH1 20 SWAP3` | 13 | 13 | 39 |
| `097f`, `0f7f`, `1054`, `1108` | Simplify buffer stores, clamp operands and padded literals | 4 | 87 | 113 |
| `20b2`, `2551`, … | Remaining live sites, including redundant DUP/POP trains | 12 | 101 | 207 |
| `02a5` | Longer revert literal saves 6 static gas | 1 | −1 | 0 |

### What to try next

As a separate diagnostic I split only timed-out interiors into consecutive windows of at most 32 instructions and applied the same checks and timeout. Window boundaries change stack constraints. These figures are **excluded** from the full-block tables.

| Windows | Tested | Timed out | Improved | Net bytes | Weighted gas |
| --- | ---: | ---: | ---: | ---: | ---: |
| ML-DSA | 188 | 1 | 23 | 53 | 2,692 |
| PLONK | 105 | 7 | 21 | 75 | 214 |

* ML-DSA's best lead is the shuffle at `1b03` inside `1a24`. Replacing `DUP1 SWAP2 ADD SWAP1 SWAP6 SWAP1 SUB` with `DUP1 SWAP7 SWAP2 ADD SUB` saves 6 × 256 = 1,536 gas in the probe. Five `PUSH1 02 MUL` → `PUSH1 01 SHL` sites account for 728 more. Check the loop scheduler and available proof rules before investing in a general rewrite. The one-shot SWAR cleanup and spill counts alone look much less persuasive.
* PLONK's repeatable target is the checked precompile return sequence (180 gas across SHA and MSM). Six smaller windows also save 14 each around zero-offset MSTOREs. Preserve the recognized clamp and call witnesses. The unused revert path is noise. No oracle rewrite was installed.

## Automatic spill retry

Only an eligible stack failure with `places == 0` enters the retry path. Keep 15 (12 on failure), compare 16 for loops or 17 otherwise, then compare 32 with `Structured::prefer`. The last candidate enables deferred spills, bottom-frame parking and the existing hot-turn competition with eager layouts. Successful defaults pay for no additional trial. The wide-loop test compares linked bytes against explicit 32, checks cost against 15 and 16 and executes two turns in revm.

I used isolated copies of [ML-DSA](../../benchmarks/mldsa/) with `bounded_layout = false`, release compilers before and after the patch, `adder build -j 1 --opt-jobs 2 --no-cache` and Forge on Osaka. The historical row changes the benchmark source to reproduce the [original regression](mldsa-fireblocks.md), keeping the same compiler comparison.

| Benchmark source | Kernel bytes | Kernel seed gas | Seed including adapter | Saved |
| --- | ---: | ---: | ---: | ---: |
| `03885f8` | 17,267 → 14,958 | 1,401,317 → 1,252,148 | 1,415,642 → 1,266,473 | 149,169 |
| `5623b0b` | 20,303 → 19,494 | 1,234,105 → 1,129,508 | 1,245,619 → 1,141,022 | 104,597 |

Both patched builds passed 15/15 Forge tests. The historical build returned to 173,624,493 gas across 100 KATs. The current kernel matches the verified bounded bytes (SHA-256 `4d298834cf6348d18fb7c514899a4091f885df88533427a62b018dd5af6ad268`) and costs 160,241,496 gas over 100 KATs. There is no win over the existing pin. I left the manifest and verified artifacts unchanged.

An additional diagnostic build of unbounded ML-DSA with `ADDER_VERIFY_IR=1` fails on both the untouched and patched compiler at `src/words.rs` after sharing, before flattening or layout (`wrong operand kind at node 72, expected scalar`). The ML-DSA measurements above use normal release builds. The selector fixtures and mainnet PLONK build passed the extra IR checks.

## Selector-local precompiles

For the [reported dispatcher](zklighter-bls12381-plonk.md), allowing the call to stay on a side was insufficient. The next buffer reservation depended on the previous call through the scratch cursor. Also, separating return choices from guarded status checks could force a shared call before dispatch.

* Leaf dispatchers with fixed zero-initialized buffers can reserve them in source order ahead of the calls, sharing scratch beyond all inputs. General dynamic reservations keep their fences. Some input preparation can still run before the selector.
* `LOp::Pre` covers words, calldata, memory and byte prefixes. There is no separate `PreMem`. Group status and result lanes at their common enclosing region. Calls consume scratch atomically. They can pass reads, other calls using the same scratch and independent array stores. Unknown aliases, conflicting writes, allocations, copies, loops and scratch hashes block movement.
* Group guarded results even with literal ABI padding. Join the guarded status before testing requirements in source order, as the existing array proof expects.

The permanent `@[external]` fixture exposes SHA-256, Modexp and BLS pairing. With `abc` as SHA input, the old optimized trace executed `05 → 0f → 02`. Invalid pairing input burned nearly all forwarded gas even though the digest came back correct.

| Digest build | Before | After | After, child calls |
| --- | ---: | ---: | --- |
| Fast | 16,494,987 | 1,606 | 1 × SHA-256 (72 gas) |
| Optimized | 16,494,799 | 1,512 | 1 × SHA-256 (72 gas) |

With IR checks enabled, `adder build`, `adder test` and `adder verify` passed on the three-method fixture (3/3), the two-method equal-width variant (2/2) and the original six-method dispatcher (9/9, including SHA lengths 0, 3, 32 and 33). Across all 28 fast and optimized replays, each trace had exactly one child at the expected address and the expected return bytes. Each verification passed both tamper checks. Reproduce the permanent regression with `ADDER_VERIFY_IR=1 cargo test --release --test project precompiles_run_only_in_the_selected_method -- --ignored --exact`.

## Checks

`cargo test --lib --quiet` passed 242 tests. `make -C examples/highlevel bench` passed its byte, output and gas assertions. A fresh mainnet PLONK build matched the verified 10,676 bytes. The protected diff is zero for `formal/Adder/{Lang,Plain,Evm}.lean` against `55f6ba9` and for `formal/Adder/Check.lean` and `build.rs` against `df6ec75`. No proof or checker changes.
