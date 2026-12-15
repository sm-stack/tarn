# Stage b-1 · Ethereum storage proofs on Osaka

[Lean verifier](../../benchmarks/broadcaster/src/Main.lean) · [Solidity wrapper](../../benchmarks/broadcaster/Reference.sol) · [Reproduction](../../benchmarks/broadcaster/Makefile)

## Scope and provenance

The benchmark calls the internal helper [ProverUtils.getSlotFromBlockHeader](https://github.com/openintentsframework/broadcaster/blob/5963b463446797461491b3262172f91e4214c11c/src/contracts/libraries/ProverUtils.sol#L69) through a one-function external wrapper. The upstream revision is `5963b463446797461491b3262172f91e4214c11c`. This revision has chain-specific provers, including Optimism's `ChildToParentProver.verifyStorageSlot`. There is no separate `BlockHashProver` source. The caller supplies a trusted block hash. Neither implementation establishes finality or performs the surrounding cross-chain messaging protocol.

Both runtimes accept selector `0xcfe3a354` for `getSlotFromBlockHeader(bytes32,bytes,address,uint256,bytes,bytes)` and return one `bytes32`. The last two arguments are RLP lists of strings containing encoded nodes. The verifier authenticates the entire header, reads field 3, walks the account trie with Keccak of the packed 20-byte address, reads field 2 of the four-field account, then walks the storage trie with Keccak of the 32-byte slot. A missing account reverts. A proven missing slot returns zero.

Forge 1.7.1 compiled the original sources with solc 0.8.30, via IR and 200 optimizer runs. Upstream targets Prague. A second compilation targeted Osaka. Creation and deployed bytecode agree outside their 53-byte metadata suffixes. The gitlink pins OpenZeppelin to `68e4095c1de9853ae264852178c4466a3046323e`. Forge warns that upstream's foundry.lock lists `5eb047a` instead. The comparison uses the checked-out gitlink and npm lockfile's `@eth-optimism/contracts` 0.6.0. OpenZeppelin RLP handles the header, account and scalar. Optimism's Lib_SecureMerkleTrie, Lib_MerkleTrie and Lib_RLPReader handle the proofs.

## Osaka measurements

[Harness](../../benchmarks/broadcaster/measure.cjs) uses a fresh Osaka Anvil and the deterministic deployment proxy at `0x4e59b44847b379578588920ca78fbf26c0b4956c` with zero salt. It checks deployed bytes against each build. The CREATE2 figures include the factory transaction, init code and code deposit. Execution gas comes from Osaka revm. The harness checks every Anvil receipt against `21000 + max(exec + 4t, 10t)`, where t counts zero bytes once and nonzero bytes four times. The EIP-7623 floor binds on some early reverts. Both Solidity builds gave the same numbers. Each row uses one ABI encoding shared by all implementations. Depth counts supplied account/storage nodes.

| Metric | Solidity | Adder |
|---|---:|---:|
| Runtime bytes | 6,186 | 3,150 |
| CREATE2 transaction gas | 1,392,390 | 735,707 |

| Case | Depth | Solidity exec | Adder exec | Solidity tx | Adder tx |
|---|---:|---:|---:|---:|---:|
| mainnet-slot-2 | 9/7 | 796,502 | 224,671 | 936,558 | 364,727 |
| mainnet-slot-5 | 9/7 | 777,481 | 225,409 | 919,705 | 367,633 |
| ethereum-10128554 | 9/2 | 590,238 | 156,408 | 685,394 | 251,564 |
| ethereum-9561476 | 8/2 | 551,551 | 142,579 | 643,815 | 234,843 |
| ethereum-9574620 | 9/2 | 589,044 | 156,211 | 682,344 | 249,511 |
| ethereum-9747805 | 10/2 | 626,190 | 169,849 | 720,470 | 264,129 |
| ethereum-9868604 | 8/2 | 552,764 | 142,619 | 647,768 | 237,623 |
| ethereum-9496454 | 8/1 | 512,910 | 128,866 | 602,778 | 218,734 |
| ethereum-9567705 | 8/5 | 676,140 | 183,956 | 797,588 | 305,404 |
| arbitrum-207673361 | 8/1 | 508,271 | 128,190 | 596,843 | 216,762 |
| arbitrum-208802827 | 8/1 | 508,271 | 128,198 | 596,783 | 216,710 |
| taiko-9893 | 3/1 | 313,611 | 59,997 | 359,467 | 105,853 |
| taiko-1581 | 3/1 | 307,833 | 59,532 | 350,729 | 102,428 |
| shallow | 1/1 | 236,257 | 32,061 | 271,649 | 67,453 |
| encoded-zero | 1/1 | 236,493 | 32,685 | 271,897 | 68,089 |
| full-word | 1/1 | 238,253 | 32,739 | 274,205 | 68,691 |
| embedded | 1/3 | 290,171 | 49,933 | 327,039 | 86,801 |
| child-31 | 1/3 | 290,701 | 50,567 | 327,893 | 87,759 |
| child-32 | 1/3 | 291,526 | 50,548 | 328,754 | 87,776 |
| extension-even | 1/3 | 292,870 | 51,017 | 330,250 | 88,397 |
| missing-leaf | 1/1 | 213,226 | 32,258 | 248,618 | 67,650 |
| missing-extension | 1/1 | 191,109 | 32,739 | 226,513 | 68,143 |
| missing-branch | 1/2 | 230,238 | 46,394 | 266,942 | 83,098 |

<details>
<summary>Reverts and divergent outcomes</summary>

| Case | Solidity outcome | Adder outcome | Solidity exec | Adder exec | Solidity tx | Adder tx |
|---|---|---|---:|---:|---:|---:|
| oversize-value | Revert | Revert | 237,211 | 32,650 | 273,187 | 68,626 |
| empty-proof | Revert | Revert | 170,954 | 27,662 | 205,774 | 62,482 |
| inline-only | Revert | 42 | 271,714 | 50,108 | 308,406 | 86,800 |
| wrong-hash | Revert | Revert | 1,754 | 1,044 | 56,080 | 56,080 |
| wrong-account | Revert | Revert | 107,390 | 23,953 | 142,782 | 59,345 |
| wrong-state-root | Revert | Revert | 78,099 | 19,833 | 113,119 | 56,050 |
| wrong-storage-root | Revert | Revert | 183,866 | 28,049 | 218,898 | 63,081 |
| forged-leaf | Revert | Revert | 183,866 | 28,049 | 219,258 | 63,441 |
| forged-branch | Revert | Revert | 241,787 | 32,752 | 279,167 | 70,132 |
| incomplete | Revert | Revert | 230,724 | 45,994 | 267,416 | 82,686 |
| corrupt-path | Revert | Revert | 183,866 | 28,049 | 219,258 | 63,441 |
| bad-flag | Revert | Revert | 233,813 | 30,888 | 269,217 | 66,292 |
| bad-padding | 42 | Revert | 236,257 | 30,888 | 271,649 | 66,280 |
| trailing-node | 42 | Revert | 250,041 | 31,530 | 286,017 | 67,506 |
| truncated | Revert | Revert | 2,870 | 1,438 | 56,980 | 56,980 |
| trailing | Revert | Revert | 3,135 | 1,421 | 57,010 | 57,010 |
| leading-length-zero | Revert | Revert | 2,573 | 1,438 | 57,010 | 57,010 |
| nonminimal | Revert | Revert | 2,541 | 1,196 | 32,640 | 32,640 |
| truncated-proof | Revert | Revert | 138,560 | 27,310 | 173,940 | 62,690 |
| nonminimal-value | Revert | Revert | 236,512 | 32,499 | 271,940 | 67,927 |
| integer-zero-prefix | 42 | Revert | 236,740 | 32,659 | 272,168 | 68,087 |
| value-trailer | 42 | Revert | 236,521 | 32,326 | 271,937 | 67,742 |

</details>

### Where the gas goes

On mainnet slot 2 the verified runtime saves 571,831 execution gas (71.8%) and the same absolute amount of transaction gas (61.1%). It saves 3,036 runtime bytes and 656,683 deployment gas.

The three adder profile samples are mainnet slot 2, shallow and embedded. The total of 306,665 execution gas matches the three execution costs cross-checked against receipts. The profiler attributes 48.5% of traced gas to Broadcaster.item. Its copy category includes stack operations. The leading opcodes are JUMPI (47,580 gas), PUSH2 (24,615), PUSH1 (21,951), JUMP (21,104) and SWAP1 (13,539).

| Profile category | Gas |
|---|---:|
| Copies | 153,761 |
| Control | 76,970 |
| Compute | 71,341 |
| Hash | 3,642 |
| Memory | 951 |
| Calls | 0 |

### Release selection

The 200-run release uses bounded layout search as in Falcon512. With automatic inlining, the optimizer selected a 5,909-byte build that used 206,105 execution gas on mainnet slot 2 and 1,333,249 gas to deploy. **That candidate is unverified.** Gen.lean rejected its requirement order (node 367 before 365). The project therefore sets `[build] inline = "never"` and uses the optimized shared-helper build for every table. This retains release layout optimization while excluding the failing automatic inlining pass. Remove the inline setting to reproduce the failure. No checker changes were made.

## Corpus and disagreements

[Mainnet fixture](../../benchmarks/broadcaster/mainnet.json) contains independent public chain data from ethereum-rpc.publicnode.com, queried with eth_getBlockByNumber and eth_getProof for WETH at block 26,630,159. Re-encoding the header yielded `0x55012ef1873b688d1cff188d41b0d38d9978f713e48f76e78d9cb002aec5b275`, also returned by eth.drpc.org at that height. Slot 2 contains 18 and slot 5 is absent. The [generator](../../benchmarks/broadcaster/vectors.cjs) also loads seven Ethereum, two Arbitrum and two Taiko fixture files from upstream test/payloads. These labels follow upstream directory names. They do not imply mainnet provenance. Synthetic cases rebuild the commitments around a controlled trie using ethers 5.8.0 and a fixture header template.

**40 of 45 outcomes agree across Solidity, Adder EVM and Lean.** All 13 public and upstream cases agree. Native Lean agrees with Adder bytecode on all 45. The suite asserts both expected results for each of the five differences below.

| Input | Upstream | Adder | Reason |
|---|---|---|---|
| Inline child only | Revert | 42 | The child is fully contained in the parent. Optimism expects another proof entry. |
| Nonzero even-path padding | 42 | Revert | Adder checks the padding nibble. |
| Extra proof node after leaf | 42 | Revert | Adder requires the proof cursor to reach the end exactly. |
| Integer with a leading zero | 42 | Revert | The byte string is valid RLP but the integer is nonminimal. |
| Bytes after scalar | 42 | Revert | Adder requires one complete item. |

These are expected differences on the pinned revision. Strict canonicality, direct embedded traversal and universal upstream agreement cannot all hold. The comparison counts the exact returned word or a revert. Error payloads differ. The shared cases cover odd and even paths, embedded nodes repeated in the proof, the 31/32-byte cutoff, missing branches and divergent paths, an encoded zero, a full word, an oversized value, malformed headers, wrong keys and roots, altered nodes, truncated or incomplete proofs and nonminimal encoding. A different slot key can legitimately establish absence.

## Implementation and proof boundary

The Lean file has 171 physical lines including comments and blanks. The wrapper and ProverUtils have 12 and 133 lines. The four main RLP and trie libraries add 476, 388, 66 and 304 lines respectively, for 1,379 total. The entire Solidity compiler source set spans 4,304 lines including unused helpers. These are source navigation counts, not executed lines.

The typed entry uses CallCtx, Bytes32, Address, U256 and May. RootKind selects the record layout. Option distinguishes absence from a payload offset. The three plain_fn helpers share framing, scanning and compact path comparisons. No alternate implementation is substituted. A zero end offset marks failed decoding. A path consumes at least one nibble on every continuing turn, allowing at most 64 transitions and a final leaf. List scans have capacities of 2, 4, 17 or 32. The header accepts 4–32 string fields with a full-width state root. This is a proof-path verifier. It does not enforce fork-specific header schemas, reconstruct unrelated subtries, or establish global trie minimality. ABI tests use standard padded calldata.

The sole compiler edit is in [Export.lean](../../src/project/Export.lean). After successful kernel construction, the frame metadata pass looked up the original entry's counted loops, encountered an unlowered range loop and failed on Nat.rec. It now follows the lowered entry when present before looking up its counted form. An early implementation also used a redundant full-word mask on the result. The proof generator refused that simplification, so readScalar shifts a typed digest directly.

### Verification

The committed configuration passed `adder build -j 2`, `adder verify -j 4` and `adder audit -j 4`. Audit checked ten proof modules, replayed the proof with leanchecker and compared the runtime against Verified.code. The SHA-256 of the decoded runtime is `9cdbf3b504255e98ab939d492254d1831726410833d6369f31af306b78fe556b`.

```lean
∀ cd, Adder.Runs cd Verified.code (Adder.Outcome.of (contract.entry cd))
```

The dependency check returned only `[propext, Quot.sound]`. This theorem connects the bytecode to the Lean dispatcher for all calls under Adder’s machine model, with chain-supplied hashing and no physical gas or memory limit. Protocol behavior is tested against Solidity. The theorem does not establish Solidity equivalence or independently prove Ethereum consensus rules.

The built-in checks rejected a truncated runtime and replacement of its first opcode with INVALID. [Targeted checks](../../benchmarks/broadcaster/tamper.py) changed one bit at instruction offsets 1 (CALLDATALOAD), 48 (JUMPI) and 269 (KECCAK256). Audit reported each exact mismatch. Forge replay passed all 45 inputs. Repository `make test` passed 282 tests with 25 ignored and no failures. The four trusted files and all of formal/Adder are unchanged from `d885154`.

## Reproduce

Run `make build` at the repository root, then `make -C benchmarks/broadcaster check`. The Makefile pins the upstream clone under `.context/tmp`. The independent Forge replay uses an isolated Osaka test directory and installs the exact compiled runtimes with vm.etch. The Lean replay calls the generated dispatcher with Adder.ABI.keccak256. The profile target uses a temporary project with generated calldata and a copy of the selected output. No upstream checkout or generated build products are tracked.
