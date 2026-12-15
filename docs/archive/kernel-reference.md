# Kernel reference and historical measurements

This is the original Adder front page from `224c67e`. It preserves the worked
examples, compiler decisions, performance tables and source credits. Paths
and commands describe their original checkouts, including retired projects.
For current commands see the [user guide](../user-guide.md).

Write a pure function in Lean, get optimized EVM bytecode, and a Lean theorem
that the bytecode computes the Lean source.

Start with the [five-minute guide](../user-guide.md) to create a two-file
project, test calls in revm and verify your runtime with Lean. The
[documentation index](../README.md) lists reference material and stage reports.
For larger contracts, see [Broadcaster](../../benchmarks/broadcaster/),
[Falcon-512](../../benchmarks/falcon512/) and [leanSPHINCS](../../benchmarks/lean-sphincs/).

The target is whatever a Solidity `pure` function may do, plus precompile
calls. Today the language covers part of that: arithmetic modulo one number
a kernel names, the BN254 scalar field's order unless it names another
(`add`, `mul`, `neg`), 256-bit words with any of the EVM's pure
instructions (`op`: arithmetic signed and unsigned, comparison, shifts,
powers, bitwise operations), a conditional (`ite`), a
loop whose number of turns is an input (`loop`), with a state of field
elements, words or both, what a call brings (a calldata word at a computed
offset, the data's length, the value sent), the hash of words (`keccak`)
and requirements that make
the call revert, with a custom error or Solidity's `Panic` if wanted
(`require`, `requireElse`, `requirePanic`), all compiled by the optimizer
and proved. A
loop's body may read a constant for its turn from a table. Several functions
go into one contract behind a dispatcher on the selector.

The current [regression gate](#run) covers all six suites in `tests/` and
six examples in `examples/` — `calldata`, `clz`, `exp64`, `math`, `merkle` and `rom`.
See [Osaka examples](osaka-examples-e2.md) for measured CLZ
and external constant-table comparisons.
The benchmark notes below also cover retired examples. Their source,
artifacts and Makefile targets are available at commit `69bbc44`.

Worked example, `examples/poseidon2` (revm, Osaka): a library's shared entry
point, `hashUpTo5(len, a0, a1, a2, a3, a4)`, the Poseidon2 sponge over the
BN254 scalar field with a state of four. It runs one permutation for a
length of two or three, two for four or five, and reverts with
`InvalidHashLength()` for any other. The source is an ordinary Lean
function. The permutation is a function it calls, laid out once in the
code (see Functions below), and its second call is in a branch that only
the longer lengths take.

| `hashUpTo5` | size | length 3 | length 5 | invalid length | proof |
|---|---:|---:|---:|---:|---|
| `Poseidon2T4.sol` (solc 0.8.34, via-IR, 500 runs) | 4,514 B | 26,630 | 51,094 | 2,034 | none |
| Adder | 6,533 B | 13,272 | 26,432 | 77 | `hashUpTo5_bytecode` |

Both revert with the same four bytes. `make -C examples/poseidon2 forms`
lays the kernel out with the permutation written out where it is called
too, and says which the optimizer keeps: that one is 27,072 B and 27,207
gas, and is not kept.

The cheapest public Poseidon2 we know of is the Huff contract of
zemse/poseidon2-evm, written by hand; its authors call it experimental,
and it is not audited. It has the hash of two inputs and of three, which
are the sponge at those lengths, and nothing longer. Beside the code
deployed for it (`make -C examples/poseidon2 diff` and `huff`):

| hash of two inputs | called directly | through a contract, first call | size | proof |
|---|---:|---:|---:|---|
| poseidon2-evm, Huff, as deployed | 14,869 | 17,942 | 13,513 B | none |
| Adder, `hashUpTo5` at length two | 13,272 | 16,414 | 6,533 B | `hashUpTo5_bytecode` |

The two agree on 5,000 inputs of two words and 5,000 of three. In the
middle column each is called by a Solidity contract of its own, on the
first call of a transaction; the sponge's caller sends six words where
the other sends two. With three inputs the direct calls cost the same,
and through a contract 17,936 and 16,391.

`examples/poseidon` is the Poseidon that deployed protocols hash with: the
BN254 hash of circom's library with a state of three, behind the interface
of poseidon-solidity's `PoseidonT3.hash(uint256[2])`. The source is an
ordinary Lean function: a function for each kind of round, folded over
the tables of constants. The baseline is that library's code as it is
deployed, hand-written in Yul, with every round written out:

| Poseidon | called directly | through a contract, first call | second call | size | proof |
|---|---:|---:|---:|---:|---|
| T3: poseidon-solidity, as deployed | 18,049 | 21,491 | 18,780 | 23,478 B | none |
| T3: Adder | 11,658 | 15,100 | 12,389 | 13,199 B | `poseidonT3_bytecode` |

The two columns in the middle are the same Solidity contract on both rows:
it hashes through the library linked at its address, with the library's code
or Adder's put at that address, and nothing in the caller changes. The first
is the first call of a transaction, when the address is cold. The second is
a second call in the same transaction: a contract that hashes twice, the
second time what the first returned, less the contract that hashes once
(measured with `evmrun call`; no `make` target runs it). The caller adds
the same to both rows, 3,442 and 731 gas.

A partial round raises one lane to the fifth power and puts all of them
through the matrix: `t * t` products with a constant. Written another
way, with the lanes that are not raised carried in other coordinates, a
round is `2t - 1`. The Lean source does not write it so, and the theorem
is about the source. The example's crate writes that other computation
as a second graph (`poseidon-rs sparse`), `adder lean --hint` builds
from it, and the optimizer finds, by linear algebra modulo p, which sum
of the source's nodes each word of that build is: products are paired
with the source's products of the same two sums, and every other word
gets a sum over the nodes the source computed between two products. The
checker reads those sums as it reads any certificate. Nothing rests on
the second graph: one with a constant changed gets no certificate, and
the build from the source alone is kept (16,333 gas and 10,722 B, which
is what this was before).

`examples/mimc` is MiMCSponge of circomlib, 220 rounds of a fifth power
and a constant, written out. The source is an ordinary Lean function, a
fold over the constants. The baseline is the code circomlibjs's
generator writes, opcode by opcode: a contract of its own. The two agree
on 5,000 inputs and on the 343 triples of the edges of the modulus and of
a word:

| `MiMCSponge(xL, xR, k)` | called directly | through a contract, first call | size | proof |
|---|---:|---:|---:|---|
| circomlibjs 0.1.8, as generated | 20,546 | 23,613 | 11,698 B | none |
| Adder | 16,964 | 20,031 | 11,082 B | `mimcSponge_bytecode` |

In the middle column each is asked by a Solidity contract of 234 bytes,
the same but for the address. The generator's code stops with INVALID on
another selector, and the code here does not look at the selector. Laid
out as a loop over a table of the constants the rounds are 7,139 B and
25,285 gas, more than the baseline: that build is not kept.

`examples/imt` is the check of a path in an incremental Merkle tree,
`InternalBinaryIMT._verify` of zk-kit: a loop of a level a turn, each a
Poseidon hash of two words. The hash is the function of
`examples/poseidon`, called by the loop's body and laid out once, from
that example's second graph. The library reads the tree's root and
depth from storage, which no kernel does: here they are arguments. So
the baseline is the library's file, unchanged, behind a contract that
stores the two and calls it, hashing with poseidon-solidity's library as
deployed; "the entry" is that contract with no library behind it, and
the third column the same contract asking the code here at an address,
the first call of a transaction (`make -C examples/imt gas`; a row that
reverts is the mean of 400 calls, their depths 0 to 32 in turn):

| `verify(root, depth, leaf, siblings, indices)` | the entry alone | zk-kit's library behind the entry | the entry asking Adder | Adder, called directly |
|---|---:|---:|---:|---:|
| size | 186 B | 986 B, and the hash's 23,478 B | 517 B, and 13,606 B | 13,606 B |
| a path of 1 level | 44,734 | 66,855 | 60,381 | 12,381 |
| 16 levels | 44,734 | 358,360 | 244,704 | 194,466 |
| 20 levels | 44,734 | 436,222 | 293,858 | 243,022 |
| 32 levels | 44,734 | 669,086 | 441,320 | 388,690 |
| no level: costs more asked | 24,834 | 25,096 | 28,193 | 242 |
| an index that is neither 0 nor 1 at a level, a revert: costs more | 44,087 | 198,454 | 242,081 | 192,701 |
| a sibling not below the modulus at a level, a revert: costs more | 44,087 | 189,523 | 242,056 | 192,677 |
| both, at two levels, a revert: costs more | 44,087 | 143,221 | 242,066 | 192,687 |
| a leaf not below the modulus, a revert before any hash: costs more asked | 44,087 | 44,119 | 49,422 | 50 |
| an array whose length is not the depth, a revert before any hash: costs more asked | 44,087 | 44,192 and 44,166 | 49,506 and 49,523 | 133 |
| a depth that is not the arrays' length, likewise | 44,734 | 44,813 | 50,152 | 133 |

The entry's 44,734 gas are the harness's: it stores the root and the
depth each call gives it, where a contract that holds its own tree only
reads the two. Less the entry, a path of 20 levels is 391,488 gas in the
library, 249,124 asked from the contract and 243,022 called directly,
and a level 19,466 and 12,139 (the slope from 16 levels to 20): the
library's hash is 18,049 a call as deployed and the one here 11,658. The code agrees with the library on 5,000 calls
of thirteen kinds, 3,041 of them reverting, called directly and asked
(`verify_bytecode`).

Where it costs more. The library reverts at the level it finds at fault.
The function here has no requirement in a loop's body: it keeps the
first error in the loop's state and requires after the loop, the same
error with the same bytes, having hashed every level, 192,701 gas where
the library less its entry takes 154,367, 145,436 and 99,134. And a call
that does little pays for being asked: where the library refuses before
any hash it has spent 32 to 105 gas over the entry, and the contract
that asks 5,335 to 5,436, of which 2,600 are the first call to an
address; a path of no level is 262 and 3,359.

## Where it fits

Eleven functions the tool was not built against were written for it
from libraries as they are published, and none written again for gas
(`docs/design/testing.md` has every trial; two of them are now
`examples/mimc` and `examples/imt` and a third `examples/exp64`, and
the others are not in the repository). Ten were written by whoever built the tool; the eleventh
by an agent given the repository and nothing else. Nine were built and
proved, and two refused. What they and the examples say of where a
function compiled here pays for itself:

The code is a contract of its own, and a Solidity contract reaches it by
a call: 2,600 gas for the first call to an address in a transaction and
100 for a later one, and what the caller spends laying out the arguments
and reading the answer. A library function compiled into its caller pays
none of that.

A function of a few hundred gas does not get past the call. Each
library function below is behind one external function written for the
trial, which is also the contract that asks the code here at another
address (solc 0.8.34, via-IR, 500 runs; `evmrun gas`, `call` and `diff`):

| function | the library, inlined by solc | Adder, called directly | Adder, asked from Solidity, first call | a fragment in the caller, made by hand |
|---|---:|---:|---:|---:|
| `Create2.computeAddress` (OpenZeppelin) | 306 | 127 | 3,259 | 302 |
| `MessageHashUtils.toTypedDataHash` (OpenZeppelin) | 257 | 105 | 3,115 | 244 |
| `FixedPointMathLib.expWad` (Solady), a result that is computed | 525 | 364 | 3,356 | 506 |
| `TickMath.getSqrtRatioAtTick` (Uniswap v3), the mean of 5,000 ticks | 1,123 | 900 | 3,956 | 1,069 |
| `LogExpMath.pow` (Balancer V2), x = 2 and y = 3 | 2,456 | 2,293 | | |

Called directly each costs less than the library, whose figure has 146
to 185 gas of its external function in it; without those the two are
level. From Solidity each costs several times the library: 3,259 for
306, and about 759 on a later call of the transaction. `pow` asked from
Solidity was 3,010 over its direct call when it was measured, before a
change to how its choices are laid out. The last column is the form that
would remove the call, the code as a Yul `verbatim` in the caller's own.
It was measured with fragments made by hand and is not built: it gains 1
to 5 in a hundred over the library as solc inlines it, for four stages
of work and a contract that is then built from Yul and not from its
Solidity source (`docs/design/verbatim.md`). `adder fragment` makes
that form with no proof, and refuses all four: a fragment reads no
calldata and requires nothing.

Between the two, a function of some 8,000 gas wins called directly and
does not get past the call: `examples/exp64`,
`Exp64x64.pow(uint128, uint128, uint128)` of Yield's yieldspace-tv, the
eleventh function, with solc's decoder written as its requirements
(`docs/design/testing.md`, "A first user's path"). The library compiled
into the contract that calls it, beside the code here called directly
and asked at its address by a Solidity contract, the first call of a
transaction (`make -C examples/exp64 diff`):

| path | the library, compiled into its caller | Adder, called directly | Adder, asked from Solidity, first call |
|---|---:|---:|---:|
| 5,000 random triples of 128 bits, the mean: costs more asked, 1.21 | 7,448 | 5,764 | 8,985 |
| `x` = 1, `y` = 2^128 - 1, `z` = 1, a zero past the logarithm: costs more asked, 1.69 | 4,022 | 3,587 | 6,808 |
| `x` = 1, `y` = `z` = 1: costs more asked | 5,597 | 5,545 | 8,766 |
| `x` = 2, `y` = `z` = 1: costs more asked | 5,564 | 5,529 | 8,750 |
| `x` = 0x123456789abcdef, `y` = 3, `z` = 7: costs more asked | 7,477 | 5,837 | 9,058 |
| `x` = 2^128 - 1, `y` = `z` = 1 | 9,492 | 6,097 | 9,318 |
| `x` zero, a zero returned: costs more asked | 463 | 257 | 3,478 |
| `z` zero, a revert: costs more asked | 333 | 172 | 3,168 |
| an argument of 2^128, a revert: costs more asked | 171 | 97 | 177 |

Called directly no call of the 5,000 costs more than the library's, the
closest being those where few of its steps have something to do (5,545
for 5,597). Asked from Solidity all but one of the 5,000 cost more: the
call of another contract is more than the function saves. The library's
cost goes with the bits that are set, 5,564 to 9,492 on the inputs
above that reach `pow_2`, and the code's less so, 5,529 to 6,097. The
first code built for it lost to solc called directly too, 7,807 for
7,454 on the mean; why, and the two changes to the optimizer that it
led to, are in `docs/design/layout.md`, "Where the first user's `pow`
loses to solc".

At ten thousand gas and more the call is a small part. The three that
were tried, each beside what it would replace (`make -C examples/mimc
diff`, `make -C examples/imt gas`; the Honk relations are held out, and
their runs are in `docs/design/testing.md`):

| function | baseline | Adder, called directly | Adder, asked from Solidity, first call |
|---|---:|---:|---:|
| MiMCSponge of circomlibjs, any words | 20,546 called directly, 23,613 asked from Solidity | 16,964 | 20,031 |
| a path of 20 levels in zk-kit's tree over Poseidon | 436,222, of which the contract's entry is 44,734 | 243,022 | 293,858, with the same entry |
| that path, refused at a level: costs more | 143,221 to 198,454 | 192,677 to 192,701 | 242,056 to 242,081 |
| that path, refused before any hash, or of no level: costs more asked | 44,119 to 44,813, and 25,096 | 50 to 133, and 242 | 49,422 to 50,152, and 28,193 |
| the relations of Aztec's Honk verifier, 77 words: the Solidity library | 38,120 called directly, of which its entry is 5,585 | 7,711 | 16,869 |
| the same in the verifier written by hand: the stretch that computes them, its inputs in memory | 9,791 | 7,711 | |
| that verifier asking the code here in the stretch's place: costs more | 9,791 | | 10,340 to 11,113 |
| the same where the address is warm | 9,791 | | 7,840 to 8,613 |

Against the Solidity library of the relations the code here is a
quarter of the cost, 7,711 gas for the 32,535 that are not the library's
entry. Against code written by hand it is 0.62 (a level of the tree,
whose hash is assembly: 12,139 for 19,466), 0.79 (the verifier's Yul)
and 0.83 (the generator's opcodes), before the call. A verifier that
would call it once a proof for 9,791 gas of its own loses the gain to
the first call of an address; a function called once for hundreds of
thousands does not.

Every path measured that costs more gas here than the best baseline for
it, in one place (revm, Osaka, execution gas):

| path | baseline | Adder |
|---|---:|---:|
| `mulDiv`, the long division (`examples/math`) | 414, hand-written Yul | 418 |
| `isValidPublicKey` as one straight line, on a point off the curve, a coordinate raised by p, random words (`examples/babyjubjub`, `key`) | 690, 364, 537, solc | 739 each |
| `hornerChecked` of no coefficient (`examples/calldata`) | 317, solc | 325 |
| a signature the leanSPHINCS verifier accepts, on average over its six known answers (`examples/sphincs`) | 74,387, the verifier | 76,913 |
| of that, a FORS tree | 1,531 | 1,630 |
| the first level of a layer's tree, without the sum of the encoding's digits | 164 | 198 |
| a level after it | 164 | 172 |
| the hash of a layer's 64 chain ends | 273 | 316 |
| a signature with one digit changed, which both refuse | 38,047 to 74,458 | 77,006 to 83,257 |
| a signature made here with one bit changed, which both refuse, on average over 4,800 | 54,688 | 80,310 |
| a call of three bytes, a revert | 47 | 53 |
| the column called with a value, a revert (`examples/starknet`) | 45, as deployed | 61 |
| a path zk-kit's tree refuses at a level, the contract that asks beside the library: an index neither 0 nor 1, a sibling not below the modulus, both (`examples/imt`) | 198,454, 189,523, 143,221 | 242,081, 242,056, 242,066 |
| a call it refuses before any hash, asked from a contract | 44,119 to 44,813 | 49,422 to 50,152 |
| a path of no level, asked from a contract | 25,096 | 28,193 |
| a library function of a few hundred gas asked from a Solidity contract: `computeAddress`, `toTypedDataHash`, `expWad`, the tick (held out) | 306, 257, 525, 1,123, the library inlined | 3,259, 3,115, 3,356, 3,956 |
| `expWad` of a number that gives zero, and tick 0, called directly (held out) | 209 and 804, with an entry of 146 and of 185 | 92 and 861 |
| `LogExpMath.pow` of a zero exponent or base, called directly (held out) | 209 and 227, with an entry of 146 | 79 and 97 |
| `Exp64x64.pow` asked from a Solidity contract (`examples/exp64`): the mean of 5,000 random triples of 128 bits; `x` = 1, `y` = 2^128 - 1, `z` = 1; `x` = 1, `y` = `z` = 1; `x` = 2, `y` = `z` = 1; `x` = 0x123456789abcdef, `y` = 3, `z` = 7; `x` zero; `z` zero | 7,448; 4,022; 5,597; 5,564; 7,477; 463; 333, the library compiled into its caller | 8,985; 6,808; 8,766; 8,750; 9,058; 3,478; 3,168 |
| the Honk relations asked by the verifier written by hand in its stretch's place, the address cold (held out) | 9,791 | 10,340 to 11,113 |

The key check has a build that ends early for those inputs (`key-early`,
208 gas, and 763 for 739 on a key that passes). `hornerChecked` is laid out
four turns at a time for arrays of 16, which is where the 8 gas go; with
its loop as written it was 249. Sizes that are larger than the baseline's
are in each table: the sponge beside solc's, the loops taken four turns at
a time. The leanSPHINCS verifier returns `false` at the first encoding
that is no codeword; the function here has no early return and computes
every layer.

What cannot be written yet, with the functions read or tried that wait
for each. Of the functions named, `rpow` and `computeSwapStep` were
written, and refused; the others were read, in summaries of their
projects' sources, and not tried:

| not in the language | functions that wait for it |
|---|---|
| memory a kernel writes: an array, a schedule, a table filled in | `SHA1.sol` of ENS's DNSSEC oracle (a schedule of 80 words), `MerkleProof.processMultiProof` of OpenZeppelin (a turn writes a hash a later turn reads), the NTT of ZKNOX's ETHFALCON (512 coefficients rewritten in place), FreshCryptoLib's P-256 (a table of points) |
| a loop that ends on a condition, or reverts from a turn | `FixedPointMathLib.rpow` of Solady (while the exponent is not zero), `StableMath._calculateInvariant` of Balancer and `getD` of Saddle (until two turns agree), `invMod` of witnet's `EllipticCurve` (until a remainder is zero); and the paths `examples/imt` loses, which the library refuses at a level |
| a branch in a loop's body | `rpow`, refused for it; the scalar products of P-256 and of secp256k1 (a turn adds a point or not by bits of the scalar). `examples/imt` writes its three choices as arithmetic |
| a precompile | P-256 verification (its inverse is the modexp precompile), and the Honk verifier around its relations (four precompiles) |
| a requirement in a function that is called, or values kept in memory where a kernel branches and calls | `SwapMath.computeSwapStep` of Uniswap v3: with its 14 requirements moved to its caller it is read, and its layout refused, the stack out of reach |

## How it is trusted

The optimizer (Rust) is not trusted. It reads the node graph Lean exports and
returns bytecode with a certificate in two parts, for a check in two layers.

The first part is the kernel of words the code was laid out from, where
every node is an EVM instruction, a calldata word or a number, and a
witness: the node each arithmetic instruction claims to make. The lower
check (`Check.lean`) replays the bytecode on tags instead of words,
following jumps as they are taken, and says the code computes that kernel
exactly. It knows no field arithmetic. Its soundness is proved once
(`seg_sound`, `last_sound`), and each artifact is checked by `decide
+kernel`, a few hundred instructions at a time.

The second part is a list of facts, each telling how one node of the kernel
of words stands for a source node and checked against the facts before it.
The upper check (`Refine.lean`) says from them that the kernel of words
computes the source; no bytecode appears in it. The source stays as it is
written and the optimizer works on a copy: it shares what is written twice
and folds what is constant, and keeps that build unless the kernel as
written comes out cheaper. A node of the kernel of words may then stand
for several source nodes, with a fact for each, and where a fold left no
one node to point at, the fact is a sum of source nodes with the source's
own equations that turn it back into the node. A branch of that kernel stands for a branch of the source and its
requirements for the source's, with the same revert data (`refine_outcome`).
A loop stays a loop: the kernel of words carries its state as words within
bounds the optimizer states, the body's facts are checked once from those
bounds back to them, and induction covers every number of turns
(`turns_rel`). In a contract each function has its own kernel of words; the
dispatcher is words already. For the sponge that is 1,233 facts, and its
file takes 43 s to check.

Control flow that depends on an input has its own rules. A branch is checked
on both sides, which join by reaching the same checker state. A loop's body is
checked once, and `loop_sound` covers every number of turns by induction.
`tests/control` holds kernels written to take them, each against a Solidity
version on 5,000 inputs. One is a loop that reads a table:

| kernel | Adder | solc 0.8.34 | proof |
|---|---:|---:|---|
| `roundsPlain(x, n)`: `n` turns, at most 16, each with its constant from a table | 688 B, 302 gas and 110 a turn | 945 B, 565 gas and 169 a turn | `roundsPlain_bytecode` |

The table is data after the code (544 of the 696 bytes). The code copies it
into memory once, and the body reads the entry for the turns left; the
checker confirms that the address stays inside the table whatever the
count.

`examples/babyjubjub` is a function taken from a contract as it is:
`LibBabyJubJub.isValidPublicKey(x, y)`, which tests that both coordinates are
below p, that the point is on the curve, and that 8 times the point is not
the identity. Each build agrees with the Solidity on 6,000 inputs, 1,000 of
them points made for the test (usable keys, low-order points, points just off
the curve, coordinates raised by p). The Solidity is one contract of 901 B
with both functions:

| | size | gas, usable key | gas, random words | proof |
|---|---:|---:|---:|---|
| `isValidPublicKey`, solc 0.8.34 | | 2,598 | 537 | none |
| Adder, no branch | 305 B | 739 | 739 | `key_bytecode` |
| Adder, stops when the point is off the curve | 327 B | 763 | 208 | `key_early_bytecode` |
| `requireValidPublicKey`, solc 0.8.34 | | 2,603 | 548, reverting | none |
| Adder, two requirements | 320 B | 762 | 170, reverting | `key_require_bytecode` |
| Adder, both in one contract | 681 B | 799 and 820 | 244, and 228 reverting | `contract_bytecode` |

The builds of one function do not examine the selector, which the Solidity
does; the contract of both does, and reverts on any other selector as the
Solidity does. None examines the calldata length or the call's value: a
kernel that does says so (`examples/calldata`).
`key_require_bytecode` says the code reverts exactly where the kernel does,
and `contract_bytecode` that each selector gets its function.

`examples/algebra` is field arithmetic written as on paper: `(x + y)^2 +
3 (x + y) + 5` with `x + y` written three times, the constants as sums of
smaller ones and a zero and a one left in. Compiled as written it is 84 B
and 158 gas; with equal nodes shared and constants folded, 59 B and 81 gas
(`plain_bytecode`, about the source as written); the Solidity with the sum
taken once and the constants worked out is 116 B and 222 gas.

The same example multiplies in two extensions of the KoalaBear field, whose
order is 2^31 - 2^24 + 1, as the definition reads (`ext4Mul`, `ext5Mul`):

| product | Adder | solc, a `mulmod` a product | solc, reduced once a coefficient |
|---|---:|---:|---:|
| quartic, x^4 = 3 | 150 B, 472 gas | 1,310 gas | 1,060 gas |
| quintic, x^5 = 1 - x^2 | 225 B, 726 gas | 1,833 gas | 1,354 gas |

A product of two 31-bit numbers fits a word, so the quartic's 19 products
are plain MULs, after a MOD of each argument word (531 gas with a MULMOD
each). The quintic's ten arguments and nine sums fit the stack only with
swaps deeper than six slots: with those it is 726 gas, where five of the
reduced arguments kept in memory made 856, and a MULMOD a product with an
argument loaded anew at each read 870.

The same two products as sol-whir-p3 computes them, an element packed in
one word with a coefficient in each 32 bits (`packed4Mul`, `packed5Mul`,
functions of words alone, copied step for step from
`KoalaBearExt4._mul_packed` and `KoalaBearExt5._mulPacked`), beside that
library behind one external function (solc 0.8.34, via-IR, 500 runs; all
agree on 5,000 inputs):

| product of packed elements | Adder | sol-whir-p3, solc 0.8.34 |
|---|---:|---:|
| quartic: sixteen products of coefficients | 196 B, 457 gas | 227 B, 573 gas |
| quintic: five integer products of several coefficients each | 240 B, 499 gas | 420 B, 610 gas |

Most of the difference is the call and not the arithmetic: a Solidity
external function that only returns `a ^ b` takes 155 gas, and the same
as a kernel 28. Without those, the arithmetic is about 429 and 471 gas
here and 418 and 455 from solc, which that library pays where it calls
the product inside a verifier. The quintic written as its definition
reads (`ext5Mul`, 726 gas) costs half as much again as the packed one: multiplying
several coefficients in one integer product is a choice of the source,
which the compiler does not make.

A kernel's modulus is its own. `goldRound` in the same example is one round
of a permutation over the Goldilocks prime, 2^64 - 2^32 + 1, written with
`Mod.add gold a b`, `Mod.mul` and `Mod.neg`: 113 B and 291 gas, against 274 B
and 612 gas for the Solidity (`gold_bytecode`). `mixed` is one contract of
`both` and `goldRound`, two functions with different moduli: 216 B against
483 B, 149 and 349 gas a call against 291 and 642 (`mixed_bytecode`). The
modulus need not be prime: the proofs ask that it be above 0 and below
2^256. A function that names two moduli is refused; `waddmod` and `wmulmod`
on words take any. A kernel written with `Build` names its modulus with
`modulo m` before any node: `goldRounds` in `tests/control` is a loop
over a table of constants modulo the same prime, 417 B and 740 gas a call
of one to eight turns against 372 B and 1,162 (`goldRounds_bytecode`).
After a node `modulo` leaves the modulus 0, and nothing is exported,
compiled or proved of such a kernel.

`examples/math` has no field arithmetic at all: every node is a word.
`mulDiv(a, b, d)` is `a * b / d` with the product in 512 bits, the algorithm
of Uniswap's `FullMath`. It is compared with that Solidity and with the same
function written by hand in Yul, on 5,000 inputs each of three kinds:

| `mulDiv` | size | long division | one division | revert | proof |
|---|---:|---:|---:|---:|---|
| `FullMath.mulDiv` in Solidity (solc 0.8.34, via-IR, 500 runs) | 206 B | 553 | 307 | 284 | none |
| hand-written Yul, as a fallback | 147 B | 414 | 165 | 130 | none |
| Adder | 152 B | 418 | 151 | 98 | `mulDiv_bytecode` |

Three more kernels cover the rest of the word operations:

| kernel | Adder | Solidity | hand-written Yul | proof |
|---|---:|---:|---:|---|
| `words(a, b, c)`: average, minimum, subtraction that stops at zero, remainder, sum modulo, two halves packed, bits cleared | 96 B, 233 gas | 174 B, 402 gas | | `words_bytecode` |
| `log2(x)`: the highest set bit, by shifts whose amount is computed | 109 B, 196 gas | 230 B, 474 gas | 117 B, 211 gas | `log2_bytecode` |
| `ints(a, b)`: signed quotient, remainder, comparison and shift, magnitude, power, left shift | 60 B, 234 gas | 129 B, 396 gas | | `ints_bytecode` |

`checked(a, b, c, d)` is `(a * b + c) / d` in Solidity's default, checked
arithmetic: the kernel makes the three requirements solc adds and reverts
with the same 36 bytes of `Panic(0x11)` or `Panic(0x12)`. It takes 120 B and
148 gas against 145 B and 278 (`checked_bytecode`).

`gf128Mul` and `gf128MulBits` multiply in the binary field of 2^128
elements as leanVM writes it: polynomials over GF(2) modulo
x^64 + x^4 + x^3 + x + 1, and over those y^2 = x y + 1. The EVM has no
product without carries, and the two differ in how they make one: a bit
of an operand at a time, or by integer products of words that keep one
bit in five (twenty-five for a product of two words, twice). No
implementation of this field for the EVM is known, so they are run
against a Solidity that follows the definition with a loop, on leanVM's
vectors and 5,000 inputs, and against each other:

| product in GF(2^128) | size | gas | proof |
|---|---:|---:|---|
| Solidity, a loop over the bits, solc 0.8.34 | 322 B | 22,892 | none |
| Adder, a bit at a time | 2,010 B | 4,531 | `gf128Bits_bytecode` |
| Adder, integer products | 608 B | 1,291 | `gf128_bytecode` |

Of that, 250 gas is the fifty MULs and most of the rest is moving operands
on the stack. With swaps no deeper than six slots, the search's own depth,
it was 642 B and 1,364 gas, one value kept in memory for want of room.
Keeping more there does not help: each value adds about 22 gas (`--spill
4`, 1,416; `--spill 8`, 1,496). Swaps to any depth do, and here that is
all the gain; a wider beam besides (`--beam 400`) gives 1,275 gas in 44 s.

Neither depth is better everywhere: deeper swaps took the quintic product
of `examples/algebra` from 856 gas to 726 and would take the quartic from
472 to 480. So each build is made at both, the second within a limit on
its work, and the second kept only where it is cheaper and no way
through the code costs more, a revert or a side of a branch included; a
kernel whose search at the first depth
is already long (the Poseidon hashes, `gf128MulBits`, Horner's rule with its
layouts) keeps the first. `--swap N` asks for one depth alone.

A build is made a third time with the operands of each operation sought
twice, the second time with no copy of a value read for the last time:
the search stops soon after its first arrangement, and the one that
swaps such a value up and leaves no dead copy is often past that. It is
kept by the same rule, and tried where the first search looked at no
more than 20 million layouts (`--again N`), which keeps every
directory's builds under 1.7 times what they took. The verifier keeps
it (30 gas), and with `--again 50` in their Makefiles T3 (264 gas, 88
bytes, 1.7 times its builds' time) and the sponge (180 gas, 49 bytes,
2.5 times).

`log2` is compared on words of every size, and `ints` on every pair of the
edges of the signed range before any random word: what the signed
instructions mean is written in `Lang.lean` and has no other check.

## A kernel as an ordinary function

A kernel may be written with `Build`, node by node, or as an ordinary Lean
function of numbers:

    def both (x y : Nat) : List Nat :=
      let s := fadd x y
      [fadd (fadd (fmul s s) (fmul 3 s)) 5, fneg s]

    plain_kernel both

`fadd`, `fmul`, `wadd` and the rest are in `Plain.lean`, each defined as
the arithmetic it is (`fadd a b := (a + b) % P`). `plain_kernel` reads the
function, and the theorem about its bytecode states the function:

    theorem both_bytecode (cd : Call) :
        Returns cd bothCode (both (cd 4) (cd 36))

It holds for every call: the call's data is bytes, and `cd 4` is the word
the 32 bytes from offset 4 make.

To read that takes the function, `Plain.lean` and `Evm.lean`; the kernel
language is not in it. `both` is 69 B and 113 gas against 251 B and 285 for
the Solidity.

A function that may revert can use `May` and `require!`. The scoped
operators below work on EVM words. The theorem uses `Runs` with
`Outcome.of` to describe both returns and reverts.

    open scoped Adder.Prelude

    def mulDivPlain (a b d : Nat) : May (List Nat) := do
      ...
      require! prod1 < d
      if !prod1 then return [prod0 / d]
      ...
      return [dividend * inv]

A function may use whatever Lean can work out as it is read: other
functions, pairs and structures of numbers, and a fold over a list of
constants, which is written out. So the permutation is a state of four
numbers, a function for each round, and

    def permutation (a0 a1 a2 a3 : Nat) : Lanes :=
      let s := externalLayer (a0, a1, a2, a3)
      let s := rcFullFirst.foldl fullRound s
      let s := rcPartial.foldl (partialRound diag) s
      rcFullLast.foldl fullRound s

`mulDivPlain` (`examples/math`) compiles to the bytes of the kernel written
with `Build`, 147 of them, and `sixteen` of `tests/straight` to those of
`sixteenBuild`; each check compares the files. Reading `hashUpTo5` of
`examples/poseidon2` with its permutation, called and in place, and
proving each is its kernel takes 9 s. Inside a `do` block the reader
recognizes guards and one-sided returns such as the one above. A word
literal must be smaller than 2^256.

A loop is `iterate` on an argument:

    def powerOf (x n : Nat) : Nat := iterate n 1 fun _ acc => fmul acc x

`iterate n init step` is `step` applied `n` times, each told how many are
left; `entryAt table r` is a table's entry for a turn, `table[r - 1]`. The
state is a number or a tuple of numbers. The kernel keeps a component as a
residue where it is field arithmetic from the start and after each turn
(`felt x` is the word `x` read as a field element), and as the word it is
anywhere else; what the step takes from outside the loop, here `x`, it
carries as a residue where the step only adds, multiplies or negates it as
a field element, and else as a word. The count is any word.

A function that takes the call first reads its data where it computes:

    def sumFrom (cd : Call) (first n : Nat) : Nat :=
      (iterate n (0, first) fun _ ((acc, at_) : Nat × Nat) => (acc + cd at_, at_ + 32)).1

    def sum (cd : Call) (off : Nat) : Nat :=
      let start := off + Cursor.afterSelector
      sumFrom cd (start + 32) (cd start)

The [modern examples report](modern-examples-r2.md) covers
the checked decoders, how to run `adder check` on an individual entry and
the current runtime sizes and Osaka gas measurements. The tables below
record earlier layouts.

`examples/calldata` has that sum of a `uint256[]` and a polynomial by
Horner's rule over one, each as it is and with what Solidity requires of
such a call (`dataSize cd`, `callValue cd`, six requirements, the same
reverts on 5,000 calls Solidity accepts or refuses):

| kernel | Adder | with Solidity's checks | solc 0.8.34 |
|---|---:|---:|---:|
| `sum(uint256[])` | 73 B, 70 gas and 48 an element | 162 B, 240 gas and 48 an element | 154 B, 312 gas and 73 an element |
| `horner(uint256,uint256[])` | 116 B, 87 gas and 73 an element | 203 B, 249 gas and 73 an element | 299 B, 317 gas and 196 an element |

Without the checks a length that runs past the data adds the zeros the EVM
reads there, where Solidity reverts.

A function hashes words with `keccak cd [a, b]`: the hash the call's chain
gives of their bytes. The theorems assume nothing of that hash, so each
holds for every hash function; on the EVM it is Keccak-256.
`examples/merkle` checks a Merkle path whose depth is an input, read from
calldata, two words hashed the smaller first:

    def hashPair (cd : Call) (a b : Nat) : Nat :=
      let first : Nat := b < a
      keccak cd [choose first b a, choose first a b]

    def rootFrom (cd : Call) (leaf first n : Nat) : Nat :=
      (iterate n (leaf, first) fun _ ((node, at_) : Nat × Nat) =>
        (hashPair cd node (cd at_), at_ + 32)).1

`verify(bytes32[] proof, bytes32 root, bytes32 leaf)` beside Solady's
`MerkleProofLib.verifyCalldata` and OpenZeppelin's
`MerkleProof.verifyCalldata`, each behind one external function (solc
0.8.34, via-IR, 500 runs), on the same calls (`make -C examples/merkle
gas`; all agree on 5,000 paths, and the build with Solidity's checks on
10,000 calls of which 6,665 revert):

| `verify` | size | depth 0 | depth 1 | depth 8 | depth 16 | depth 32 | a level |
|---|---:|---:|---:|---:|---:|---:|---:|
| Solady | 186 B | 318 | 478 | 1,346 | 2,338 | 4,322 | 125 |
| OpenZeppelin | 195 B | 324 | 486 | 1,680 | 3,066 | 5,838 | 172 |
| Adder, `verify_bytecode` | 247 B | 146 | 270 | 961 | 1,773 | 3,397 | 102 |
| Adder, with Solidity's checks, `verifyChecked_bytecode` | 333 B | 307 | 431 | 1,122 | 1,934 | 3,558 | 102 |

The loop is kept four levels a turn, for 16 levels expected (see A loop
several turns at a time): a level is then 102 gas on average. Laid out
as written `verify` is 96 B and 89, 213, 1,060, 2,028 and 3,964 gas, 121
a level, and with Solidity's checks 185 B and 170 gas more.

`choose` on a word that is 0 or 1 takes no branch where its two results are
the two words of a hash: the word read is stored at both places, 0 and 32,
and the node at the place the bit says, `32 * first`, as Solady stores at a
place it computes. The checker has one rule for that store. A level was
163 gas with the two words put in order by arithmetic, the loop tested at
its head and its state where the source's order left it. One hash of two
words alone (`pair`) is 30 B and 110 gas, and solc's 102 B and 246.

A verifier that draws its queries knows the place of each leaf, and the
lowest bit of the index says which side a node is on (`verifyAt(bytes32[]
proof, bytes32 root, bytes32 leaf, uint256 index)`, with `wand index 1`
for the bit and `wshr 1 index` each level). Neither library has it; beside
a Solidity loop written here that calls OpenZeppelin's `efficientKeccak256`
(all agree on 5,000 paths):

| `verifyAt` | size | depth 0 | depth 16 | depth 32 | a level |
|---|---:|---:|---:|---:|---:|
| Solidity, solc 0.8.34 (a contract of this and one level) | 357 B | 350 | 4,246 | 8,106 | 241 |
| Adder, `verifyAt_bytecode` | 274 B | 151 | 1,898 | 3,642 | 109 |

Four levels a turn here too; as written 103 B and 92, 2,175 and 4,255
gas, 130 a level.

`roundsPlain` (`tests/control`) compiles to the bytes of `rounds`, the same
loop written with `Build`: 688 of them. No artifact is kept of `rounds`;
each check lays it out again and compares.

`examples/starknet` is the first piece of a verifier in use: a periodic
column of StarkWare's STARK verifier for Cairo, which checks Starknet's
proofs on Ethereum. `PedersenHashPointsXColumn.compute(uint256 x)` is a
polynomial of 512 coefficients modulo the Stark prime, 2^251 + 17 * 2^192
+ 1, by Horner's rule; here a fold over the table of coefficients:

    def horner : List Nat → Nat → Nat
      | [], _ => 0
      | c :: rest, x => rest.foldl (fun acc c => Mod.add stark c (Mod.mul stark acc x)) (Mod.of stark c)

    def pedersenPointsX (x : Nat) : Nat := horner pedersenX x

The baseline is the code at the column's address on mainnet
(`0xdc596b88...9e70`, fetched with `eth_getCode`), called as the verifier
calls it. Both give the same word on 5,000 inputs, on the words about the
prime and on the four values the contract gave on the chain:

| `compute(x)` | size | gas | proof |
|---|---:|---:|---|
| deployed, solc 0.6.12 | 19,293 B | 11,090 | none |
| Adder, the function | 19,077 B | 10,757 | `pedersenX_polynomial` |
| Adder, a contract that reverts as the deployed one does | 19,122 B | 10,840 | `column_bytecode` |

`pedersenX_polynomial` says the code returns the sum of `coeffs[i] * x ^
i` modulo the prime, for every word `x`: `horner_spec` proves Horner's
rule is that sum, once for any coefficients. The 333 gas are the copies of
the prime: the contract deployed takes one for each product, in batches
of seven; the search here puts three under the sum at a time (`--slack
2`). Putting thirteen at a time would be about 10,360 gas, which the
search does not find. The function's code does not examine the selector,
the length of the call's data or a value sent; the contract does, and
reverts with no data on the calls the deployed one reverts on (another
selector, a value sent, data shorter than 36 bytes: run on each).

`examples/sphincs` is the leanSPHINCS verifier (`LeanSphincsLayeredAsm.sol`:
12,395 B, 466 hashes on a signature it accepts), whole, as one function:
`verify` of `Sphincs/Verify.lean`, proved. Its source is not written as
the scheme has it: a chain is a `choose` of four cases and not a loop
(`chainIn`), a FORS tree's levels are written one by one (`forsLevel`), and
four chains are a function (`chainBlock`), all three shapes for gas and a
defect of the optimizer (`docs/design/testing.md`). `verify_bytecode`
says the 3,850 bytes do on every call what the function says. The scheme's hash is `keccak256(P ‖ A ‖ M)[0:16]`: a tree's
level hashes 64 bytes, a chain's step 48, a one-time leaf 1,056 and the
encoding that takes the 48 nodes the FORS trees leave 804. A function
says which bytes of which words a hash takes:

    keccakOf cd [(wor base fields, 8, 24), (treeWord, 0, 8),
                 (choose bit sibling cur, 0, 16), (choose bit cur sibling, 0, 16)]

A value of 16 bytes is the first 16 of a word, whatever the rest is, so a
hash stays the word KECCAK256 leaves and nothing is masked. The code
stores each word so that its bytes come where the hash takes them, a word
running over what lies beside its part and the next store covering that;
the checker follows memory by the byte and refuses a code where a byte of
the hash is not the byte the function names. The two parts a bit orders
take no branch: the word is stored at `0x28 + 16 * bit` and the sibling's
16 bytes are copied from calldata to the other place. A chain's later
steps store one byte of the address, the value, and hash.

The function first requires what the verifier's code requires of a call,
in that code's order: what the decoder solc made checks, each a revert
with no data, then a signature of 7,740 bytes and a key whose low halves
are zero, each a revert with the verifier's `Error(string)`. Then
`accepts`, a function that is called: a FORS tree is a function called 24
times and a layer of the hypertree one called three times.

A layer is a one-time signature and a tree's climb: 64 chains, one hash of
their ends, 1,056 bytes with its prefix, and eight levels. The verifier
computes the chains four at a time in a function, `chainBlock`, and so
does the source here:

    @[plain_fn] def chainBlock (cd : Call) (h chainAdrs tw wots off : Nat) : Nat × Nat × Nat × Nat := ...

    let (e0, e1, e2, e3) := chainBlock cd h chainAdrs tw wots 0
    ...
    keccakOf cd [(leafAdrs, 8, 24), (tw, 0, 8), (e0, 0, 16), ..., (e63, 0, 16)]

The function returns four values and the hash takes 64 of them. In the
code the function leaves nothing on the stack: it is given an address and
stores its four results there, each a whole word 16 bytes after the one
before, and the 16 calls fill the bytes the hash reads. That is the
optimizer's choice and not the source's (see Functions below). A FORS tree
writes its two nodes the same way, where the bottom layer's encoding
takes them. solc makes a copy of `chainBlock` for each of the 16 offsets
it is called with, and calls each once; here it is one function.

A chain's count of steps is tested against 0, 1 and 2, and the code
takes no test: the count picks a byte of a table of 32 in the code, how
far the count's side lies from the side of no test, and one JUMP goes
there, 24 gas for every count where the tests are 22, 43, 64 and 63. The
checker has one rule for it: a word that is one of a few, by a node, and
a JUMP on such a word, which leads to a state at each of the places. A
side that computes nothing has no code: its byte of the table leads to
the place the sides meet. The count of three chains of four is masked
with 3, which the checker reads as "at most 3" and asks a place for
those four values alone; the fourth's is a shift with no mask and its
side still has code. The table is pushed before the count is computed,
where the count is computed for the jump alone, so that no SWAP brings
it under.

It is run beside the verifier's own code, called directly and from a
Solidity contract that asks a verifier at an address (`make -C
examples/sphincs diff`): on the verifier's six known answers, which both
accept; on eight signatures with a digit changed, which both refuse; on 24
calls laid out the ways the checks tell apart, each with what a call must
do, the bytes of a revert among them; with a value sent; on 200
signatures a signer in the example's crate makes, 8 keys and 25 messages
each, which both accept; and on each of those 24 times over with one bit
changed, in every part of a signature, in the root and in the message,
which both refuse. The signer is trusted for nothing: the verifier's code
accepting its signatures is the check, and from the seeds of the six
known answers it writes their signatures byte for byte. On the known
answers the code here takes 76,754 to 77,070 gas where the verifier takes
74,272 to 74,504, 3.4% more on average. By stretch of the first known answer, cut at the same hashes
in both codes (`make -C examples/sphincs gas`, with `evmrun stretches`),
and then by unit:

| | the verifier | Adder |
|---|---:|---:|
| the entry, the checks and the digest | 522 | 503 |
| the 24 FORS trees and the bottom layer's encoding | 37,382 | 39,824 |
| the bottom layer | 11,914 | 11,870 |
| the middle layer | 12,128 | 12,171 |
| the top layer | 12,512 | 12,638 |
| all | 74,458 | 77,006 |
| a FORS tree, ten hashes | 1,531 | 1,630 |
| the sum of an encoding's digits | 99 | 76, and 6 where it is tested |
| the 64 steps of a layer's chains | 10,248 | 10,075 |
| the hash of the chains' ends | 273 | 316 |
| the first level of a layer's tree | 164 | 198 |
| a level after it | 164 | 172 |

A tree, the sum and a level cost the same on all six answers. The two
codes sum an encoding's digits at different places, the verifier's own
right after the encoding's hash and the code here after the hash of the
chains' ends, so the sum is a row of its own, cut out of the steps there
and out of the first level here. The steps of a layer's chains are
counted with what the 64 chains do before and between them, 10,024 to
10,377 gas over the six against 9,879 to 10,255; the hash of their ends
with the chains that come after the last step, having none left, 262 to
474 against 305 to 466. So the code here loses 99 gas at each of the 24
trees, 34 at a layer's first level and 8 at each level after it, and
gains at the chains and at the sum.

A call the checks refuse costs less here: 27 gas for 95 with a value
sent, 53 to 187 for 125 to 271 where the decoder refuses, 275 for 367 on
a signature of another length and 328 for 401 on a key that is none; a
call of three bytes costs more, 53 for 47. A signature that is refused
costs more: the verifier returns `false` at the first encoding that is no
codeword, and the function here computes every layer and says so at the
end, 77,006 to 83,257 gas where the verifier takes 38,047 to 74,458. Of
the signatures with one bit changed the verifier's code stops at each of
its three encodings and at its end, about a quarter each (70, 60, 60 and
50 of the first 240), at 54,688 gas on average where the code here takes
80,310.

The theorem says nothing of EthLib's definition: that `verify` accepts
what the scheme accepts rests on those runs, of which 206 are of
signatures that are accepted. Nor of the selector, which the function
does not look at: it is one function and no contract. No call is known
to take the costlier path of this code, which has three steps left in
every chain, an encoding being a hash: the optimizer's cost model is
held to each of the 5,038 calls at the price of the way it took.

Three pieces of the verifier are kernels of their own in `tests/hash`: a
tree's climb written out and as a loop, and three steps of a chain, each
beside the verifier's own statements of it behind a Solidity function,
which it agrees with on 5,000 calls. Written out alone a level is 169 gas
beside the statements' 164. In the loop the tree's word is stored once,
before the loop, and each turn's hash finds it in memory: the 8 bytes of
it that no turn writes over are remembered at the loop's head as a
component of the state that no turn changes.

The definition the verifier follows is kept beside it, unchanged:
`examples/sphincs/spec` is EthLib's leanSPHINCS at the last commit with the
verifier's bytes, where the hash is a parameter (`verifyWith H`). It
builds on Lean 4.33 with no dependency, and says true of the verifier's
six known answers, as the verifier's code does (`make -C examples/sphincs
spec`), and false of eight signatures with one digit changed, as the code
does. No theorem yet joins it to any code.

`examples/sphincs/model` runs the model of `Evm.lean` itself beside revm,
on twenty codes assembled by hand that go through memory as no artifact
does yet: stores that overlap, loads of what was never written, and
hashes, copies of code and reverts at places and lengths that are no
multiples of 32. The model's hash there is EthLib's Keccak-256, computed
in Lean, so the bytes hashed and their order are compared too
(`make -C examples/sphincs model`).

## A loop several turns at a time

A loop whose count is an input pays its test and its jump every turn: of
the 48 gas a word that the array sum costs, 15 compute. `plain_kernel f
unrolled 4` reads `f` once more with each such loop taken four turns at a
time, and then the turns that remain one at a time; the theorem about
that kernel states `f` as it is written (`iterateBy_eq` in
`PlainProps.lean` says the two loops are the one). Which kernel is laid
out is the optimizer's choice, by the gas at the turns a call is
expected to take, which the example gives (`--turns`), over the calls
expected plus 200 a byte.

| turns | 0 | 1 | 3 | 4 | 16 | 32 | size |
|---|---:|---:|---:|---:|---:|---:|---:|
| the array sum, solc | 312 | 385 | 531 | 604 | 1,480 | 2,648 | 154 B |
| as written | 70 | 118 | 214 | 262 | 838 | 1,606 | 73 B |
| four turns at a time | 133 | 181 | 277 | 226 | 505 | 877 | 159 B |
| eight (a build that is not kept) | 129 | 177 | 273 | 321 | 441 | 753 | 184 B |

Kept so, at 16 turns expected: the array sum and Horner's rule of
`examples/calldata`, with and without Solidity's checks, and the Merkle
paths. Every form is priced on the same counts, the sixteen
around the number expected. A call of fewer turns than are taken at a
time costs 57 to 112 gas more than it did. Where a turn is mostly a hash
the gain is small: a Merkle path of 16 levels goes from 2,028 gas to
1,773 (Solady's is 2,338) and of 32 from 3,964 to 3,397 (4,322), for
247 B in place of 96. The tree loop of `tests/hash` is kept as written:
at height 16 it is 3,558 gas in 172 B, and four turns at a time would
be about 130 less (in the model) for 509 B, which the price of a byte
does not pay for at 500 calls. A loop whose step reads the turns left (a
table's entry) is not unrolled, nor one written with `Build`.

A turn of several steps walks through calldata: the source's step reads
at a pointer and adds 32 to it, so four steps add four times and each
sum is the next step's pointer. The optimizer also lays the kernel out
with numbers added to a word one after another added at once, `(p + 32)
+ 32` as `p + 64`: the turn then reads at offsets from the pointer it
began with and moves the pointer once. The checker has one rule for
such a sum (`foldOk`, in `Refine.lean`): it reads the source's own
steps down to the node they start from and compares the number with
what they come to, so the code's sum is the source's node, as a word.
That copy is kept only where it is cheaper and no way through the code
is dearer. A turn of four, before and after:

| a turn of four | steps added one by one | added at once | |
|---|---:|---:|---|
| the array sum | 110 | 93 | written by hand 93; solc's four elements 292 |
| a Merkle path | 424 | 406 | Solady's four levels 496 |
| a Merkle path by the leaf's index | 448 | 436 | |
| Horner's rule | 214 | 216, not kept | |
| the tree loop of `tests/hash` | 788 | 791, not kept | |

Horner's rule waits for the modulus and `x`, which each step copies,
and not for its pointer; the tree loop has no room on the stack for a
pointer and a level that stay through a turn. The eight levels of
`climb8`, which are written out and no loop, go from 534 B and 1,445
gas to 530 B and 1,433.

## Functions

A function of the kernel is a body that is laid out once in the code and
called from wherever its results are wanted: the arguments and a return
address go on the stack, the code jumps to the function's entry, and the
function's last instruction jumps to the address it was given. In an
ordinary function it is one the source marks:

    @[plain_fn] def powerOf (x n : Nat) : Nat := iterate n 1 fun _ acc => fmul acc x

    def twoPowersPlain (x n : Nat) : Nat := fadd (powerOf x n) (powerOf (fadd x 1) n)

    plain_kernel twoPowersPlain

The theorem is about `twoPowersPlain` as written; the mark changes no
statement. `plain_kernel` then declares two kernels, one where `powerOf`
is a function that is called and one where it is written out where it is
called, each with its theorem that it is `twoPowersPlain`. `adder lean
<graph> <dir> <name> --placed <graph>` lays out both and keeps the cheaper
by gas over `--runs` calls plus 200 a byte, the measure of every other
choice it makes; `<name>.form` says which, and the artifact file's
`function` states the code by the function whichever it was. Here the one
in place is kept (172 B and 244 gas, against 171 B and 321 gas): a small
function is not worth its calls. With `Build`, `fnOf` makes a function,
`Fn.call` calls it, and `inPlace` is the same kernel with each function
written out; those are two kernels, each with its own theorem.

What a function makes possible beyond size:

- a loop inside a loop, as a loop in a function the outer loop's body
  calls (`tower` of `tests/control`: a loop whose turn calls a function, which calls
  twice the function that holds a loop);
- a function that calls a function, to any depth: a body sees the bodies
  before it (`loopsBelow` in `Lang.lean`).

In `Lang.lean` a call is `applied`: the values of the body's `next` nodes
where its parameters are the arguments. The checker follows a function's
code once, from its entry, with only its own slots of the stack known, and
ends at a JUMP whose target is exactly the return address
(`formal/Adder/Call.lean`). Each artifact with a function states what the
function's code does, as a theorem of its own (`fn<i>_returns`): entered
with the arguments and a return address that is a JUMPDEST, over anything,
it comes to that address with the results in the arguments' place. The
statement is about the code alone, and is what an inlined form in a
Solidity contract would use. It names the stretches of memory the
function may write (`region<i>`) and says the rest is as the caller had
it: after a call the caller's memory is known as before, but for those
stretches, where a write that is no longer known hides what was there
(`gone`).

A function may also write its results where it is told and leave none on
the stack, which the optimizer chooses where every call's results are
read once, as consecutive parts of one hash (a layer's leaf in
`examples/sphincs`, `layer8`). The calls may be made by another function's code,
and the hash may have a part after the results, which is stored after
the last call since a result's store runs over it (`landIn` and
`landThen` of `tests/control`), and such a function may jump by a table
(`landWays`). The function then takes an address after its return
address. It asks bounds of that address, at least the end of what it
writes and reads at fixed offsets and far below the end of memory, and
each call gives a literal within them; its region has a stretch past the
address; and the statement of its code says that the bytes its writes
hold there are bytes of its results (`FnCode`, `fncode<i>`). After the
call the caller's memory has those results at fixed offsets, and the rest
of the region is no longer known. The source is the same either way: the
function returns values and the hash takes them.

`hashUpTo5` of the Poseidon2 example calls its permutation: 6,533 B,
13,272 gas where one permutation runs and 26,432 where two do (`evmrun
gas`), and its Lean file takes 43 s and 2.2 GB. With the permutation
written out in both places the code is 27,072 B and 27,207 gas by the
model (`make forms`): the copy with equal nodes shared has no stack
layout, and the kernel as written pushes each constant where it is read.
A function read from an ordinary function takes and returns words, so a
call reduces what it passes and the function what it returns. The same
sponge written with `Build`, its permutation a function of residues, was
6,589 B, 13,373 and 26,633 gas and 24 s and 1.2 GB to check, and with the
permutation in place 12,805 B, 13,287 and 26,627; neither is kept in the
repository any more.

## Layout

    formal/Adder/      the Lean library
      Lang.lean        the language and its meaning
      Build.lean       writing a kernel with `do`
      Evm.lean         EVM semantics: forty instruction kinds, a program counter
      Check.lean       the checker
      Sound.lean       its soundness proof
      Refine.lean      the upper check: a kernel of words stands for the source
      Plain.lean       the arithmetic of a kernel written as a function
      Expr.lean        such a function as an expression and as nodes
      Read.lean        reads the function (untrusted)
      PlainProps.lean  lemmas about that arithmetic, for proofs of a function
      Loop.lean        the rule for a loop with an input number of turns
      Frame.lean       what a stretch of checked code leaves of memory
      Call.lean        the rule for a call of a function of the kernel
      Aside.lean       the rule for memory put aside over a loop
      Dispatch.lean    the rules for a contract of several functions
      Trie.lean        a lookup structure the kernel reads quickly
      Gen.lean         writes the Lean file that proves an artifact (untrusted)
      Export.lean      graph text for the optimizer
    src/               the optimizer (library and the `adder` binary)
      graph.rs         hash-consed field graph, its text form, constant folding
      period.rs        finds a repeated segment (a loop)
      lower.rs         ADD vs ADDMOD from value bounds
      words.rs         the kernel of words, and the facts that it is the source
      hint.rs          those facts for a build from a second graph of the function
      codegen.rs       beam search over stack layouts -> bytecode
      lift.rs          bytecode -> graph again, and the witness for Lean
      yul.rs           `verbatim` wrapper, IR function replacement, solc on Yul
      pack.rs          the init code and the Solidity file a project takes of a code
    evmrun/            revm (Osaka) runner: prof, diff, gas, call, the cost model beside a run,
                       and a code deployed through the deterministic deployment proxy
    examples/poseidon2/
      formal/          Lean source, constants, artifact, statements (own Lake package)
      artifacts/       bytecode and plan of the proved build
      baseline/        forge harness around the unmodified Poseidon2T4.sol,
                       and the Huff contract of poseidon2-evm as deployed
      rust/            the permutation written in Rust (no Lean proof from here),
                       and the generator for the constants
    examples/poseidon/ the Poseidon of circom's library, T3, as an
                       ordinary function, against the library deployed
                       for it
    examples/calldata/ an array read from calldata: its sum and a polynomial
                       by Horner's rule, with Solidity's checks and without
    examples/mimc/     MiMCSponge of circomlib, against the code its
                       generator writes
      pack/            a forge project that takes what `adder pack` writes
                       of the code (in `imt` and `poseidon` too)
    examples/imt/      a path of zk-kit's incremental Merkle tree over that
                       Poseidon, against the library and the hash deployed
    examples/starknet/ a periodic column of the STARK verifier for Cairo, against
                       the code deployed on mainnet
    examples/sphincs/  the leanSPHINCS verifier as one function, against the
                       verifier's own code; EthLib's definition of it and the
                       model beside revm
    examples/merkle/   a Merkle path of Keccak-256 checked, its depth an input,
                       against Solady's and OpenZeppelin's libraries, and
                       one by the place of its leaf
    examples/algebra/  field arithmetic written plainly, for what sharing and
                       folding save; another modulus, and a contract of two
    examples/math/     word arithmetic only: the 512-bit mulDiv, log2,
                       one-line functions of words and of signed numbers,
                       against Solidity and hand-written Yul, and the
                       product in a binary field of 2^128 elements
    examples/exp64/    a power of a fraction in 64.64 fixed point, a logarithm
                       and an exponential of 57 steps each, against Yield's
                       library compiled into its caller
    examples/babyjubjub/
                       a public-key check with comparisons, subtraction and
                       requirements, alone and as a contract of two
                       functions, against the Solidity library it follows
    tests/straight/    field arithmetic in a straight line: constants kept in
                       memory, a round found again and built as a loop of a
                       fixed number of turns, and two sources proved one
                       function from their one bytecode
    tests/control/     kernels written to take the rules for control flow: one
                       that branches, one that loops on an input, one whose
                       loop reads a table, and kernels with functions; each
                       against a Solidity version
    tests/hash/        three pieces of the leanSPHINCS verifier, hashes of 64
                       and of 48 bytes: a tree's climb, written out and as a
                       loop, and three steps of a chain, against the
                       verifier's own statements

The root holds nothing specific to one kernel; `adder` reads a graph file.
`examples/` holds what someone would deploy, `tests/` kernels written to
take a rule of the checker or a path of the optimizer, in directories of
the same shape.

## Run

    make test                             # Rust workspace tests
    make rules                            # Rust tests, Lean library and kernels under tests/
    make check                            # rules plus all six examples
    make rerun                            # compare rebuilt artifacts using graphs left by regen
    make -C examples/exp64 check          # Lean proofs, tamper rejection, EVM comparison and packaging
    make -C examples/exp64 regen          # rebuild the proved artifact from Lean
    make -C examples/exp64 pack           # run the Solidity integration test in Forge

To start an example of one's own, the files it is made of, the order of
its Makefile's targets and how its theorem is stated:
`docs/starting-an-example.md`.

Needs `cargo`, `lake` and `forge`; `verbatim` also needs solc 0.8.34
(`SOLC=<path>`).

The optimizer chooses by a cost model, and each example's `check` holds
the model to the runs: `adder lean` writes `<name>.gas` beside a code,
the gas of its costlier path with one turn of each loop, of a turn of
each loop, and what a call costs less at each branch, jump by a table
and requirement where it leaves that path. `evmrun diff` fails where a
call of that code, a revert among them, or a turn of a loop costs
another number in revm than the way it took does in the model, and
`evmrun cost` (`make cost`) where no call takes the costlier path or a
loop. What a revert's data pays for memory and a contract of several
functions are not compared.

    adder lean <graph> <outdir> <name>       bytecode Lean can check, straight-line and looped, with witnesses;
                                             --runs N for the calls expected, as solc's optimizer_runs (500)
                                             --beam, --moves, --swap, --lookahead, --slack widen the search;
                                             --again N tries no copy of a last read up to N million layouts (20)
                                             --spill N keeps N computed values in memory, --share 0 lowers as written
                                             --hint <graph> builds from a second graph of the function too,
                                             and keeps that build where it is proved and cheaper
    adder evm <graph> <outdir> <name>        cheapest bytecode, straight-line and looped
    adder fragment <graph> <outdir> <name>   body of a Yul `verbatim`, and a wrapper object
    adder mutants <graph> <hexfile> <count> <outdir>
    adder inject <graph> <count> <outdir>
    adder inline <ir.yul> <function prefix> <fragment.hex> <out.yul>
    adder yul <in.yul> <out.hex>
    adder opcodes                            the opcodes `adder pack` reads a code by; `make rules` holds
                                             them to the model's (`formal/Opcodes.lean`)
    adder pack <code.hex> <signatures> <Name> <outdir> <codehash> <address> [--theorem <name>] [--statements <file>]
                                             what a Solidity project takes of a code, as a tree: the code,
                                             its init code, src/I<Name>.sol (interface, address, hash,
                                             check), a forge test and a script; one signature, or for a
                                             contract one for each function with `;` between, in the
                                             order of its selectors; the last two arguments are what
                                             `evmrun deploy` prints, and the two flags name the
                                             theorem and its file in the interface's comment

    evmrun prof <code> <nwords>|cd:<calldata hex>
    evmrun diff <codeA> <codeB> <nwords> <count> [<selector>] [<address>=<code> ...] [cap:<word>:<n> ...] [bits:<word> ...] [in:<file>] [value:<n>] [each]
    evmrun gas|call <code> <calldata hex> [<address>=<code> ...]
    evmrun cost <code> <gas file> <nwords> <count> [what diff takes ...] [path:any]
    evmrun deploy <code> [init:<file>] [at:<address>]

## Output forms

- A contract of its own (the default), deployed once and called from
  Solidity. A kernel written with `arg` reads its inputs after the four
  selector bytes, so a Solidity `interface` call reaches it. One kernel
  alone does not examine the selector. A `Contract`, a list of kernels with
  their selectors, gets a dispatcher: `dispatch` says a call runs the
  function its selector names and reverts if there is none. The theorem
  covers every byte, the dispatcher's included.
  `adder pack` writes what a Solidity project takes of it, as a tree to
  copy into a forge project: the code and its init code, a file with an
  interface, the address the deterministic deployment proxy gives the
  code, its hash and a check of that hash, a forge test that the init
  code puts the code there, and a script that deploys it. They need no
  library of forge's. A contract of several functions gets one
  interface of them all, and its test requires solc's selector of each
  to be the one the code answers it under. `make pack` in
  `examples/mimc`, `examples/imt`, `examples/poseidon`,
  `examples/exp64` and, for a contract behind a dispatcher,
  `examples/babyjubjub` writes them and
  runs a project that uses them, on no chain. No theorem is about any
  of those
  (`docs/design/packaging.md`).
- A stack fragment for Yul `verbatim` (opt-in, for functions too small to pay
  for a call): inputs on the stack, outputs left in their place, no memory
  touched. `adder inline` replaces one function body in the Yul IR solc emits
  for a Solidity contract. `verbatim` exists only in standalone Yul; Solidity
  inline assembly rejects it. No theorem covers this form yet.

## Limits

- A loop's count is a word of the kernel, a calldata word or one computed.
  It tests its counter below its body, one jump a turn, and counts down
  with a 33-byte ADD: a turn of the array sum is 48 gas where solc's is
  73. It still keeps a counter beside a pointer it moves: stopping where
  the pointer reaches the end needs a bound on the count, which the lower
  check does not keep. Its body sees only its state and the
  turns left. A loop inside a loop is written as a loop in a function that
  the outer loop's body calls; one written directly in a loop's body is
  not laid out, and none may sit inside a branch. A value computed before
  a loop and read after it stays on the stack under what the loop's code
  sees, and the checker follows the loop with that part put aside
  (`under_to`).
- A loop body reads a table of constants by the turns left, so the last
  turn reads the first entry. The index is masked to a power of two (6 gas
  a read) rather than proved in range from a bound on the count, and the
  table is padded to that size in memory. Its other use of memory is the
  words of a hash, stored and hashed within the turn; a part of the hash
  that is a component of the state no turn changes is stored once before
  the loop. No value a turn computes is kept in memory for the next.
- A branch becomes a jump, never a branch-free select, but for the two
  words of a hash that a bit puts in order. A loop's body holds no branch
  at all: a `choose` there is refused unless it is that. An input read on both sides of
  a branch, or by a branch and the code around it, is loaded before
  everything; any other where it is first read.
- Equal nodes are computed once, and a function of the kernel is laid out
  once and called. The optimizer does not find a repeated computation by
  itself: a function is one the source marks. A function's body may
  branch but holds no requirement (it gives the condition as a result,
  and the caller requires it), and its results come back on the stack. A
  call leaves the caller's memory outside the stretches the function may
  write, which are part of what is proved of the function, so a loop
  whose body calls a function may read a table; inside those stretches
  the caller knows nothing after the call. A function is given what it
  needs as arguments, on the stack. A function of a contract of several functions
  (`contract`) is not yet laid out. A plain function kept as a function
  takes and gives words: an argument is reduced before the call.
- Kernels that branch, loop on an input, use words or require anything are
  checked by Lean only: the Rust check (`lift.rs`, `adder mutants`, `adder
  inject`) knows field arithmetic alone. Tamper cases for Lean's checks
  are made from an artifact: of its code (each kind of instruction, a
  requirement, a selector, a table, a word kept in memory, a hash) and of
  the facts about its kernel of words. A kernel has only the cases its
  code gives rise to.
- The checker keeps no bound for a computed word. A shifted word read as a
  field element is reduced again even where it cannot reach p.
- `--runs` weighs a byte of code against gas only in how a constant is
  pushed (all ones as the NOT of zero, a power of two as a shift), and not
  inside a loop body, which a call runs many times. Everywhere else the
  optimizer minimizes gas alone.
- The optimizer lowers a copy of the graph with equal nodes shared and
  constants folded, and the kernel as written too, and keeps the cheaper.
  It does not regroup sums or multiply a sum through by a constant by
  itself, though the upper check has rules for both: it does where a
  second graph of the function is given (`--hint`), for field arithmetic
  in a straight line, and only with products the source computes too.
  Every kernel goes through both
  checks, branches, requirements, loops, words and hashes included; only a
  contract's dispatcher is checked by the lower one alone, against nodes
  the generator writes for the selectors. What the upper check takes is a
  list of facts the optimizer writes, each by one local rule: a rewrite it
  has no rule for cannot be used, however sound.
- The language has no memory and no precompiles yet: memory is the
  optimizer's. A hash is of one word or of two, or of bytes of any number
  of words, in a function read by `plain_kernel`, and of up to four whole
  words in `Build`, which has no hash of bytes. The words of a hash of
  parts are all on the stack before the first is stored: more than the
  stack holds does not build. The bytes a hash of parts
  takes stay in memory only in a straight line: a branch, a loop and each
  turn of one start with nothing there. Two parts are placed by a bit
  only where one is a calldata word at a computed offset, and a `choose`
  in a loop's body that is not such a pair, or the pair of a hash of two
  words, is refused. Words have no SIGNEXTEND. Their arithmetic wraps; `checkedAdd` and the like
  add the requirement Solidity adds.
- The dispatcher tests the selectors in the order the contract lists them,
  22 gas each. A kernel that does not ask accepts a call that sends value,
  which a Solidity `pure` function refuses, and reads calldata past its end
  as zeros, where Solidity reverts: the checks are requirements the kernel
  writes (`dataSize`, `callValue`), 173 gas for the six of an array. Open:
  those six as one library function, said once for any array argument.
- A revert carries bytes the kernel fixes: a custom error without arguments
  or a `Panic`, but no error whose arguments are computed. Two requirements
  with the same data each get their own copy of the revert. A requirement
  may not sit inside a
  loop body or a branch. Requirements are tested in the order the kernel
  makes them, each as soon as its word is computed and those before it are
  tested.
- A theorem says the bytes compute the Lean kernel. Whether the kernel is
  what was meant (the curve's group law, the Solidity it follows) is checked
  only by running both.
- A field element is still doubled with ADD, not SHL.
- Of expressions of word operations the optimizer folds one: numbers
  added to a word one after another. It computes each shift and mask the
  source writes. On a level of the leanSPHINCS tree written out alone
  (`climb8` of `tests/hash`) that was 9 gas of 174 against solc's 165 (11
  of 176 before those sums were at once; the level is 169 beside 164
  now that a hash's stores are made as its values are, and what follows
  is of the code before). Written in the source with the
  address's fields each one shift and one mask of the leaf's index, as
  solc folds them, the level is 171 (measured, the
  code agreeing with the verifier's statements on 5,000 calls; not
  kept): 3 gas for reading a word shifted and masked in steps as one
  shift and one mask of where the steps start, which is the rule for
  sums with another instruction and a longer proof. The
  6 that remain are the place of the stored word, `0x28 + 16 * bit`: solc
  takes `and(shl(3, leaf), 0x10)` for the 16 or 0, where the checker's
  rule for such a place wants a node that is 0 or 1 and the code shifts
  it.
- A kernel has one modulus. A product is left unreduced where its operands'
  bounds allow, one at a time: nothing multiplies several coefficients
  packed in one word, as a verifier written by hand does.
- The code computes in the order the source does. Where the source first
  wrote a constant or an argument, and which operand of a sum it wrote
  first, no longer matter; the order of the computing steps still does,
  and a better one is not searched for.
- A loop of a function read by `plain_kernel` reads a table only by the
  turns left: its first `n` entries in order only as the last `n` of the
  table reversed. Its state is a number or a tuple of numbers, not a list,
  and its step holds no requirement and no loop.
- `Evm.lean` is a small model written here: no gas and no stack limit.
  Its memory is bytes, zero where nothing was written, with no cost for
  its size; RETURN gives whole words only. The checker follows memory by
  the byte, at literal offsets, at the two a bit chooses and at a number
  past an address a function is given; a write at any other computed
  offset is refused. KECCAK256 is the hash of a chain that is a
  parameter: nothing says it is Keccak-256, and nothing that follows from
  its being so (that two inputs do not collide, say) is proved. Its
  agreement with a real EVM rests on runs in revm: each artifact against
  its baseline, and the model itself on codes assembled by hand
  (`examples/sphincs/model`).
- The Lean source is not yet proved equal to a Poseidon2 specification.
- A value deeper than 16 stack slots makes codegen fail. Constants read
  more than once go to memory where the stack cannot hold them all (`mix`
  of `tests/straight`), and so do computed values where a build fails without, both in
  a straight-line build only.
- The instruction table of a long code is checked a stretch of 1,024 bytes
  at a time; one evaluation over the whole code took about 2.4 GB for 6 KB
  of bytecode and set the peak of every large file. The file that proved
  a 12.8 KB sponge then took 45 s and 1.8 GB (6.6 GB before), and one of
  16.3 KB 51 s and 3.6 GB (7.7 GB before). What sets the peak now is
  another single evaluation, not yet found.
- A function writes its results in memory only where every call of it is
  in the kernel's own code, with a literal address, and one hash reads
  each result once. Such a function holds no loop and calls nothing, and
  its results stay on the stack until its end: the join of a branch
  remembers no write at a place past an address. A loop that writes at a
  place its counter gives, and a value a turn computes left in memory for
  the next, are not there.
- The join of a branch remembers what both sides find the same in
  memory, at literal offsets only. A loop's head keeps a word stored
  before the loop only where a turn is one piece: not through a turn
  that calls.
- Of the two sides of a branch the costlier falls into the join and the
  other pays a jump, 11 gas, unless the kernel is built with
  `--fall-cheap 1`, as `mulDiv` is: the tool does not know which way a
  call goes more often.
- A chain of tests of one node against numbers below 32 is one JUMP by
  a table of 32 bytes in the code, 24 gas on every way where the tests
  were 22 to 64. The table is 32 bytes also where the node has four
  values, a side that computes nothing goes straight to the join only
  where the node is masked with a number below 32 or the side of no
  test lies first, and the dispatcher of a contract still tests the
  selector against each function's in turn.
- Noted, not done: a function of a contract of several functions; one
  theorem that `inPlace K` and `K` mean the same, so that a kernel written
  with `Build` has one statement whichever is laid out; a plain function's
  arguments and results passed as residues and not as words.

## Third-party source credits

`examples/poseidon2/baseline/src/hash/Poseidon2T4.sol` and
`examples/babyjubjub/baseline/src/auth/LibBabyJubJub.sol` are copies from
privacy-boost-backend (Apache-2.0, Sunnyside Labs).
`examples/poseidon2/baseline/deployed/Poseidon2Huff.hex` is the code
deployed for the Huff contract of zemse/poseidon2-evm (MIT).
`examples/poseidon/baseline/src/PoseidonT3.sol` is a
copy from poseidon-solidity (MIT), and `baseline/deployed/` holds the code
at its address on Ethereum mainnet.
`examples/merkle/baseline/src/solady/MerkleProofLib.sol` is a copy from
Solady (MIT), and `openzeppelin/MerkleProof.sol` and `Hashes.sol` are
copies from OpenZeppelin Contracts (MIT).
`examples/starknet/baseline/src/PedersenHashPointsXColumn.sol` is a copy
from StarkWare (Apache-2.0), as verified at the contract's address on
mainnet, and `baseline/deployed/` holds the code at that address.
`examples/sphincs/baseline/` holds `LeanSphincsLayeredAsm.sol`, its
interface and its known answers from leanSPHINCS (MIT, Nicolas Consigny),
and `tests/hash/baseline/src/Pieces.sol` statements of that verifier;
`examples/sphincs/spec/EthLib/` holds 18 modules of EthLib at commit
cad48a9 (CC0), unchanged.
`examples/algebra/baseline/src/whir/` holds `KoalaBear.sol`,
`KoalaBearExt4.sol` and `KoalaBearExt5.sol` from sol-whir-p3 (MIT, commit
b82359ec), and `examples/math/baseline/gf128-vectors.txt` the products in
leanVM's tests (MIT or Apache-2.0, commit 93a082ff).
`examples/mimc/baseline/generated/MiMCSponge.hex` is the code the
generator of circomlibjs 0.1.8 writes (commit 48b3ab3; GPL-3.0 by its
`package.json`, LGPL-3.0 or later by the generator file's header), and
`examples/imt/baseline/src/zk-kit/` holds `InternalBinaryIMT.sol` and
`Constants.sol` of zk-kit.solidity (MIT, commit d76931c), unchanged.
`examples/exp64/baseline/src/Exp64x64.sol` and `Math64x64.sol` are
yieldspace-tv's (GPL-3.0-or-later, commit 850faa47), unchanged.
