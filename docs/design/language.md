# Calls, words and outcomes

The [model](../../formal/Adder/Lang.lean) gives meaning to the inputs
and results of a kernel. [Plain](../../formal/Adder/Plain.lean) supplies
ordinary functions over these values. The [reader](reader.md) translates
a supported function and proves the corresponding equation.

## Call inputs

A `Call` supplies byte data, size, value and a `Chain`. The expression
`cd o` reads 32 bytes at byte offset `o`, most significant byte first.
`bytesAt` reduces each byte modulo 256. `Call.word_lt` bounds the result
without assumptions on the byte function.

Reads are total. Real EVM calldata has zero padding beyond its length.
The abstract data function and length can be supplied independently.
When truncation is invalid, check the length before consuming the data.
A short call and a complete call ending in zeros can yield the same word.

| Source | Kernel | Instruction |
| --- | --- | --- |
| `cd offset` | Computed read | CALLDATALOAD |
| `dataSize cd` | Size | CALLDATASIZE |
| `callValue cd` | Value | CALLVALUE |
| `keccak cd words` | Whole-word hash | KECCAK256 |
| `keccakOf cd parts` | Concatenated cuts | KECCAK256 |

The first ABI word normally starts at byte four. A raw function can
choose another offset. A signature in an interface alone supplies no
runtime validation. Review [dispatch](control-flow.md) in the entry.

## Word arithmetic

An EVM word is a natural below `W = 2^256`. The word operations implement
the opcode semantics. Ordinary Lean natural-number arithmetic can give
different results. For example, subtracting one from zero saturates on
naturals and wraps to the maximum word under `wsub`.

The scoped Prelude operators select word behavior. Check which scope
is open when reading a definition or proving a lemma about it.
For signed operations, inspect `signed`, `isNeg`, `mag`, `sdivW`, `smodW`,
`sltW` and `sarW`. The sign bit is bit 255. Test zero divisors, the
minimum signed value and shifts at and above the word width.

Osaka CLZ counts leading zero bits. Zero gives 256. A word's bit length
is therefore 256 minus its CLZ count, including at zero.
[The CLZ example](../../examples/clz/src/Main.lean) exercises this case.

## Residues

A kernel can also compute modulo a fixed positive number below `W`.
The default `P` is the BN254 scalar modulus. Primality is unnecessary.
`Compiled.modulus` is part of the specification. Pin it in handwritten
statements and specify it before constructing nodes with `Build`.

Use `Mod.of`, `Mod.add`, `Mod.mul`, `Mod.neg` and `Mod.entry` for the
chosen modulus. The word operations `waddmod` and `wmulmod` instead take
a modulus as an operand. Distinguish a zero operand there from an invalid
kernel modulus.

An intermediate word can represent a residue by congruence.
The [upper check](layers.md) also tracks a bound. If two representatives
have product below `W`, ordinary MUL computes the product without word
overflow. Otherwise a reduction or a different instruction is necessary.
The same issue arises with sums. Exact consumers such as a branch on
zero or a returned word need the actual intended value.

## Byte strings and hashing

`Chain` supplies the hash function. The model allows every such function.
Agreement requires exactly the same input bytes in the same order.
There is no collision-resistance assumption.

`Call.hashWords` serializes whole words. For a partial word,
`cutBytes` selects a starting byte and a length. Offset zero refers to
the high end. `Call.hashParts` hashes the concatenation. A digest truncated
to its first 16 bytes can stay in a word until a consumer takes the cut.

The lower check reconstructs the hash input from [memory](memory.md).
The upper check uses exact arguments and equal cuts. A field representative
that is merely congruent can hash differently.
Calldata windows and array prefixes also need the correct byte length.

## Precompiles

`Precompile.ofAddr` recognizes the ten standard addresses below plus
the Osaka extensions. [Precompiles.lean](../../formal/Adder/Precompiles.lean)
defines wrappers and the explicit failure-policy escape hatch.

| Address | Operation |
| --- | --- |
| 0x01 | ECRecover |
| 0x02 | SHA-256 |
| 0x03 | RIPEMD-160 |
| 0x04 | Identity |
| 0x05 | Modular exponentiation |
| 0x06 | BN254 addition |
| 0x07 | BN254 multiplication |
| 0x08 | BN254 pairing |
| 0x09 | Blake2F |
| 0x0a | KZG point evaluation |
| 0x0b–0x11 | BLS12-381 G1/G2 addition and MSM, pairing and two maps |
| 0x100 | P-256 signature verification |

A raw word request distinguishes failure (`none`) from successful output.
A successful empty result can yield `some 0` in a zero-initialized word.
Validate the returned value separately, including the recovered address
or verification bit. Check limb order and byte length for wider results.

By default the reader requires `none` to lead to REVERT. A custom error
payload is allowed. `Precompiles.tryWord` opts a single request into
handling failure locally. Under EIP-150 the callee can run out of gas
while the caller continues. A fallback must be safe even on valid input.
See [the worked handler](../user-guide.md#call-an-osaka-precompile).

## Outcomes and scope

A word-returning kernel uses `denote`. A kernel with requirements uses
`outcome`. The first failing requirement determines the revert data.
A source returning `May` can expose its answer through `Outcome.of`.
Read the generated response for variable-length results.

`Returns` and `Runs` describe a modeled execution. Fuel witnesses allow
reasoning about termination without assigning a gas price.
The theorem leaves gas, physical memory, precompile implementations and
the intended application policy to separate review.
A bundle can require exact code at additional addresses.
See [architecture](architecture.md) for the EthLib refinement premises.
