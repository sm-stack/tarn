# Fields of one slot that change together

[cross](formal/Main.lean) changes two neighbors in one slot, as `Tick.cross` of
Uniswap V3 does with `secondsPerLiquidityOutsideX128` and `secondsOutside`. The
second is read from the word that already has the first in it, so the optimizer
takes it from the word that was loaded. [carry](carry/formal/Main.lean) puts the
upper field of one word at the bottom of another and reads the field above it
before and after.

The word of an SLOAD has at most 256 bits, but the check of the rewritten graph
in the kernel has no such bound for it. A field at the top of that word needs no
mask in the EVM, and the optimizer used to leave it out. The kernel then refused
the witness: `invalid Tx rewrite or lowering facts`. The optimizer now leaves out
only what `Simplify.bits` bounds as well (`proved_bits` in
[simplify.rs](../../src/simplify.rs)).

[Statements.lean](formal/Statements.lean) proves each runtime for every calldata
and storage. That the fields lie where solc puts them is not in the theorem.
[Negative.lean](formal/Negative.lean) has changed codes that the checker refuses,
and `make check` runs both in revm on random words
([test](../../evmrun/tests/packed.rs)).
