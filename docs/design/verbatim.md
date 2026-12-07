# Yul `verbatim`

The inlined form of an output: when it is chosen, and the rules a fragment
keeps.
Moved from `CLAUDE.md` as it was written there; the figures are of when
each was measured.

## The decision

- Inlining into a Solidity contract through Yul `verbatim` is the opt-in
  form, for functions too small to pay for a call (measured on Poseidon2
  `hash2`: about 430 gas per warm call, about 2,900 on the first call of a
  transaction).

## Fragments

These rules bind the inlined form only. A deployed contract has its own
memory, may revert, and may use absolute jump targets.

A fragment takes its inputs on the stack, first argument on top, and leaves
its outputs in their place, last output on top. Inside a fragment:

- no `REVERT` or `RETURN`: report failure as an output and let the
  surrounding Yul revert;
- no absolute jump targets, because solc may move or duplicate the block;
  compute targets from `PC`;
- touch no stack slot below the inputs.

`verbatim` exists only in standalone Yul. Solidity inline assembly rejects it,
so a Solidity contract either calls a wrapper contract or is built through
`solc --ir`, `adder inline`, then `adder yul`.

solc 0.8.34 inlines a function whose body is one `verbatim` into every call
site, so a fragment called from four places is emitted four times. Check the
copy count and the contract size whenever a fragment has more than one caller.
