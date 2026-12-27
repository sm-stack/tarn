# One body for copies at other depths

`scaled` computes from two words in 16 steps. `one`, `keep` and `move` use it
where the two lie at other depths of the stack, so its copies have the same
instructions but for the DUPs and SWAPs. No stretch of the code repeats that is
long enough for [the first way to share code](../README.md).
[unify.rs](../../../src/codegen/structured/unify.rs) reads a stretch as what it
computes and lays one body out anew. Each place where a copy stood brings the
two words to the top and calls it.

This is tried only for a contract over its limit of bytes. No real limit is as
low as this contract, so `make depths` in the directory above makes one up: 1,100 B.
It proves the result, with the same checker as for any other shared code.
[The test in revm](../../../evmrun/tests/outline.rs) runs it beside the build
for gas.

Measured with `evmrun` under Osaka, 200 optimizer runs: 1,024 B, where the build
for gas has 1,708 B and the same limit without `unify.rs` ends at 1,544 B, over
it. No call in that test costs more than in the build for gas.
