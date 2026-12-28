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
It proves the result, with the same checker as for any other shared code. With
[unfollowed.sh](unfollowed.sh) for the optimizer the checker refuses that body,
and the build has to end without it.
[The test in revm](../../../evmrun/tests/outline.rs) runs the proved code beside
the build for gas and the one that shares only what is alike.

Measured with `evmrun` under Osaka, 200 optimizer runs:

| | Bytes | Gas of the proved code over it, at most |
| --- | ---: | ---: |
| The build for gas | 1,708 | 0 |
| Only what is alike, under 1,550 B | 1,544 | 47 |
| One body for all three | 1,024 | |

So the body saves bytes and no gas beside the second row. That one cannot be had
under 1,100 B.
