# Loops that start with a jump into shared code

`one`, `two` and `three` run the same loop with other numbers. With a limit of
493 B on the code, the test of the loop and the first steps of a turn are one
body. In `one` and `two` the head of the loop is then a JUMPDEST, the two
addresses and a JUMP into the body.

A turn ends at that JUMPDEST, with the return address of the body not yet on
the stack. The search for the witness has to take it as the head before it
follows the JUMP. It looked for a head inside the body once, found none, and
the build fell back to the 583 B that are laid out for gas.

`make -C .. turns` builds the project for gas and under the limit, and proves
the second. It fails without `out/Witness.sites`, which such a fallback leaves
out. [The test in revm](../../../evmrun/tests/outline.rs) runs both on the same
calls. A call of `one` or `two` that returns pays 81 gas more and 30 in each
turn, and one of `three` 63. The build says 63 and 30 of the first two: it does
not count the last test of a loop, which goes through the body as well.
