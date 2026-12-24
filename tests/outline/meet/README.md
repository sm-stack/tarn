# Ways that meet in shared code

`authorized` and `trusted` are helpers with an `if`, after which both ways go
on. Several methods use each, so with `opt = "size"` each is one body, and
`join_after = 0` keeps the join in it. One way gets there by a JUMP that does
not leave the body.

`Layout.sites` tells such a JUMP from one into a body or out of it by the words
above the return address: 0 at those, and 2 and 3 at the two here.
[The design](../../../formal/Tarn/Tx/DESIGN.md#code-that-is-shared) has the
rule. `authorized` leaves no word at its join, and `trusted` leaves the one that
is tested after it.

`make -C .. meet` builds the project for gas and for size and proves the second.
It fails without `out/Witness.sites`: where the checker does not follow the
shared code, `tarn build` falls back to the build for gas and leaves none.
[Negative.lean](formal/Negative.lean) changes what the layout says of each JUMP,
where it goes, the JUMPDEST at the join and a word that an arm leaves.

The runtime has 954 B, and 1,390 B with `opt = "gas"`. `parts` and `rest` have
the helper in place: their words were laid out in another order.
