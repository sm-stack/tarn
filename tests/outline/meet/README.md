# Ways that meet in shared code

`authorized` and `trusted` are helpers with an `if`, after which both ways go
on. `join_after = 0` keeps the join in each, and one way gets there by a JUMP
that does not leave the helper. With `opt = "size"` each is shared in its own
way:

- `authorized` makes a test and leaves no word. Its six methods enter it as a
  [region](../../../formal/Tarn/Tx/DESIGN.md#regions-in-a-project), with no
  argument: it reads the owner from calldata again.
- `trusted` leaves a word that is tested after the join. It is a body that
  `scale`, `split` and `rest` jump to. `Layout.sites` tells the JUMP to its join
  from one into a body or out of it by the words above the return address: 0 at
  those, and 4 here.
  [The design](../../../formal/Tarn/Tx/DESIGN.md#code-that-is-shared) has the
  rule. `gain` has the helper in place: its words were laid out in another
  order.

`make -C .. meet` builds the project for gas and for size and proves the second.
It fails without `out/Witness.sites`: where the checker does not follow the
shared code, `tarn build` falls back to the build for gas and leaves none.
[Negative.lean](formal/Negative.lean) changes what the layout says of the JUMP,
where each goes, the JUMPDEST at each join and a word that an arm leaves.

The runtime has 881 B, 902 B without the region, and 1,527 B with
`opt = "gas"`.
