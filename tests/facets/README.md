# A router and its facets

A small contract with a method of each kind that a split has to tell apart: one
that stores and logs, one that reads an immutable word, one that reverts with an
error, one that stores and then reverts with no data, one that asks another
contract, one that reverts with whatever a call answered, two selectors with one
body, one that ends in SELFDESTRUCT and one that returns whatever a call answered.
[The design](../../formal/Tarn/Tx/DESIGN.md#a-router-and-its-facets) says how
such a contract is cut and proved.

`make check` builds it as one code, and then with `TARN_SPLIT_LIMIT=520`, a limit
that no chain has, which makes it a router with two facets. `close` and `peek`
may not leave the router, and `balanceOf` and `shares` are laid out once. The
facet of six methods finds them behind a fork.
[Statements.lean](formal/Statements.lean) has the theorem of all three codes, that
the constructor deploys the router and that it looks for both facets before.
[The Foundry test](test/Facets.t.sol) runs on the exported library, by `tarn test`,
and `make audit` replays every proof. What an audit refuses is in
[bundled.rs](../../src/project/bundled.rs).

[Negative.lean](formal/Negative.lean) has cuts that are wrong, each of them
refused. [The test in revm](../../evmrun/tests/facets.rs) deploys the facets where
the build says and runs the split contract beside the one code, under Osaka and
Glamsterdam, each call also in a static frame. It compares results, logs, storage
and balances, and prints what each method pays for the split. It also creates the
router with its constructor: that reverts until both facets are there.

[refill](refill) is a contract of its own that `make check` builds at another made
up limit. Its two views are called least and leave first, which is not enough. Once
`mix` has left too the router has the bytes for both views, and they come back.

[recover](recover) is another, whose facet asks ecrecover. That sequence stays whole
in a layout and has a REVERT inside, which needs room for a mark like any other.
