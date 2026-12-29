# Tables of constants

`table!` gives a contract an array that is known when it is compiled, and
`Core.tableGet` reads an entry of it. The build puts each table once behind the
code, before the initcode of a child and the immutable words, and reads an entry
with one CODECOPY. [The design](../../formal/Tarn/Tx/DESIGN.md#tables-of-constants)
has the rule and what it checks.

| Method | What it needs |
| --- | --- |
| `letter` | the alphabet of Base64, a byte each, with a mask as the test of the index |
| `power` | 78 powers of ten, a whole word each, and a Panic(0x32) past the last |
| `day` | two bytes each, and an entry whose place is known, which is no read |
| `encode` | a read in each turn of a loop, of the table that `letter` has |
| `digest` | a read before and after the words of a hash, in the same place of memory |
| `powers` | a read while a list is written |
| `start`, `make` | the immutable word and the initcode of a child, which lie behind the tables |
| the constructor | a table in the code of the constructor |

`rates` ends in zeros. They are bytes of the code as any other: were they left
out, what lies behind the table would be read from the wrong place.

[Negative.lean](formal/Negative.lean) changes the runtime in one place each time:
an entry, where a table starts, the width of an entry, the bytes that are copied
and the test of the index. The checker refuses each.

[split](split) is a contract of its own that `make check` builds as a router and
a facet, at a limit that no chain has. A facet has no CODECOPY, so the method that
reads the table stays in the router however seldom it is called. Where that leaves
too much in the router the build says why the method cannot leave.

[The test in revm](../../evmrun/tests/tables.rs) reads every entry of the tables
and the places past the end, and makes both contracts with their constructors.
