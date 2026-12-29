# A contract that is over the limit

A desk that lends eleven tokens. Each has a curve of five lines, a cap and a share
for the desk, written into the code, and three methods of its own. The rates and
the token addresses are made up: the contract is here for its size. The build is
given no limit but the one of a chain, 24,576 bytes, and has to split it.
[tests/facets](../facets/README.md) has one of every kind of method and a limit
made up for it, and runs in minutes.

| | bytes | methods |
| --- | ---: | ---: |
| one code, laid out for gas | 42,875 | 36 |
| one code, everything shared | 25,776 | 36 |
| the router | 24,156 | 25 |
| the facet | 18,709 | 11 |

[Statements.lean](formal/Statements.lean) states nothing by hand but the
constructor. `tarn audit` compares the type of `Bundled.bytecode`.
[The Foundry test](test/Desk.t.sol) calls every method of every token through the
exported library, with rates that rise and with two reverts of a facet.

## What it takes

On an Apple silicon Mac with one Lean thread, from nothing. The memory is all
processes together, sampled twice a second.

| | time | peak |
| --- | ---: | ---: |
| `tarn build` | 90 min | 3.4 GB |
| of it, the search for a layout | 62 min | |
| of it, the proofs | 28 min | |
| `tarn audit` | 25 min | 2.7 GB |

The proof that the router's code does what the router does is 19 of the 28. With
other builds beside it the search took up to 69 minutes and the audit 36. The
search goes over the whole contract twice before it splits, once for gas and once
for size, and that is more than half of it.

`make check` does all of it, and `make check-desk` at the root builds the
compiler first. No CI job runs it.
