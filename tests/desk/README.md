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

On an Apple silicon Mac with one Lean thread, other builds beside it. The memory
is all processes together, sampled twice a second in a run of that step alone.

| | time | peak |
| --- | ---: | ---: |
| the search for a layout | 69 min | 2.8 GB |
| the proofs | 33 min | 3.3 GB |
| of them, that the router's code does what the router does | 19 min | 3.3 GB |
| `tarn audit` | 36 min | 2.8 GB |

The first two are one `tarn build` that starts from nothing. With less beside it
the search took 50 minutes, that proof of the router 18 and the audit 27. The
search goes over the whole contract twice before it splits, once for gas and once
for size, which was 34 of the 50.

`make check` does all of it, and `make check-desk` at the root builds the
compiler first. No CI job runs it.
