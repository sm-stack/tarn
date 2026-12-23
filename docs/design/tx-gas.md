# Gas of the Tx projects

What each method of the projects under [tests](../../tests) costs on every
path that ends in another way, those that revert too. The two columns are the
two forks an optimization is judged by:

- **Osaka**: a byte of deployed code costs 200 gas.
- **Glamsterdam**: a byte costs 1,530 gas, and a new slot or account costs
  more as well (EIP-8037, with the prices of EIP-2780 and EIP-8038 that revm
  has under `AMSTERDAM`). State gas is counted in the figure.

The figures are execution gas before refunds, measured by revm: the
transaction's gas less that of the same transaction to a code that is only
STOP. The rows of a creation are whole transactions. The deposit is what the
bytes of the runtime cost once.

```bash
cargo run --release -p evmrun --example txgas                  # print the tables
cargo run --release -p evmrun --example txgas -- --against docs/design/tx-gas.md
cargo run --release -p evmrun --example txgas -- --stack       # what the code itself spends, by kind of opcode
```

The second compares with this page and fails where a call that succeeds costs
more. `make check-tx` ends with it, and an optimization goes in only if none
does. Build the projects first.

| Project | Path | Ends | Osaka | Glamsterdam |
| --- | --- | --- | --- | --- |
| erc20 | creation transaction | ok | 317785 | 1933319 |
| erc20 | transfer, new holder | ok | 29267 | 124487 |
| erc20 | transfer, old holder | ok | 12167 | 26567 |
| erc20 | transfer, to the sender | ok | 7367 | 14567 |
| erc20 | transfer, all of it | ok | 12167 | 26567 |
| erc20 | transfer, too much | reverts | 2410 | 2410 |
| erc20 | approve, new | ok | 24227 | 112147 |
| erc20 | approve, again | ok | 7127 | 14227 |
| erc20 | transferFrom, new holder | ok | 34516 | 136936 |
| erc20 | transferFrom, old holder | ok | 17416 | 39016 |
| erc20 | transferFrom, over the allowance | reverts | 2562 | 2562 |
| erc20 | approve, infinite | ok | 7127 | 14227 |
| erc20 | transferFrom, infinite | ok | 14487 | 28887 |
| erc20 | transferFrom, infinite, too much | reverts | 4730 | 4730 |
| erc20 | totalSupply | ok | 2203 | 2203 |
| erc20 | balanceOf | ok | 2308 | 2308 |
| erc20 | allowance | ok | 2409 | 2409 |
| erc20 | name | ok | 260 | 260 |
| erc20 | symbol | ok | 282 | 282 |
| erc20 | decimals | ok | 276 | 276 |
| erc20 | initialize, a second time | reverts | 2214 | 2214 |
| erc20 | unknown selector | reverts | 239 | 239 |
| erc20 | a byte short | reverts | 177 | 177 |
| erc20 | value where none is taken | reverts | 177 | 177 |
| erc20 | initialize | ok | 68285 | 332145 |
| vault | creation transaction | ok | 254628 | 1589334 |
| vault | deposit, first | ok | 49698 | 232838 |
| vault | deposit, later | ok | 15498 | 36998 |
| vault | deposit, the same words | ok | 12698 | 26998 |
| vault | deposit, over the cap | reverts | 12587 | 26887 |
| vault | deposit, a sum past 256 bits | reverts | 5335 | 12535 |
| vault | setOwner | ok | 5228 | 12428 |
| vault | setFee | ok | 6685 | 13885 |
| vault | setPaused | ok | 5259 | 12459 |
| vault | deposit, paused | reverts | 2341 | 2341 |
| vault | setOwner, by another | reverts | 207 | 207 |
| vault | setFee, by another | reverts | 233 | 233 |
| vault | setPaused, by another | reverts | 229 | 229 |
| vault | admin | ok | 107 | 107 |
| vault | cap | ok | 123 | 123 |
| vault | fields | ok | 6586 | 6586 |
| vault | unknown selector | reverts | 176 | 176 |
| vault | a byte short | reverts | 202 | 202 |
| vault | value where none is taken | reverts | 202 | 202 |
| permit | creation transaction | ok | 302259 | 1867113 |
| permit | permit, expired | reverts | 279 | 279 |
| permit | permit, another signer | reverts | 6040 | 6040 |
| permit | permit | ok | 50072 | 226012 |
| permit | permit, used | reverts | 6040 | 6040 |
| permit | transferFrom, new holder | ok | 34496 | 136916 |
| permit | transferFrom, old holder | ok | 17396 | 38996 |
| permit | transferFrom, to the owner | ok | 12596 | 26996 |
| permit | transferFrom, over the allowance | reverts | 2538 | 2538 |
| permit | totalSupply | ok | 2187 | 2187 |
| permit | balanceOf | ok | 2292 | 2292 |
| permit | allowance | ok | 2398 | 2398 |
| permit | nonces | ok | 2336 | 2336 |
| permit | DOMAIN_SEPARATOR | ok | 294 | 294 |
| permit | unknown selector | reverts | 179 | 179 |
| permit | a byte short | reverts | 244 | 244 |
| permit | value where none is taken | reverts | 244 | 244 |
| erc721 | creation transaction | ok | 207772 | 1309470 |
| erc721 | mint, new holder | ok | 46550 | 222590 |
| erc721 | mint, old holder | ok | 29450 | 124670 |
| erc721 | mint, by another | reverts | 244 | 244 |
| erc721 | mint, a second time | reverts | 2460 | 2460 |
| erc721 | mint, to nobody | reverts | 264 | 264 |
| erc721 | transferFrom, by the owner | ok | 36843 | 139263 |
| erc721 | transferFrom, to the owner | ok | 12143 | 19343 |
| erc721 | approve | ok | 26433 | 114353 |
| erc721 | approve, by another | reverts | 2385 | 2385 |
| erc721 | approve, no token | reverts | 2361 | 2361 |
| erc721 | getApproved | ok | 4479 | 4479 |
| erc721 | transferFrom, by another | reverts | 4653 | 4653 |
| erc721 | transferFrom, approved | ok | 22543 | 51343 |
| erc721 | transferFrom, not the owner | reverts | 2428 | 2428 |
| erc721 | transferFrom, to nobody | reverts | 2448 | 2448 |
| erc721 | transferFrom, no token | reverts | 2407 | 2407 |
| erc721 | ownerOf | ok | 2298 | 2298 |
| erc721 | ownerOf, no token | reverts | 2291 | 2291 |
| erc721 | getApproved, no token | reverts | 2310 | 2310 |
| erc721 | balanceOf | ok | 2286 | 2286 |
| erc721 | balanceOf, nobody | reverts | 109 | 109 |
| erc721 | unknown selector | reverts | 151 | 151 |
| erc721 | a byte short | reverts | 201 | 201 |
| erc721 | value where none is taken | reverts | 201 | 201 |
| router/vault | vault deposit, first | ok | 45971 | 222011 |
| router/vault | vault deposit, new holder | ok | 28871 | 124091 |
| router/vault | vault deposit, old holder | ok | 11771 | 26171 |
| router/vault | vault receive | ok | 11679 | 26079 |
| router/vault | vault receive, no value | ok | 6079 | 6079 |
| router/vault | vault fallback | ok | 11850 | 26250 |
| router/vault | vault fallback, no value | reverts | 197 | 197 |
| router/vault | vault withdraw | ok | 18848 | 35548 |
| router/vault | vault withdraw, all of it | ok | 18848 | 35548 |
| router/vault | vault withdraw, too much | reverts | 2590 | 2590 |
| router/vault | vault total | ok | 2263 | 2263 |
| router/vault | vault balanceOf | ok | 2374 | 2374 |
| router/vault | vault across | ok | 7604 | 8104 |
| router/vault | vault across, no code | reverts | 2861 | 3361 |
| router/vault | vault across, a revert | reverts | 3043 | 3543 |
| router/vault | vault, a byte short | reverts | 143 | 143 |
| router/vault | vault, value where none is taken | reverts | 143 | 143 |
| router/vault | router init | ok | 44386 | 220326 |
| router/vault | router init, a second time | reverts | 2283 | 2283 |
| router/vault | router put, new holder | ok | 64109 | 250049 |
| router/vault | router put, old holder | ok | 29909 | 54209 |
| router/vault | router take | ok | 37289 | 63889 |
| router/vault | router take, too much | reverts | 2397 | 2397 |
| router/vault | router shares | ok | 2379 | 2379 |
| router/vault | router backing | ok | 7499 | 7999 |
| router/vault | router proxy | ok | 4941 | 5341 |
| router/vault | router receive, by another | reverts | 2160 | 2160 |
| router/vault | router, a byte short | reverts | 170 | 170 |
| router/vault | router, value where none is taken | reverts | 170 | 170 |
| factory/factory | deploy, first | ok | 137314 | 805540 |
| factory/factory | deploy, later | ok | 120214 | 707620 |
| factory/factory | deploy, a taken address | reverts | 16494371 | 16499964 |
| factory/factory | deploy, for the factory | reverts | 107 | 107 |
| factory/factory | spawn | ok | 117840 | 705246 |
| factory/factory | collect | ok | 98933 | 408019 |
| factory/factory | collect, nothing there | ok | 98933 | 591619 |
| factory/factory | inspect, a wallet | ok | 5186 | 5686 |
| factory/factory | inspect, nobody | ok | 5186 | 5686 |
| factory/factory | unknown selector | reverts | 104 | 104 |
| factory/factory | a byte short | reverts | 86 | 86 |
| factory/factory | value where none is taken | reverts | 86 | 86 |
| factory/factory | wallet receive | ok | 21 | 21 |
| factory/factory | wallet owner | ok | 2222 | 2222 |
| factory/factory | wallet pay | ok | 11615 | 14315 |
| factory/factory | wallet pay, by another | reverts | 2281 | 2281 |
| factory/factory | wallet pay, a revert | reverts | 11650 | 14350 |
| factory/factory | wallet close, by another | reverts | 2298 | 2298 |
| factory/factory | wallet close | ok | 9893 | 10293 |
| factory/factory | wallet, unknown selector | reverts | 125 | 125 |
| batch | creation transaction | ok | 195218 | 1101632 |
| batch | batchTransfer, none | ok | 2762 | 2762 |
| batch | batchTransfer, 1, new holder | ok | 29658 | 124878 |
| batch | batchTransfer, 1, old holder | ok | 12558 | 26958 |
| batch | batchTransfer, 4, old holder | ok | 19146 | 33546 |
| batch | batchTransfer, 20, old holder | ok | 54282 | 68682 |
| batch | batchTransfer, over the balance | reverts | 9668 | 16868 |
| batch | batchTransfer, two lengths | reverts | 414 | 414 |
| batch | balanceOf | ok | 2280 | 2280 |
| batch | totalSupply | ok | 2175 | 2175 |
| batch | unknown selector | reverts | 79 | 79 |
| payouts | payAll, none | ok | 2646 | 2646 |
| payouts | payAll, 1 | ok | 33408 | 124128 |
| payouts | payAll, 4 | ok | 43894 | 61094 |
| payouts | payAll, the second refuses | reverts | 20715 | 26115 |
| payouts | payAll, two lengths | reverts | 371 | 371 |
| payouts | payOne | ok | 14514 | 24414 |
| payouts | payOne, told | ok | 14678 | 24578 |
| payouts | payOne, told in vain, first | ok | 36849 | 134769 |
| payouts | payOne, told in vain, later | ok | 19749 | 36849 |
| payouts | payOne, refused | reverts | 9485 | 12185 |
| payouts | makeAll, none | ok | 2265 | 2265 |
| payouts | makeAll, 1 | ok | 78255 | 428341 |
| payouts | makeAll, 3 | ok | 173129 | 966727 |
| payouts | makeAll, 8 | ok | 453064 | 2557492 |
| payouts | makeAll, 20 | ok | 1124908 | 6375328 |
| payouts | makeAll, the second is taken | reverts | 16495408 | 16211449 |
| payouts | unknown selector | reverts | 79 | 79 |
| errors | deposit, new holder | ok | 24434 | 112454 |
| errors | deposit, old holder | ok | 7334 | 14534 |
| errors | withdraw | ok | 14199 | 23699 |
| errors | withdraw, too much | reverts | 4476 | 4476 |
| errors | withdrawPlain | ok | 14223 | 23723 |
| errors | withdrawPlain, too much | reverts | 4470 | 4470 |
| errors | sum, 1 | ok | 22573 | 110493 |
| errors | sum, 3 | ok | 5711 | 12811 |
| errors | sum, the second is over | reverts | 544 | 544 |
| errors | range | ok | 298 | 298 |
| errors | range, low is zero | reverts | 201 | 201 |
| errors | range, below | reverts | 276 | 276 |
| errors | range, above | reverts | 320 | 320 |
| errors | close, by another | reverts | 2253 | 2253 |
| errors | close | ok | 5153 | 12353 |
| errors | deposit, closed | reverts | 2231 | 2231 |
| errors | withdraw, closed | reverts | 2258 | 2258 |
| errors | withdrawPlain, closed | reverts | 2267 | 2267 |
| errors | unknown selector | reverts | 160 | 160 |
| errors | a byte short | reverts | 109 | 109 |
| errors | value where none is taken | reverts | 109 | 109 |
| deployer | creation transaction | ok | 164900 | 954128 |
| deployer | operator | ok | 101 | 101 |
| deployer | make, by the operator | ok | 83285 | 440671 |
| deployer | make, by another | reverts | 2283 | 2283 |
| deployer | make, zero | reverts | 2306 | 2306 |
| deployer | make, a taken address | reverts | 16494707 | 16500413 |
| deployer | open, by another | reverts | 157 | 157 |
| deployer | open | ok | 5176 | 12376 |
| deployer | make, opened | ok | 66185 | 342751 |
| deployer | open, off | ok | 5176 | 12376 |
| deployer | unknown selector | reverts | 82 | 82 |
| deployer | a byte short | reverts | 108 | 108 |
| deployer | value where none is taken | reverts | 108 | 108 |
| pool | creation transaction | ok | 799966 | 5494726 |
| pool | swap, no shares yet | reverts | 2588 | 2588 |
| pool | seed | ok | 75082 | 339942 |
| pool | seed, a second time | reverts | 2544 | 2544 |
| pool | swap, new price sums | ok | 63755 | 254995 |
| pool | swap, later | ok | 29555 | 59155 |
| pool | swap, in the same second | ok | 23955 | 39155 |
| pool | swap, the other way | ok | 23955 | 39155 |
| pool | swap, expired | reverts | 464 | 464 |
| pool | swap, less than asked | reverts | 9732 | 9732 |
| pool | swap, nothing out | reverts | 9731 | 9731 |
| pool | mint, new holder | ok | 45781 | 149001 |
| pool | mint, old holder | ok | 28681 | 51081 |
| pool | mint, more than allowed | reverts | 9606 | 9606 |
| pool | burn | ok | 28683 | 51083 |
| pool | burn, less than asked | reverts | 14622 | 21822 |
| pool | burn, too much | reverts | 11568 | 11568 |
| pool | burn, all of it | ok | 28683 | 51083 |
| pool | collect | ok | 11217 | 19217 |
| pool | collect, nothing there | ok | 8417 | 9217 |
| pool | collect, by another | reverts | 326 | 326 |
| pool | setFee | ok | 6248 | 13448 |
| pool | setFee, too high | reverts | 210 | 210 |
| pool | setFee, by another | reverts | 199 | 199 |
| pool | reserves | ok | 2263 | 2263 |
| pool | sharesOf | ok | 2303 | 2303 |
| pool | swap, the token refuses | reverts | 18781 | 33581 |
| pool | unknown selector | reverts | 221 | 221 |
| pool | a byte short | reverts | 195 | 195 |
| pool | value where none is taken | reverts | 195 | 195 |

| Project | Runtime bytes | Deposit, Osaka | Deposit, Glamsterdam |
| --- | --- | --- | --- |
| erc20 | 900 | 180000 | 1377000 |
| vault | 757 | 151400 | 1158210 |
| permit | 928 | 185600 | 1419840 |
| erc721 | 680 | 136000 | 1040400 |
| router/vault | 680 | 136000 | 1040400 |
| router/router | 610 | 122000 | 933300 |
| factory/factory | 734 | 146800 | 1123020 |
| factory/wallet | 181 | 36200 | 276930 |
| batch | 433 | 86600 | 662490 |
| payouts | 692 | 138400 | 1058760 |
| errors | 753 | 150600 | 1152090 |
| deployer | 379 | 75800 | 579870 |
| pool | 3251 | 650200 | 4974030 |

## What the stack costs

`--stack` splits a call that succeeds in two. *Fixed* is storage, logs, calls,
creations and precompiles, which no arrangement of the stack changes. *The
rest* is what the code decides on, by kind of opcode. These are hot methods of
four projects and two views, under Osaka:

| Project | Path | Gas | Fixed | The rest | SWAP, POP | DUP | PUSH | Memory | Jumps | Computing | SWAP, POP of the rest |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| erc20 | transfer, old holder | 12167 | 11756 | 411 | 21 | 51 | 96 | 21 | 81 | 141 | 5.1% |
| erc20 | transferFrom, old holder | 17416 | 16756 | 660 | 28 | 84 | 142 | 33 | 121 | 252 | 4.2% |
| vault | deposit, later | 15498 | 15000 | 498 | 24 | 66 | 143 | 6 | 150 | 109 | 4.8% |
| vault | fields | 6586 | 6300 | 286 | 35 | 21 | 92 | 42 | 41 | 55 | 12.2% |
| payouts | payAll, 4 | 43894 | 42724 | 1170 | 81 | 252 | 275 | 18 | 256 | 288 | 6.9% |
| payouts | payOne, told | 14678 | 14400 | 278 | 11 | 33 | 98 | 15 | 74 | 47 | 4.0% |
| payouts | makeAll, 3 | 173129 | 172562 | 567 | 24 | 84 | 173 | 18 | 174 | 94 | 4.2% |
| pool | swap, in the same second | 23955 | 22300 | 1655 | 169 | 342 | 356 | 54 | 310 | 424 | 10.2% |
| pool | swap, later | 29555 | 27900 | 1655 | 169 | 342 | 356 | 54 | 310 | 424 | 10.2% |
| pool | swap, new price sums | 63755 | 62100 | 1655 | 169 | 342 | 356 | 54 | 310 | 424 | 10.2% |
| pool | mint, old holder | 28681 | 27300 | 1381 | 135 | 234 | 344 | 69 | 278 | 321 | 9.8% |
| pool | burn | 28683 | 27400 | 1283 | 107 | 222 | 332 | 60 | 257 | 305 | 8.3% |
| pool | seed | 75082 | 74100 | 982 | 65 | 129 | 290 | 66 | 227 | 205 | 6.6% |
| pool | collect | 11217 | 10532 | 685 | 21 | 75 | 242 | 45 | 175 | 127 | 3.1% |
| pool | reserves | 2263 | 2100 | 163 | 17 | 15 | 58 | 18 | 21 | 34 | 10.4% |

The figures decide whether the layout needs a second layer that plans the
stack across a whole method. It is worth its cost if SWAP and POP take more
than 15% of the rest, or if no layout reaches a word. Neither holds. The
largest share of all 119 paths that `--stack` prints is 12.2%, in `fields` of
tests/vault. The code of tests/pool has up to 22 words on the stack. The kept
layouts reach each word they use and spill none to memory. One kind of
candidate, which keeps local words in memory, does fail there for want of
reach, and another is taken.

`--against` does not read this table. Print it again after a change to the
layout.
