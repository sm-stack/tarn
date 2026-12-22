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
```

The second compares with this page and fails where a call that succeeds costs
more. An optimization goes in only if none does. Build the projects first.

| Project | Path | Ends | Osaka | Glamsterdam |
| --- | --- | --- | --- | --- |
| erc20 | creation transaction | ok | 373105 | 2327837 |
| erc20 | transfer, new holder | ok | 29310 | 124530 |
| erc20 | transfer, old holder | ok | 12210 | 26610 |
| erc20 | transfer, to the sender | ok | 7410 | 14610 |
| erc20 | transfer, all of it | ok | 12210 | 26610 |
| erc20 | transfer, too much | reverts | 2425 | 2425 |
| erc20 | approve, new | ok | 24250 | 112170 |
| erc20 | approve, again | ok | 7150 | 14250 |
| erc20 | transferFrom, new holder | ok | 34569 | 136989 |
| erc20 | transferFrom, old holder | ok | 17469 | 39069 |
| erc20 | transferFrom, over the allowance | reverts | 2586 | 2586 |
| erc20 | approve, infinite | ok | 7150 | 14250 |
| erc20 | transferFrom, infinite | ok | 14536 | 28936 |
| erc20 | transferFrom, infinite, too much | reverts | 4754 | 4754 |
| erc20 | totalSupply | ok | 2207 | 2207 |
| erc20 | balanceOf | ok | 2318 | 2318 |
| erc20 | allowance | ok | 2431 | 2431 |
| erc20 | name | ok | 264 | 264 |
| erc20 | symbol | ok | 286 | 286 |
| erc20 | decimals | ok | 284 | 284 |
| erc20 | initialize, a second time | reverts | 2223 | 2223 |
| erc20 | unknown selector | reverts | 241 | 241 |
| erc20 | a byte short | reverts | 182 | 182 |
| erc20 | value where none is taken | reverts | 182 | 182 |
| erc20 | initialize | ok | 68306 | 332166 |
| vault | creation transaction | ok | 298632 | 1902034 |
| vault | deposit, first | ok | 49889 | 233129 |
| vault | deposit, later | ok | 15689 | 37289 |
| vault | deposit, the same words | ok | 12889 | 27289 |
| vault | deposit, over the cap | reverts | 12776 | 27176 |
| vault | deposit, a sum past 256 bits | reverts | 5379 | 12579 |
| vault | setOwner | ok | 5250 | 12450 |
| vault | setFee | ok | 6703 | 13903 |
| vault | setPaused | ok | 5273 | 12473 |
| vault | deposit, paused | reverts | 2351 | 2351 |
| vault | setOwner, by another | reverts | 213 | 213 |
| vault | setFee, by another | reverts | 236 | 236 |
| vault | setPaused, by another | reverts | 235 | 235 |
| vault | admin | ok | 111 | 111 |
| vault | cap | ok | 127 | 127 |
| vault | fields | ok | 6615 | 6615 |
| vault | unknown selector | reverts | 178 | 178 |
| vault | a byte short | reverts | 208 | 208 |
| vault | value where none is taken | reverts | 208 | 208 |
| permit | creation transaction | ok | 337259 | 2116279 |
| permit | permit, expired | reverts | 286 | 286 |
| permit | permit, another signer | reverts | 6073 | 6073 |
| permit | permit | ok | 50116 | 226056 |
| permit | permit, used | reverts | 6073 | 6073 |
| permit | transferFrom, new holder | ok | 34567 | 136987 |
| permit | transferFrom, old holder | ok | 17467 | 39067 |
| permit | transferFrom, to the owner | ok | 12667 | 27067 |
| permit | transferFrom, over the allowance | reverts | 2574 | 2574 |
| permit | totalSupply | ok | 2191 | 2191 |
| permit | balanceOf | ok | 2302 | 2302 |
| permit | allowance | ok | 2417 | 2417 |
| permit | nonces | ok | 2346 | 2346 |
| permit | DOMAIN_SEPARATOR | ok | 298 | 298 |
| permit | unknown selector | reverts | 181 | 181 |
| permit | a byte short | reverts | 253 | 253 |
| permit | value where none is taken | reverts | 253 | 253 |
| erc721 | creation transaction | ok | 234694 | 1501336 |
| erc721 | mint, new holder | ok | 46576 | 222616 |
| erc721 | mint, old holder | ok | 29476 | 124696 |
| erc721 | mint, by another | reverts | 254 | 254 |
| erc721 | mint, a second time | reverts | 2480 | 2480 |
| erc721 | mint, to nobody | reverts | 282 | 282 |
| erc721 | transferFrom, by the owner | ok | 36891 | 139311 |
| erc721 | transferFrom, to the owner | ok | 12191 | 19391 |
| erc721 | approve | ok | 26453 | 114373 |
| erc721 | approve, by another | reverts | 2388 | 2388 |
| erc721 | approve, no token | reverts | 2365 | 2365 |
| erc721 | getApproved | ok | 4491 | 4491 |
| erc721 | transferFrom, by another | reverts | 4687 | 4687 |
| erc721 | transferFrom, approved | ok | 22591 | 51391 |
| erc721 | transferFrom, not the owner | reverts | 2443 | 2443 |
| erc721 | transferFrom, to nobody | reverts | 2474 | 2474 |
| erc721 | transferFrom, no token | reverts | 2411 | 2411 |
| erc721 | ownerOf | ok | 2302 | 2302 |
| erc721 | ownerOf, no token | reverts | 2295 | 2295 |
| erc721 | getApproved, no token | reverts | 2317 | 2317 |
| erc721 | balanceOf | ok | 2296 | 2296 |
| erc721 | balanceOf, nobody | reverts | 122 | 122 |
| erc721 | unknown selector | reverts | 153 | 153 |
| erc721 | a byte short | reverts | 203 | 203 |
| erc721 | value where none is taken | reverts | 203 | 203 |
| router/vault | vault deposit, first | ok | 45998 | 222038 |
| router/vault | vault deposit, new holder | ok | 28898 | 124118 |
| router/vault | vault deposit, old holder | ok | 11798 | 26198 |
| router/vault | vault receive | ok | 11702 | 26102 |
| router/vault | vault receive, no value | ok | 6102 | 6102 |
| router/vault | vault fallback | ok | 11947 | 26347 |
| router/vault | vault fallback, no value | reverts | 276 | 276 |
| router/vault | vault withdraw | ok | 18900 | 35600 |
| router/vault | vault withdraw, all of it | ok | 18900 | 35600 |
| router/vault | vault withdraw, too much | reverts | 2624 | 2624 |
| router/vault | vault total | ok | 2312 | 2312 |
| router/vault | vault balanceOf | ok | 2444 | 2444 |
| router/vault | vault across | ok | 7793 | 8293 |
| router/vault | vault across, no code | reverts | 2956 | 3456 |
| router/vault | vault across, a revert | reverts | 3158 | 3658 |
| router/vault | vault, a byte short | reverts | 163 | 163 |
| router/vault | vault, value where none is taken | reverts | 163 | 163 |
| router/vault | router init | ok | 44403 | 220343 |
| router/vault | router init, a second time | reverts | 2286 | 2286 |
| router/vault | router put, new holder | ok | 64189 | 250129 |
| router/vault | router put, old holder | ok | 29989 | 54289 |
| router/vault | router take | ok | 37410 | 64010 |
| router/vault | router take, too much | reverts | 2448 | 2448 |
| router/vault | router shares | ok | 2449 | 2449 |
| router/vault | router backing | ok | 7673 | 8173 |
| router/vault | router proxy | ok | 5030 | 5430 |
| router/vault | router receive, by another | reverts | 2165 | 2165 |
| router/vault | router, a byte short | reverts | 211 | 211 |
| router/vault | router, value where none is taken | reverts | 211 | 211 |
| factory/factory | deploy, first | ok | 148202 | 888260 |
| factory/factory | deploy, later | ok | 131102 | 790340 |
| factory/factory | deploy, a taken address | reverts | 16494375 | 16499969 |
| factory/factory | deploy, for the factory | reverts | 128 | 128 |
| factory/factory | spawn | ok | 128704 | 787942 |
| factory/factory | collect | ok | 109871 | 490789 |
| factory/factory | collect, nothing there | ok | 109871 | 674389 |
| factory/factory | inspect, a wallet | ok | 5200 | 5700 |
| factory/factory | inspect, nobody | ok | 5200 | 5700 |
| factory/factory | unknown selector | reverts | 106 | 106 |
| factory/factory | a byte short | reverts | 91 | 91 |
| factory/factory | value where none is taken | reverts | 91 | 91 |
| factory/factory | wallet receive | ok | 24 | 24 |
| factory/factory | wallet owner | ok | 2229 | 2229 |
| factory/factory | wallet pay | ok | 11656 | 14356 |
| factory/factory | wallet pay, by another | reverts | 2305 | 2305 |
| factory/factory | wallet pay, a revert | reverts | 11691 | 14391 |
| factory/factory | wallet close, by another | reverts | 2345 | 2345 |
| factory/factory | wallet close | ok | 9948 | 10348 |
| factory/factory | wallet, unknown selector | reverts | 164 | 164 |
| payouts | payAll, none | ok | 2666 | 2666 |
| payouts | payAll, 1 | ok | 33537 | 124257 |
| payouts | payAll, 4 | ok | 44350 | 61550 |
| payouts | payAll, the second refuses | reverts | 20933 | 26333 |
| payouts | payAll, two lengths | reverts | 378 | 378 |
| payouts | payOne | ok | 14566 | 24466 |
| payouts | payOne, told | ok | 14737 | 24637 |
| payouts | payOne, told in vain, first | ok | 36912 | 134832 |
| payouts | payOne, told in vain, later | ok | 19812 | 36912 |
| payouts | payOne, refused | reverts | 9521 | 12221 |
| payouts | makeAll, none | ok | 2306 | 2306 |
| payouts | makeAll, 1 | ok | 78311 | 428397 |
| payouts | makeAll, 3 | ok | 173215 | 966813 |
| payouts | makeAll, the second is taken | reverts | 16495413 | 16211454 |
| payouts | unknown selector | reverts | 103 | 103 |
| errors | deposit, new holder | ok | 24457 | 112477 |
| errors | deposit, old holder | ok | 7357 | 14557 |
| errors | withdraw | ok | 14248 | 23748 |
| errors | withdraw, too much | reverts | 4502 | 4502 |
| errors | withdrawPlain | ok | 14272 | 23772 |
| errors | withdrawPlain, too much | reverts | 4494 | 4494 |
| errors | sum, 1 | ok | 22625 | 110545 |
| errors | sum, 3 | ok | 5819 | 12919 |
| errors | sum, the second is over | reverts | 601 | 601 |
| errors | range | ok | 313 | 313 |
| errors | range, low is zero | reverts | 209 | 209 |
| errors | range, below | reverts | 283 | 283 |
| errors | range, above | reverts | 332 | 332 |
| errors | close, by another | reverts | 2281 | 2281 |
| errors | close | ok | 5171 | 12371 |
| errors | deposit, closed | reverts | 2240 | 2240 |
| errors | withdraw, closed | reverts | 2267 | 2267 |
| errors | withdrawPlain, closed | reverts | 2276 | 2276 |
| errors | unknown selector | reverts | 162 | 162 |
| errors | a byte short | reverts | 114 | 114 |
| errors | value where none is taken | reverts | 114 | 114 |
| deployer | creation transaction | ok | 171710 | 1002174 |
| deployer | operator | ok | 105 | 105 |
| deployer | make, by the operator | ok | 83313 | 440699 |
| deployer | make, by another | reverts | 2294 | 2294 |
| deployer | make, zero | reverts | 2317 | 2317 |
| deployer | make, a taken address | reverts | 16494711 | 16500417 |
| deployer | open, by another | reverts | 163 | 163 |
| deployer | open | ok | 5190 | 12390 |
| deployer | make, opened | ok | 66213 | 342779 |
| deployer | open, off | ok | 5190 | 12390 |
| deployer | unknown selector | reverts | 84 | 84 |
| deployer | a byte short | reverts | 114 | 114 |
| deployer | value where none is taken | reverts | 114 | 114 |
| pool | creation transaction | ok | 1030059 | 7134817 |
| pool | swap, no shares yet | reverts | 2608 | 2608 |
| pool | seed | ok | 75443 | 340303 |
| pool | seed, a second time | reverts | 2554 | 2554 |
| pool | swap, new price sums | ok | 64247 | 255487 |
| pool | swap, later | ok | 30047 | 59647 |
| pool | swap, in the same second | ok | 24447 | 39647 |
| pool | swap, the other way | ok | 24447 | 39647 |
| pool | swap, expired | reverts | 474 | 474 |
| pool | swap, less than asked | reverts | 9853 | 9853 |
| pool | swap, nothing out | reverts | 9845 | 9845 |
| pool | mint, new holder | ok | 46081 | 149301 |
| pool | mint, old holder | ok | 28981 | 51381 |
| pool | mint, more than allowed | reverts | 9652 | 9652 |
| pool | burn | ok | 28972 | 51372 |
| pool | burn, less than asked | reverts | 14731 | 21931 |
| pool | burn, too much | reverts | 11643 | 11643 |
| pool | burn, all of it | ok | 28972 | 51372 |
| pool | collect | ok | 11290 | 19290 |
| pool | collect, nothing there | ok | 8490 | 9290 |
| pool | collect, by another | reverts | 340 | 340 |
| pool | setFee | ok | 6285 | 13485 |
| pool | setFee, too high | reverts | 219 | 219 |
| pool | setFee, by another | reverts | 212 | 212 |
| pool | reserves | ok | 2286 | 2286 |
| pool | sharesOf | ok | 2316 | 2316 |
| pool | swap, the token refuses | reverts | 19247 | 34047 |
| pool | unknown selector | reverts | 220 | 220 |
| pool | a byte short | reverts | 197 | 197 |
| pool | value where none is taken | reverts | 197 | 197 |

| Project | Runtime bytes | Deposit, Osaka | Deposit, Glamsterdam |
| --- | --- | --- | --- |
| erc20 | 1155 | 231000 | 1767150 |
| vault | 959 | 191800 | 1467270 |
| permit | 1089 | 217800 | 1666170 |
| erc721 | 804 | 160800 | 1230120 |
| router/vault | 964 | 192800 | 1474920 |
| router/router | 746 | 149200 | 1141380 |
| factory/factory | 878 | 175600 | 1343340 |
| factory/wallet | 235 | 47000 | 359550 |
| payouts | 1029 | 205800 | 1574370 |
| errors | 932 | 186400 | 1425960 |
| deployer | 410 | 82000 | 627300 |
| pool | 4311 | 862200 | 6595830 |
