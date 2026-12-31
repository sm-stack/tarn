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

In `market`, `flash` and `ticks` a row that sends `bytes` on includes what the callee
spends: a supplier that is an EIP-7702 account with a STOP for its code, or a
token and a borrower that only answer.

`region` is tests/region as its Tarn.toml builds it, for size. `region, for gas`
is the same source with `opt = "gas"`, from the `out/Gas.hex` that
`make -C tests/region check` leaves. `region/bytes` has three methods that share
such a region and two that write bytes of any length. In `dynamic`, `ask` calls a
contract that is only a STOP.

```bash
cargo run --release -p evmrun --example txgas                  # print the tables
cargo run --release -p evmrun --example txgas -- --against docs/design/tx-gas.md
cargo run --release -p evmrun --example txgas -- --stack       # what the code itself spends, by kind of opcode
```

The second compares with this page. It fails where a call that succeeds costs
more, or one that reverts costs over 16 more, under either fork. Each revert
that costs more is listed below the table, also one within the 16.
`make check-tx` ends with it, and an optimization goes in only if it passes.
Build the projects first.

Consecutive checked arithmetic with the same panic bytes can share one
jump. Successful calls pay for fewer tests of control flow. A call that
would fail early can finish the straight-line arithmetic for the remaining
checks before reverting with exactly the same bytes. This extra arithmetic
is an approved exception to the 16-gas limit on failures. A different panic,
a selector or length check, an effect, a hash or a loop boundary ends the
run. The exception does not change the budget for successful calls.

The order in which a table asks for its methods is outside that rule: the build
[chooses it](../../formal/Tarn/Tx/DESIGN.md) for the whole table, and a method can
[cost more](#what-the-order-of-the-table-costs) than in the order of the source.
So is a test that a method has more than it had, as [that of a
length](#what-the-bound-of-a-length-costs).

| Project | Path | Ends | Osaka | Glamsterdam |
| --- | --- | --- | --- | --- |
| erc20 | creation transaction | ok | 318665 | 1939519 |
| erc20 | transfer, new holder | ok | 29259 | 124479 |
| erc20 | transfer, old holder | ok | 12159 | 26559 |
| erc20 | transfer, to the sender | ok | 7359 | 14559 |
| erc20 | transfer, all of it | ok | 12159 | 26559 |
| erc20 | transfer, too much | reverts | 2406 | 2406 |
| erc20 | approve, new | ok | 24163 | 112083 |
| erc20 | approve, again | ok | 7063 | 14163 |
| erc20 | transferFrom, new holder | ok | 34451 | 136871 |
| erc20 | transferFrom, old holder | ok | 17351 | 38951 |
| erc20 | transferFrom, over the allowance | reverts | 2497 | 2497 |
| erc20 | approve, infinite | ok | 7063 | 14163 |
| erc20 | transferFrom, infinite | ok | 14422 | 28822 |
| erc20 | transferFrom, infinite, too much | reverts | 4665 | 4665 |
| erc20 | totalSupply | ok | 2226 | 2226 |
| erc20 | balanceOf | ok | 2309 | 2309 |
| erc20 | allowance | ok | 2409 | 2409 |
| erc20 | name | ok | 170 | 170 |
| erc20 | symbol | ok | 169 | 169 |
| erc20 | decimals | ok | 167 | 167 |
| erc20 | initialize, a second time | reverts | 2255 | 2255 |
| erc20 | unknown selector | reverts | 109 | 109 |
| erc20 | a byte short | reverts | 173 | 173 |
| erc20 | value where none is taken | reverts | 173 | 173 |
| erc20 | initialize | ok | 68326 | 332186 |
| vault | creation transaction | ok | 253748 | 1583134 |
| vault | deposit, first | ok | 49626 | 232766 |
| vault | deposit, later | ok | 15426 | 36926 |
| vault | deposit, the same words | ok | 12626 | 26926 |
| vault | deposit, over the cap | reverts | 12515 | 26815 |
| vault | deposit, a sum past 256 bits | reverts | 5263 | 12463 |
| vault | setOwner | ok | 5207 | 12407 |
| vault | setFee | ok | 6638 | 13838 |
| vault | setPaused | ok | 5234 | 12434 |
| vault | deposit, paused | reverts | 2272 | 2272 |
| vault | setOwner, by another | reverts | 186 | 186 |
| vault | setFee, by another | reverts | 186 | 186 |
| vault | setPaused, by another | reverts | 204 | 204 |
| vault | admin | ok | 151 | 151 |
| vault | cap | ok | 146 | 146 |
| vault | fields | ok | 6562 | 6562 |
| vault | unknown selector | reverts | 111 | 111 |
| vault | a byte short | reverts | 136 | 136 |
| vault | value where none is taken | reverts | 136 | 136 |
| permit | creation transaction | ok | 306363 | 1896493 |
| permit | permit, expired | reverts | 229 | 229 |
| permit | permit, another signer | reverts | 5990 | 5990 |
| permit | permit | ok | 50022 | 225962 |
| permit | permit, used | reverts | 5990 | 5990 |
| permit | transferFrom, new holder | ok | 34431 | 136851 |
| permit | transferFrom, old holder | ok | 17331 | 38931 |
| permit | transferFrom, to the owner | ok | 12531 | 26931 |
| permit | transferFrom, over the allowance | reverts | 2473 | 2473 |
| permit | totalSupply | ok | 2210 | 2210 |
| permit | balanceOf | ok | 2315 | 2315 |
| permit | allowance | ok | 2398 | 2398 |
| permit | nonces | ok | 2333 | 2333 |
| permit | DOMAIN_SEPARATOR | ok | 251 | 251 |
| permit | unknown selector | reverts | 114 | 114 |
| permit | a byte short | reverts | 179 | 179 |
| permit | value where none is taken | reverts | 179 | 179 |
| erc721 | creation transaction | ok | 206039 | 1297091 |
| erc721 | mint, new holder | ok | 46506 | 222546 |
| erc721 | mint, old holder | ok | 29406 | 124626 |
| erc721 | mint, by another | reverts | 200 | 200 |
| erc721 | mint, a second time | reverts | 2416 | 2416 |
| erc721 | mint, to nobody | reverts | 220 | 220 |
| erc721 | transferFrom, by the owner | ok | 36818 | 139238 |
| erc721 | transferFrom, to the owner | ok | 12118 | 19318 |
| erc721 | approve | ok | 26412 | 114332 |
| erc721 | approve, by another | reverts | 2364 | 2364 |
| erc721 | approve, no token | reverts | 2340 | 2340 |
| erc721 | getApproved | ok | 4458 | 4458 |
| erc721 | transferFrom, by another | reverts | 4628 | 4628 |
| erc721 | transferFrom, approved | ok | 22518 | 51318 |
| erc721 | transferFrom, not the owner | reverts | 2403 | 2403 |
| erc721 | transferFrom, to nobody | reverts | 2423 | 2423 |
| erc721 | transferFrom, no token | reverts | 2382 | 2382 |
| erc721 | ownerOf | ok | 2320 | 2320 |
| erc721 | ownerOf, no token | reverts | 2313 | 2313 |
| erc721 | getApproved, no token | reverts | 2289 | 2289 |
| erc721 | balanceOf | ok | 2308 | 2308 |
| erc721 | balanceOf, nobody | reverts | 131 | 131 |
| erc721 | unknown selector | reverts | 108 | 108 |
| erc721 | a byte short | reverts | 176 | 176 |
| erc721 | value where none is taken | reverts | 176 | 176 |
| router/vault | vault deposit, first | ok | 45971 | 222011 |
| router/vault | vault deposit, new holder | ok | 28871 | 124091 |
| router/vault | vault deposit, old holder | ok | 11771 | 26171 |
| router/vault | vault receive | ok | 11679 | 26079 |
| router/vault | vault receive, no value | ok | 6079 | 6079 |
| router/vault | vault fallback | ok | 11847 | 26247 |
| router/vault | vault fallback, no value | reverts | 194 | 194 |
| router/vault | vault withdraw | ok | 18848 | 35548 |
| router/vault | vault withdraw, all of it | ok | 18848 | 35548 |
| router/vault | vault withdraw, too much | reverts | 2590 | 2590 |
| router/vault | vault total | ok | 2263 | 2263 |
| router/vault | vault balanceOf | ok | 2374 | 2374 |
| router/vault | vault across | ok | 7601 | 8101 |
| router/vault | vault across, no code | reverts | 2858 | 3358 |
| router/vault | vault across, a revert | reverts | 3040 | 3540 |
| router/vault | vault, a byte short | reverts | 143 | 143 |
| router/vault | vault, value where none is taken | reverts | 143 | 143 |
| router/vault | router init | ok | 44386 | 220326 |
| router/vault | router init, a second time | reverts | 2283 | 2283 |
| router/vault | router put, new holder | ok | 64109 | 250049 |
| router/vault | router put, old holder | ok | 29909 | 54209 |
| router/vault | router take | ok | 37289 | 63889 |
| router/vault | router take, too much | reverts | 2397 | 2397 |
| router/vault | router shares | ok | 2379 | 2379 |
| router/vault | router backing | ok | 7496 | 7996 |
| router/vault | router proxy | ok | 4938 | 5338 |
| router/vault | router receive, by another | reverts | 2160 | 2160 |
| router/vault | router, a byte short | reverts | 170 | 170 |
| router/vault | router, value where none is taken | reverts | 170 | 170 |
| factory/factory | deploy, first | ok | 135314 | 790240 |
| factory/factory | deploy, later | ok | 118214 | 692320 |
| factory/factory | deploy, a taken address | reverts | 16494371 | 16499964 |
| factory/factory | deploy, for the factory | reverts | 107 | 107 |
| factory/factory | spawn | ok | 115840 | 689946 |
| factory/factory | collect | ok | 96933 | 392719 |
| factory/factory | collect, nothing there | ok | 96933 | 576319 |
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
| batch | creation transaction | ok | 200882 | 1143212 |
| batch | batchTransfer, none | ok | 2808 | 2808 |
| batch | batchTransfer, 1, new holder | ok | 29702 | 124922 |
| batch | batchTransfer, 1, old holder | ok | 12602 | 27002 |
| batch | batchTransfer, 4, old holder | ok | 19184 | 33584 |
| batch | batchTransfer, 20, old holder | ok | 54288 | 68688 |
| batch | batchTransfer, over the balance | reverts | 9712 | 16912 |
| batch | batchTransfer, two lengths | reverts | 460 | 460 |
| batch | balanceOf | ok | 2280 | 2280 |
| batch | totalSupply | ok | 2175 | 2175 |
| batch | unknown selector | reverts | 79 | 79 |
| payouts | payAll, none | ok | 2695 | 2695 |
| payouts | payAll, 1 | ok | 33455 | 124175 |
| payouts | payAll, 4 | ok | 43935 | 61135 |
| payouts | payAll, the second refuses | reverts | 20762 | 26162 |
| payouts | payAll, two lengths | reverts | 425 | 425 |
| payouts | payOne | ok | 14514 | 24414 |
| payouts | payOne, told | ok | 14678 | 24578 |
| payouts | payOne, told in vain, first | ok | 36849 | 134769 |
| payouts | payOne, told in vain, later | ok | 19749 | 36849 |
| payouts | payOne, refused | reverts | 9485 | 12185 |
| payouts | makeAll, none | ok | 2265 | 2265 |
| payouts | makeAll, 1 | ok | 78253 | 428339 |
| payouts | makeAll, 3 | ok | 173123 | 966721 |
| payouts | makeAll, 8 | ok | 453048 | 2557476 |
| payouts | makeAll, 20 | ok | 1124868 | 6375288 |
| payouts | makeAll, the second is taken | reverts | 16495408 | 16211449 |
| payouts | unknown selector | reverts | 79 | 79 |
| errors | deposit, new holder | ok | 24431 | 112451 |
| errors | deposit, old holder | ok | 7331 | 14531 |
| errors | withdraw | ok | 14197 | 23697 |
| errors | withdraw, too much | reverts | 4474 | 4474 |
| errors | withdrawPlain | ok | 14198 | 23698 |
| errors | withdrawPlain, too much | reverts | 4445 | 4445 |
| errors | sum, 1 | ok | 22570 | 110490 |
| errors | sum, 3 | ok | 5704 | 12804 |
| errors | sum, the second is over | reverts | 541 | 541 |
| errors | range | ok | 254 | 254 |
| errors | range, low is zero | reverts | 157 | 157 |
| errors | range, below | reverts | 232 | 232 |
| errors | range, above | reverts | 276 | 276 |
| errors | close, by another | reverts | 2273 | 2273 |
| errors | close | ok | 5173 | 12373 |
| errors | deposit, closed | reverts | 2228 | 2228 |
| errors | withdraw, closed | reverts | 2256 | 2256 |
| errors | withdrawPlain, closed | reverts | 2242 | 2242 |
| errors | unknown selector | reverts | 111 | 111 |
| errors | a byte short | reverts | 110 | 110 |
| errors | value where none is taken | reverts | 110 | 110 |
| deployer | creation transaction | ok | 162346 | 935614 |
| deployer | operator | ok | 101 | 101 |
| deployer | make, by the operator | ok | 83279 | 440665 |
| deployer | make, by another | reverts | 2277 | 2277 |
| deployer | make, zero | reverts | 2300 | 2300 |
| deployer | make, a taken address | reverts | 16494706 | 16500413 |
| deployer | open, by another | reverts | 157 | 157 |
| deployer | open | ok | 5176 | 12376 |
| deployer | make, opened | ok | 66179 | 342745 |
| deployer | open, off | ok | 5176 | 12376 |
| deployer | unknown selector | reverts | 82 | 82 |
| deployer | a byte short | reverts | 108 | 108 |
| deployer | value where none is taken | reverts | 108 | 108 |
| checked | average, nothing sold | reverts | 2296 | 2296 |
| checked | mul | ok | 184 | 184 |
| checked | mul, by zero | ok | 184 | 184 |
| checked | mul, a product past 256 bits | reverts | 199 | 199 |
| checked | div | ok | 155 | 155 |
| checked | div, by zero | reverts | 159 | 159 |
| checked | mod | ok | 154 | 154 |
| checked | mod, by zero | reverts | 158 | 158 |
| checked | mix | ok | 323 | 323 |
| checked | mix, by zero | reverts | 277 | 277 |
| checked | literals | ok | 262 | 262 |
| checked | product, 3 | ok | 713 | 713 |
| checked | product, the second is over | reverts | 565 | 565 |
| checked | rank, less | ok | 269 | 269 |
| checked | rank, equal | ok | 274 | 274 |
| checked | rank, greater | ok | 272 | 272 |
| checked | within | ok | 2369 | 2369 |
| checked | within, the owner | ok | 2369 | 2369 |
| checked | sell, first | ok | 28276 | 116296 |
| checked | sell, later | ok | 11176 | 18376 |
| checked | sell, too many | reverts | 2344 | 2344 |
| checked | sell, by another | reverts | 2302 | 2302 |
| checked | average | ok | 2292 | 2292 |
| checked | discount | ok | 2336 | 2336 |
| checked | discount, over a hundred | reverts | 197 | 197 |
| checked | unknown selector | reverts | 115 | 115 |
| checked | a byte short | reverts | 113 | 113 |
| checked | value where none is taken | reverts | 113 | 113 |
| pool | creation transaction | ok | 797138 | 5474608 |
| pool | swap, no shares yet | reverts | 2585 | 2585 |
| pool | seed | ok | 75025 | 339885 |
| pool | seed, a second time | reverts | 2502 | 2502 |
| pool | swap, new price sums | ok | 63719 | 254959 |
| pool | swap, later | ok | 29519 | 59119 |
| pool | swap, in the same second | ok | 23919 | 39119 |
| pool | swap, the other way | ok | 23919 | 39119 |
| pool | swap, expired | reverts | 461 | 461 |
| pool | swap, less than asked | reverts | 9720 | 9720 |
| pool | swap, nothing out | reverts | 9719 | 9719 |
| pool | mint, new holder | ok | 45689 | 148909 |
| pool | mint, old holder | ok | 28589 | 50989 |
| pool | mint, more than allowed | reverts | 9529 | 9529 |
| pool | burn | ok | 28594 | 50994 |
| pool | burn, less than asked | reverts | 14548 | 21748 |
| pool | burn, too much | reverts | 11500 | 11500 |
| pool | burn, all of it | ok | 28594 | 50994 |
| pool | collect | ok | 11117 | 19117 |
| pool | collect, nothing there | ok | 8317 | 9117 |
| pool | collect, by another | reverts | 240 | 240 |
| pool | setFee | ok | 6267 | 13467 |
| pool | setFee, too high | reverts | 229 | 229 |
| pool | setFee, by another | reverts | 218 | 218 |
| pool | reserves | ok | 2308 | 2308 |
| pool | sharesOf | ok | 2325 | 2325 |
| pool | swap, the token refuses | reverts | 18764 | 33564 |
| pool | unknown selector | reverts | 135 | 135 |
| pool | a byte short | reverts | 192 | 192 |
| pool | value where none is taken | reverts | 192 | 192 |
| market | supply, no market | reverts | 2719 | 2719 |
| market | createMarket, first | ok | 47053 | 222993 |
| market | createMarket, later | ok | 29953 | 125073 |
| market | createMarket, a second time | reverts | 2536 | 2536 |
| market | supply, first | ok | 49749 | 225789 |
| market | supply, later | ok | 15549 | 29949 |
| market | supply, 32 bytes sent on | ok | 18509 | 33409 |
| market | supply, 1000 bytes sent on | ok | 18697 | 33597 |
| market | supply, the supplier refuses | reverts | 18528 | 33428 |
| market | supply, the supplier has no code | reverts | 15657 | 30157 |
| market | supply, past 128 bits | reverts | 10131 | 17331 |
| market | supplyCollateral, first | ok | 24842 | 112862 |
| market | supplyCollateral, later | ok | 7742 | 14942 |
| market | supplyCollateral, no market | reverts | 2547 | 2547 |
| market | market | ok | 6643 | 6643 |
| market | position | ok | 4568 | 4568 |
| market | latest | ok | 2332 | 2332 |
| market | collateralPrice | ok | 2951 | 3351 |
| market | borrowRate | ok | 5351 | 5751 |
| market | borrowRate, the model refuses | ok | 5313 | 5713 |
| market | unknown selector | reverts | 195 | 195 |
| market | a byte short | reverts | 353 | 353 |
| market | value where none is taken | reverts | 353 | 353 |
| flash | flashFee | ok | 150 | 150 |
| flash | flashLoan, no bytes | ok | 6289 | 7089 |
| flash | flashLoan, 32 bytes | ok | 6295 | 7095 |
| flash | flashLoan, 1000 bytes | ok | 6484 | 7284 |
| flash | flashLoan, not accepted | reverts | 5995 | 6795 |
| flash | flashLoan, the borrower refuses | reverts | 5939 | 6739 |
| flash | flashLoan, the token refuses | reverts | 3048 | 3448 |
| flash | flashLoan, a token without code | reverts | 3042 | 3442 |
| flash | unknown selector | reverts | 60 | 60 |
| flash | a byte short | reverts | 279 | 279 |
| flash | value where none is taken | reverts | 279 | 279 |
| signed | add, int24 | ok | 308 | 308 |
| signed | add, int256 | ok | 275 | 275 |
| signed | add, int24, too large | reverts | 323 | 323 |
| signed | add, int256, too large | reverts | 290 | 290 |
| signed | sub, int24 | ok | 331 | 331 |
| signed | sub, int256 | ok | 251 | 251 |
| signed | sub, int24, too large | reverts | 346 | 346 |
| signed | sub, int256, too large | reverts | 266 | 266 |
| signed | mul, int24 | ok | 374 | 374 |
| signed | mul, int256 | ok | 324 | 324 |
| signed | mul, int24, too large | reverts | 389 | 389 |
| signed | mul, int256, too large | reverts | 341 | 341 |
| signed | div, int24 | ok | 329 | 329 |
| signed | div, int256 | ok | 321 | 321 |
| signed | div, int256, by zero | reverts | 281 | 281 |
| signed | mod, int24 | ok | 275 | 275 |
| signed | mod, int256 | ok | 252 | 252 |
| signed | mod, int256, by zero | reverts | 256 | 256 |
| signed | div, int256, the least by -1 | reverts | 328 | 328 |
| signed | add, no int24 | reverts | 245 | 245 |
| signed | toI24 | ok | 237 | 237 |
| signed | toI24, too large | reverts | 229 | 229 |
| signed | toU160 | ok | 247 | 247 |
| signed | setTick, first | ok | 66954 | 331014 |
| signed | setTick, later | ok | 10054 | 17254 |
| signed | ticks | ok | 6808 | 6808 |
| signed | owe, first | ok | 22454 | 110474 |
| signed | owe, later | ok | 5354 | 12554 |
| signed | move | ok | 2553 | 2553 |
| signed | move, no range | reverts | 415 | 415 |
| signed | store, first | ok | 66972 | 330832 |
| signed | rate | ok | 9476 | 9876 |
| signed | spacing | ok | 3082 | 3482 |
| signed | unknown selector | reverts | 204 | 204 |
| signed | a byte short | reverts | 235 | 235 |
| signed | value where none is taken | reverts | 235 | 235 |
| ticks | swap, locked | reverts | 2356 | 2356 |
| ticks | initialize | ok | 22318 | 110338 |
| ticks | mint, new ticks | ok | 113448 | 553548 |
| ticks | mint, old ticks | ok | 22348 | 43948 |
| ticks | mint, no multiple of the spacing | reverts | 344 | 344 |
| ticks | swap, no tick | ok | 9585 | 9585 |
| ticks | swap, one tick, a new account | ok | 34697 | 129917 |
| ticks | swap, back | ok | 17597 | 31997 |
| ticks | swap, four ticks, one initialized | ok | 58720 | 80320 |
| ticks | swap, nothing | reverts | 230 | 230 |
| ticks | settle, no bytes | ok | 8512 | 16212 |
| ticks | settle, 32 bytes sent on | ok | 8518 | 16218 |
| ticks | settle, more than is owed | reverts | 2591 | 2591 |
| ticks | richest of 1 | ok | 2768 | 2768 |
| ticks | richest of 10 | ok | 23432 | 23432 |
| ticks | unknown selector | reverts | 176 | 176 |
| ticks | a byte short | reverts | 218 | 218 |
| ticks | value where none is taken | reverts | 218 | 218 |
| std | creation transaction | ok | 302034 | 1865658 |
| std | deposit, first | ok | 51892 | 228332 |
| std | deposit, later | ok | 17692 | 32492 |
| std | withdraw, a part | ok | 15558 | 30358 |
| std | withdraw, the rest | ok | 15558 | 30358 |
| std | withdraw, more than the credit | reverts | 2674 | 2674 |
| std | deposit, the token says nothing | ok | 51934 | 228474 |
| std | deposit, the token refuses | reverts | 7388 | 7788 |
| std | deposit, the token has no code | reverts | 7512 | 8012 |
| std | owner | ok | 2187 | 2187 |
| std | credit | ok | 2444 | 2444 |
| std | setPaused, another caller | reverts | 2352 | 2352 |
| std | setPaused | ok | 5253 | 12453 |
| std | deposit, paused | reverts | 2572 | 2572 |
| std | transferOwnership | ok | 6761 | 13961 |
| std | unknown selector | reverts | 192 | 192 |
| std | a byte short | reverts | 203 | 203 |
| std | value where none is taken | reverts | 203 | 203 |
| names | chain | ok | 371 | 371 |
| names | sides, one side | ok | 22536 | 110456 |
| names | sides, the other | ok | 27414 | 122434 |
| names | turns, 3 | ok | 766 | 766 |
| names | returned | ok | 577 | 577 |
| names | returned, refused | reverts | 159 | 159 |
| names | masked | ok | 304 | 304 |
| names | seen | ok | 2424 | 2424 |
| names | signed, below | ok | 22347 | 110267 |
| names | signed | ok | 5245 | 12345 |
| names | digest, one side | ok | 5201 | 12301 |
| names | digest, the other | ok | 191 | 191 |
| names | put, first | ok | 22293 | 110213 |
| names | put, later | ok | 5193 | 12293 |
| names | put, past the last slot | reverts | 225 | 225 |
| names | item | ok | 2296 | 2296 |
| names | itemSeen | ok | 2275 | 2275 |
| names | bump | ok | 5207 | 12407 |
| names | brief | ok | 490 | 490 |
| names | entry, first | ok | 22361 | 110381 |
| names | entry, later | ok | 5261 | 12461 |
| names | noneThen | ok | 191 | 191 |
| names | noneThen, thrown | reverts | 183 | 183 |
| names | noneElse | ok | 190 | 190 |
| names | noneElse, thrown | reverts | 180 | 180 |
| names | lowThen | ok | 209 | 209 |
| names | lowThen, thrown | reverts | 235 | 235 |
| names | lowElse | ok | 208 | 208 |
| names | lowElse, thrown | reverts | 232 | 232 |
| names | early | ok | 22402 | 110322 |
| names | early, thrown after a write | reverts | 27365 | 24465 |
| names | nested | ok | 22395 | 110315 |
| names | nested, the inner side | reverts | 230 | 230 |
| names | nested, the outer side | reverts | 213 | 213 |
| names | nestedSeen | ok | 2334 | 2334 |
| names | nestedSeen, thrown | reverts | 257 | 257 |
| names | stop, 3 | ok | 491 | 491 |
| names | stop, thrown in the turn | reverts | 901 | 901 |
| names | named, one side | ok | 22340 | 110260 |
| names | named, the other | ok | 244 | 244 |
| names | named, thrown | reverts | 268 | 268 |
| names | unknown selector | reverts | 148 | 148 |
| names | a byte short | reverts | 133 | 133 |
| names | value where none is taken | reverts | 133 | 133 |
| arms | payBoth, first | ok | 12591 | 20191 |
| arms | payBoth, later | ok | 9791 | 10191 |
| arms | payBoth, the first alone | ok | 9422 | 9822 |
| arms | payBoth, the second alone | ok | 7419 | 7819 |
| arms | payBoth, neither | ok | 4535 | 4535 |
| arms | payHigh, first | ok | 29244 | 117564 |
| arms | payHigh, later | ok | 9344 | 9644 |
| arms | payHigh, no payment | ok | 4455 | 4355 |
| arms | sum, 3 | ok | 649 | 649 |
| arms | payHigh, the token says nothing | ok | 9255 | 9555 |
| arms | payBoth, the token fails | reverts | 7072 | 7472 |
| arms | unknown selector | reverts | 97 | 97 |
| arms | a byte short | reverts | 104 | 104 |
| arms | value where none is taken | reverts | 104 | 104 |
| region | sync, later | ok | 53223 | 236363 |
| region | sync, same block | ok | 2324 | 2324 |
| region | save, later | ok | 38820 | 141140 |
| region | save, same block | ok | 12621 | 27021 |
| region | take, later | ok | 38858 | 141178 |
| region | take, same block | ok | 12659 | 27059 |
| region | setCap, later | ok | 38477 | 140797 |
| region | setCap, same block | ok | 4678 | 4678 |
| region | save, past 2^256 | reverts | 4655 | 4655 |
| region | take, too much | reverts | 2409 | 2409 |
| region | unknown selector | reverts | 101 | 101 |
| region | a byte short | reverts | 65 | 65 |
| region | value where none is taken | reverts | 65 | 65 |
| region, for gas | sync, later | ok | 53185 | 236325 |
| region, for gas | sync, same block | ok | 2284 | 2284 |
| region, for gas | save, later | ok | 38724 | 141044 |
| region, for gas | save, same block | ok | 12570 | 26970 |
| region, for gas | take, later | ok | 38754 | 141074 |
| region, for gas | take, same block | ok | 12607 | 27007 |
| region, for gas | setCap, later | ok | 38429 | 140749 |
| region, for gas | setCap, same block | ok | 4632 | 4632 |
| region, for gas | save, past 2^256 | reverts | 4602 | 4602 |
| region, for gas | take, too much | reverts | 2418 | 2418 |
| region, for gas | unknown selector | reverts | 119 | 119 |
| region, for gas | a byte short | reverts | 80 | 80 |
| region, for gas | value where none is taken | reverts | 80 | 80 |
| region/bytes | sync, later | ok | 45932 | 221872 |
| region/bytes | sync, same block | ok | 2345 | 2345 |
| region/bytes | save, later | ok | 31161 | 126281 |
| region/bytes | save, same block | ok | 7474 | 14674 |
| region/bytes | take, later | ok | 31196 | 126316 |
| region/bytes | take, same block | ok | 7509 | 14709 |
| region/bytes | save, past 2^256 | reverts | 4606 | 4606 |
| region/bytes | take, too much | reverts | 2368 | 2368 |
| region/bytes | digest, 32 bytes | ok | 417 | 417 |
| region/bytes | extSloads, 2 | ok | 4748 | 4748 |
| region/bytes | unknown selector | reverts | 126 | 126 |
| region/bytes | a byte short | reverts | 90 | 90 |
| region/bytes | value where none is taken | reverts | 90 | 90 |
| dynamic | extSloads, 0 | ok | 372 | 372 |
| dynamic | announce, 0 | ok | 1658 | 1658 |
| dynamic | balances, 0 | ok | 395 | 395 |
| dynamic | extSloads, 1 | ok | 2580 | 2580 |
| dynamic | announce, 1 | ok | 2050 | 2050 |
| dynamic | balances, 1 | ok | 631 | 631 |
| dynamic | extSloads, 10 | ok | 22452 | 22452 |
| dynamic | announce, 10 | ok | 5578 | 5578 |
| dynamic | balances, 10 | ok | 2755 | 2755 |
| dynamic | total, 10 | ok | 22265 | 22265 |
| dynamic | fill, 2 | ok | 44679 | 220519 |
| dynamic | getOwners, 3 of 3 | ok | 11358 | 11358 |
| dynamic | getOwners, 3 of 5 | ok | 11584 | 11584 |
| dynamic | getOwners, more than it says | reverts | 9100 | 9100 |
| dynamic | note, 32 bytes | ok | 1943 | 1943 |
| dynamic | digest, 32 bytes | ok | 388 | 388 |
| dynamic | twice, 32 bytes each | ok | 689 | 689 |
| dynamic | ask, 32 bytes each | ok | 3538 | 4038 |
| dynamic | note, 1024 bytes | ok | 10067 | 10067 |
| dynamic | digest, 1024 bytes | ok | 762 | 762 |
| dynamic | twice, 1024 bytes each | ok | 1070 | 1070 |
| dynamic | ask, 1024 bytes each | ok | 3919 | 4419 |
| dynamic | part, 50 of 100 bytes | ok | 522 | 522 |
| dynamic | digestPart, 50 of 100 bytes | ok | 495 | 495 |
| dynamic | wordOf, 100 bytes | ok | 411 | 411 |
| dynamic | wordOf, past the end | reverts | 394 | 394 |
| dynamic | announce, a word that is no address | reverts | 440 | 440 |
| dynamic | unknown selector | reverts | 137 | 137 |
| dynamic | a byte short | reverts | 275 | 275 |
| dynamic | value where none is taken | reverts | 275 | 275 |

| Project | Runtime bytes | Deposit, Osaka | Deposit, Glamsterdam |
| --- | --- | --- | --- |
| erc20 | 904 | 180800 | 1383120 |
| vault | 753 | 150600 | 1152090 |
| permit | 947 | 189400 | 1448910 |
| erc721 | 672 | 134400 | 1028160 |
| router/vault | 658 | 131600 | 1006740 |
| router/router | 593 | 118600 | 907290 |
| factory/factory | 711 | 142200 | 1087830 |
| factory/wallet | 171 | 34200 | 261630 |
| batch | 460 | 92000 | 703800 |
| payouts | 710 | 142000 | 1086300 |
| errors | 757 | 151400 | 1158210 |
| deployer | 367 | 73400 | 561510 |
| checked | 2063 | 412600 | 3156390 |
| pool | 3238 | 647600 | 4954140 |
| market | 1446 | 289200 | 2212380 |
| flash | 630 | 126000 | 963900 |
| signed | 2987 | 597400 | 4570110 |
| ticks | 1920 | 384000 | 2937600 |
| std | 927 | 185400 | 1418310 |
| names | 1946 | 389200 | 2977380 |
| arms | 919 | 183800 | 1406070 |
| region | 544 | 108800 | 832320 |
| region, for gas | 1034 | 206800 | 1582020 |
| region/bytes | 540 | 108000 | 826200 |
| dynamic | 2295 | 459000 | 3511350 |

## What the order of the table costs

Beside the same projects in the order of the source, 47 of the 387 rows above
that are not of `region/bytes`, `dynamic` or `names` cost more, 149 less and 191 the
same, under both forks:

| Rows | More | Less | Same | Most more | Most less |
| --- | ---: | ---: | ---: | ---: | ---: |
| calls that return | 24 | 76 | 110 | 68 | 419 |
| calls that revert | 19 | 72 | 78 | 68 | 437 |
| creations | 4 | 1 | 3 | below | below |

`signed`, with a table of 26 methods, has the largest of each. A method that the
source lists first waits for forks that it did not have, and one that it lists
last no longer waits for all the others.

Of the 30 rows of `dynamic` 10 cost more in the order that the build chose and 20
less. The most more are `total` with 46 gas and `fill` with 27, the other eight
pay 1, and the most less is `ask` with 175. Its runtime has 43 bytes more.

Of the 44 rows of `names`, a table of 24 methods, 6 cost more, 36 less and 2
the same. `chain`, a call that is a byte short and one that sends value pay 68
more, either side of `sides` 45 and `turns` 23. The most less is 393, for an
unknown selector, and 377 of the calls that return, for `named`. Its runtime has
7 bytes more.

A fork is 9.5 bytes, which a creation pays for once. These have
`optimizer_runs = 2000`:

| Creation of | Bytes | Osaka | Glamsterdam |
| --- | ---: | ---: | ---: |
| pool | +29 | +6,272 | +44,848 |
| erc20 | +26 | +5,624 | +40,210 |
| permit | +19 | +4,112 | +29,388 |
| erc721 | +8 | +1,716 | +12,356 |
| vault | -1 | -216 | -1,546 |

Over 2,000 calls the 44,848 gas of `pool` are 22 a call. Of the projects whose
creation has no row, `signed` has 85 bytes more, `checked` 27 and `errors` 10.

## What the bound of a length costs

An array or `bytes` of 2^64 elements or more reverts before the method runs, as in
solc's decoder. Beside the same projects without that test 57 of the 488 rows
cost more, 4 cost 1 less and the others the same, under either fork:

| Project | Rows that cost more | More | Of them reverts |
| --- | ---: | ---: | ---: |
| batch, the calls | 7 | 46 | 2 |
| payouts | 5 | 49 to 54 | 2 |
| errors | 3 | 23 | 1 |
| checked | 2 | 23 | 1 |
| market | 4 | 23 | 2 |
| flash | 2 | 23 | 2 |
| ticks | 18 | 1 to 26 | 7 |
| dynamic | 15 | 1 to 25 | 2 |

The other row is the creation of `batch`, 39 bytes longer: 8,242 gas more under
Osaka and 60,118 under Glamsterdam. An array costs 23 gas where nothing tested its
length before. `batch` and `payouts` take two.

## What the stack costs

`--stack` splits a call that succeeds in two. *Fixed* is storage, logs, calls,
creations and precompiles, which no arrangement of the stack changes. *The
rest* is what the code decides on, by kind of opcode. These are hot methods of
four projects and two views, under Osaka:

| Project | Path | Gas | Fixed | The rest | SWAP, POP | DUP | PUSH | Memory | Jumps | Computing | SWAP, POP of the rest |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| erc20 | transfer, old holder | 12159 | 11756 | 403 | 17 | 48 | 96 | 21 | 80 | 141 | 4.2% |
| erc20 | transferFrom, old holder | 17351 | 16756 | 595 | 28 | 75 | 124 | 33 | 92 | 243 | 4.7% |
| vault | deposit, later | 15426 | 15000 | 426 | 18 | 57 | 125 | 6 | 120 | 100 | 4.2% |
| vault | fields | 6562 | 6300 | 262 | 32 | 18 | 86 | 42 | 32 | 52 | 12.2% |
| payouts | payAll, 4 | 43935 | 42724 | 1211 | 88 | 246 | 287 | 18 | 278 | 294 | 7.3% |
| payouts | payOne, told | 14678 | 14400 | 278 | 11 | 33 | 98 | 15 | 74 | 47 | 4.0% |
| payouts | makeAll, 3 | 173123 | 172562 | 561 | 27 | 75 | 173 | 18 | 174 | 94 | 4.8% |
| pool | swap, in the same second | 23919 | 22300 | 1619 | 149 | 333 | 353 | 51 | 309 | 424 | 9.2% |
| pool | swap, later | 29519 | 27900 | 1619 | 149 | 333 | 353 | 51 | 309 | 424 | 9.2% |
| pool | swap, new price sums | 63719 | 62100 | 1619 | 149 | 333 | 353 | 51 | 309 | 424 | 9.2% |
| pool | mint, old holder | 28589 | 27300 | 1289 | 117 | 222 | 323 | 66 | 249 | 312 | 9.1% |
| pool | burn | 28594 | 27400 | 1194 | 96 | 207 | 311 | 57 | 227 | 296 | 8.0% |
| pool | seed | 75025 | 74100 | 925 | 59 | 120 | 275 | 63 | 209 | 199 | 6.4% |
| pool | collect | 11117 | 10532 | 585 | 19 | 57 | 215 | 42 | 137 | 115 | 3.2% |
| pool | reserves | 2308 | 2100 | 208 | 17 | 21 | 70 | 18 | 42 | 40 | 8.2% |

The figures decide whether the layout needs a second layer that plans the
stack across a whole method. It is worth its cost if SWAP and POP take more
than 15% of the rest, or if no layout reaches a word. Neither holds. The
largest share of all 271 paths that `--stack` prints is 12.2%, in `fields` of
tests/vault. The code of tests/pool has up to 22 words on the stack. The kept
layouts reach each word they use and spill none to memory. One kind of
candidate, which keeps local words in memory, does fail there for want of
reach, and another is taken.

`--against` does not read this table. Print it again after a change to the
layout.
