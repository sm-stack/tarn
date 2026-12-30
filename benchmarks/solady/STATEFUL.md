# Six contracts of Solady beside the original

`Ownable`, `OwnableRoles`, `ERC20`, `WETH`, `ERC721` and `ERC4626` of
[Solady](https://github.com/Vectorized/solady) in Lean, each as a contract with
storage. [README.md](README.md) has the libraries, the pin of the original, its
builds and the licence, which are the same here.
[What a proof rests on](../../docs/tcb-guide.md) says how to read their theorems.

The original of all but `WETH` is abstract: a contract inherits it. So each
stands here as the smallest contract that has all of it, and
[reference/src](reference/src) has the same one in Solidity over the original.

| Contract | Methods | What it adds to the original |
| --- | --- | --- |
| [ownable](ownable/formal/Main.lean) | All 7 | A constructor that names the first owner |
| [ownable-roles](ownable-roles/formal/Main.lean) | The 7 of Ownable and all 6 of its own | The constructor, and `checkRoles`, `checkOwnerOrRoles` and `checkRolesOrOwner`: empty methods behind the modifiers `onlyRoles`, `onlyOwnerOrRoles` and `onlyRolesOrOwner` |
| [erc20](erc20/formal/Main.lean) | All 12, EIP-2612 included | The name "Token", the symbol "TKN", and `mint` and `burn`, which anyone may call: a token to test with and none to deploy |
| [weth](weth/formal/Main.lean) | All 14 and `receive` | Nothing |
| [erc721](erc721/formal/Main.lean) | All 13 | The name "Token", the symbol "TKN", one URI for every token, `mint` and `safeMint`, which anyone may call, and `burn` for whoever may move the token: to test with and not to deploy |
| [erc4626](erc4626/formal/Main.lean) | All 28, those of its shares included | A constructor that names the asset, which is an immutable, the name "Vault Token" and the symbol "vTKN" |

The slots are the original's, computed the same way, so either code can read what
the other one wrote. The tests rely on that.

## Results

Gas of one call from another contract with the account warm and its slots cold,
less that of the same call to a code that is only STOP. **Bold** is the lower of
Tarn and the lowest of the original's builds. The build ir-clz is the same as ir
to the byte, since nothing here uses CLZ. The columns of the method alone are
without what each entry spends to find it, as in [README.md](README.md#results).

| | Rows | Lower as called | Lower with the method alone |
| --- | ---: | ---: | ---: |
| ownable | 10 | 7 | 8 |
| ownable-roles | 18 | 17 | 17 |
| erc20 | 25 | 25 | 25 |
| weth | 25 | 20 | 24 of 24 |
| erc721 | 24 | 23 | 24 |
| erc4626 | 42 | 39 | 41 |
| Together | 144 | 131 | 139 of 143 |

Most of each call is what the storage costs, which no compiler changes. That is
why the differences are small where a slot is written.

### Ownable

| Osaka | Tarn | upstream | osaka | ir | Against the lowest | Tarn, method alone | Lowest, method alone | Method alone |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| owner | 2303 | 2281 | 2280 | 2335 | +1.0% | **2148** | 2193 | -2.1% |
| ownershipHandoverExpiresAt | **2392** | 2541 | 2538 | 2477 | -3.4% | **2218** | 2272 | -2.4% |
| transferOwnership | **6644** | 7015 | 7012 | 7004 | -5.1% | **6599** | 6818 | -3.2% |
| transferOwnership, by another, reverts | **2229** | 2420 | 2417 | 2417 | -7.8% | **2184** | 2231 | -2.1% |
| transferOwnership to zero, reverts | **2246** | 2452 | 2449 | 2451 | -8.3% | **2201** | 2265 | -2.8% |
| renounceOwnership | **6635** | 6880 | 6877 | 6823 | -2.8% | **6568** | 6703 | -2.0% |
| requestOwnershipHandover | 23425 | 23443 | 23438 | 23407 | +0.1% | 23336 | **23331** | 0.0% |
| completeOwnershipHandover, no request, reverts | **4496** | 4592 | 4588 | 4587 | -2.0% | **4363** | 4423 | -1.4% |
| cancelOwnershipHandover | 6338 | 6341 | 6336 | 6323 | +0.2% | 6227 | **6219** | +0.1% |
| completeOwnershipHandover | **11909** | 12061 | 12056 | 12042 | -1.1% | **11776** | 11878 | -0.9% |

### OwnableRoles

| Osaka | Tarn | upstream | osaka | ir | Against the lowest | Tarn, method alone | Lowest, method alone | Method alone |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| grantRoles, the first | **25973** | 26284 | 26278 | 26032 | -0.2% | **25856** | 25934 | -0.3% |
| grantRoles, by another, reverts | **2295** | 2478 | 2474 | 2344 | -2.1% | **2178** | 2246 | -3.0% |
| grantRoles, more | **8873** | 9184 | 9178 | 8932 | -0.7% | **8756** | 8834 | -0.9% |
| revokeRoles | **8877** | 9222 | 9215 | 9081 | -2.2% | **8762** | 8873 | -1.3% |
| renounceRoles | 6759 | 6937 | 6931 | 6739 | +0.3% | **6623** | 6663 | -0.6% |
| rolesOf | **2336** | 2533 | 2530 | 2451 | -4.7% | **2220** | 2287 | -2.9% |
| hasAnyRole | **2379** | 2627 | 2623 | 2532 | -6.0% | **2245** | 2302 | -2.5% |
| hasAllRoles, no | **2388** | 2606 | 2602 | 2425 | -1.5% | **2253** | 2305 | -2.3% |
| onlyRoles | **2347** | 2458 | 2455 | 2569 | -4.4% | **2213** | 2229 | -0.7% |
| onlyRoles, reverts | **2360** | 2448 | 2444 | 2584 | -3.4% | **2226** | 2244 | -0.8% |
| onlyOwnerOrRoles, the owner | **2285** | 2471 | 2469 | 2488 | -7.5% | **2151** | 2170 | -0.9% |
| onlyOwnerOrRoles, a role | **4472** | 4649 | 4646 | 4672 | -3.7% | **4338** | 4354 | -0.4% |
| onlyRolesOrOwner, a role | **2351** | 2481 | 2478 | 2415 | -2.7% | **2216** | 2229 | -0.6% |
| onlyRolesOrOwner, the owner | **4470** | 4605 | 4602 | 4540 | -1.5% | **4335** | 4354 | -0.4% |
| owner | **2264** | 2359 | 2358 | 2477 | -4.0% | **2149** | 2181 | -1.5% |
| transferOwnership | **6713** | 7072 | 7069 | 7205 | -5.0% | **6599** | 6821 | -3.3% |
| requestOwnershipHandover | **23452** | 23532 | 23527 | 23473 | -0.1% | 23336 | **23331** | 0.0% |
| completeOwnershipHandover | **11891** | 12118 | 12113 | 12243 | -1.8% | **11776** | 11881 | -0.9% |

### ERC20

| Osaka | Tarn | upstream | osaka | ir | Against the lowest | Tarn, method alone | Lowest, method alone | Method alone |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| transfer, to a new holder | **29258** | 29505 | 29499 | 29509 | -0.8% | **29095** | 29191 | -0.3% |
| transfer | **12158** | 12405 | 12399 | 12409 | -1.9% | **11995** | 12091 | -0.8% |
| transfer, too much, reverts | **2411** | 2563 | 2557 | 2644 | -5.7% | **2248** | 2326 | -3.4% |
| approve | **24219** | 24469 | 24462 | 24261 | -0.2% | **24055** | 24163 | -0.4% |
| approve of Permit2, reverts | **258** | 430 | 425 | 296 | -12.8% | **94** | 198 | -52.5% |
| transferFrom, no allowance, reverts | **2483** | 2711 | 2705 | 2611 | -4.9% | **2313** | 2469 | -6.3% |
| transferFrom by Permit2 | **12205** | 12529 | 12523 | 12352 | -1.2% | **12035** | 12210 | -1.4% |
| transferFrom | **17332** | 17668 | 17662 | 17523 | -1.1% | **17162** | 17381 | -1.3% |
| transferFrom, infinite allowance | **14394** | 14730 | 14724 | 14571 | -1.2% | **14224** | 14429 | -1.4% |
| permit | **49989** | 50453 | 50441 | 50346 | -0.7% | **49815** | 50006 | -0.4% |
| permit, expired, reverts | **319** | 707 | 698 | 681 | -53.2% | **145** | 341 | -57.5% |
| permit, not signed, reverts | **6044** | 6473 | 6461 | 6424 | -5.9% | **5870** | 6084 | -3.5% |
| balanceOf | **2327** | 2567 | 2564 | 2551 | -8.8% | **2220** | 2299 | -3.4% |
| allowance | **2404** | 2785 | 2780 | 2816 | -13.5% | **2276** | 2457 | -7.4% |
| allowance of Permit2 | **235** | 625 | 620 | 658 | -62.1% | **107** | 299 | -64.2% |
| totalSupply | **2273** | 2349 | 2348 | 2292 | -0.8% | **2143** | 2162 | -0.9% |
| nonces | **2349** | 2589 | 2586 | 2573 | -8.7% | **2220** | 2299 | -3.4% |
| DOMAIN_SEPARATOR | **290** | 419 | 418 | 403 | -28.0% | **161** | 217 | -25.8% |
| name | **175** | 483 | 396 | 374 | -53.2% | **67** | 254 | -73.6% |
| symbol | **196** | 492 | 405 | 605 | -51.6% | **67** | 287 | -76.7% |
| decimals | **173** | 222 | 221 | 233 | -21.7% | **43** | 58 | -25.9% |
| mint | **12091** | 12361 | 12356 | 12226 | -1.1% | **11928** | 12018 | -0.7% |
| mint, too much, reverts | **2353** | 2576 | 2572 | 2485 | -5.3% | **2190** | 2277 | -3.8% |
| burn | **12081** | 12196 | 12192 | 12163 | -0.7% | **11924** | 11933 | -0.1% |
| burn, too much, reverts | **2390** | 2458 | 2454 | 2480 | -2.6% | **2233** | 2250 | -0.8% |

### WETH

| Osaka | Tarn | upstream | osaka | ir | Against the lowest | Tarn, method alone | Lowest, method alone | Method alone |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| transfer, to a new holder | **29275** | 29483 | 29477 | 29487 | -0.7% | **29103** | 29191 | -0.3% |
| transfer | **12175** | 12383 | 12377 | 12387 | -1.6% | **12003** | 12091 | -0.7% |
| transfer, too much, reverts | **2431** | 2541 | 2535 | 2622 | -4.1% | **2259** | 2326 | -2.9% |
| approve | 24266 | 24469 | 24462 | 24261 | 0.0% | **24059** | 24163 | -0.4% |
| approve of Permit2, reverts | 302 | 430 | 425 | 296 | +2.0% | **95** | 198 | -52.0% |
| transferFrom, no allowance, reverts | **2508** | 2711 | 2705 | 2611 | -3.9% | **2335** | 2469 | -5.4% |
| transferFrom by Permit2 | **12221** | 12529 | 12523 | 12352 | -1.1% | **12048** | 12210 | -1.3% |
| transferFrom | **17348** | 17668 | 17662 | 17523 | -1.0% | **17175** | 17381 | -1.2% |
| transferFrom, infinite allowance | **14419** | 14730 | 14724 | 14571 | -1.0% | **14246** | 14429 | -1.3% |
| permit | **50034** | 50453 | 50441 | 50346 | -0.6% | **49817** | 50006 | -0.4% |
| permit, expired, reverts | **363** | 707 | 698 | 681 | -46.7% | **146** | 341 | -57.2% |
| permit, not signed, reverts | **6082** | 6473 | 6461 | 6424 | -5.3% | **5865** | 6084 | -3.6% |
| balanceOf | **2393** | 2545 | 2542 | 2529 | -5.4% | **2221** | 2299 | -3.4% |
| allowance | **2441** | 2785 | 2780 | 2815 | -12.2% | **2270** | 2456 | -7.6% |
| allowance of Permit2 | **274** | 625 | 620 | 657 | -55.8% | **103** | 298 | -65.4% |
| totalSupply | 2311 | 2349 | 2348 | 2292 | +0.8% | **2138** | 2172 | -1.6% |
| nonces | **2410** | 2567 | 2564 | 2551 | -5.5% | **2219** | 2299 | -3.5% |
| DOMAIN_SEPARATOR | **343** | 441 | 440 | 425 | -19.3% | **152** | 217 | -30.0% |
| name | **213** | 483 | 396 | 374 | -43.0% | **62** | 278 | -77.7% |
| symbol | **212** | 537 | 450 | 583 | -52.9% | **62** | 289 | -78.5% |
| decimals | **210** | 244 | 243 | 255 | -13.6% | **38** | 69 | -44.9% |
| deposit | **12093** | 12107 | 12104 | 12264 | -0.1% | **11902** | 11946 | -0.4% |
| receive | **11936** | 12022 | 12020 | 11978 | -0.4% | | | |
| withdraw | 18954 | 19049 | 19043 | 18941 | +0.1% | **18753** | 18777 | -0.1% |
| withdraw, too much, reverts | 2435 | 2480 | 2476 | 2420 | +0.6% | **2234** | 2256 | -1.0% |

`receive` has no selector, so there is no entry to take off.

### ERC721

| Osaka | Tarn | upstream | osaka | ir | Against the lowest | Tarn, method alone | Lowest, method alone | Method alone |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| transferFrom | **36662** | 36944 | 36935 | 36867 | -0.6% | **36540** | 36695 | -0.4% |
| transferFrom of another, reverts | **6760** | 7020 | 7013 | 6968 | -3.0% | **6638** | 6796 | -2.3% |
| safeTransferFrom, no code | **39275** | 39647 | 39638 | 39539 | -0.7% | **39154** | 39323 | -0.4% |
| safeTransferFrom, a contract | **66587** | 67083 | 67072 | 67050 | -0.7% | **66466** | 66834 | -0.6% |
| safeTransferFrom with 100 bytes, a contract | **66874** | 67640 | 67625 | 67794 | -1.1% | **66713** | 67424 | -1.1% |
| approve | **26414** | 26724 | 26717 | 26533 | -0.4% | **26258** | 26383 | -0.5% |
| setApprovalForAll | **24162** | 24370 | 24364 | 24475 | -0.8% | **24041** | 24127 | -0.4% |
| mint | **46503** | 46731 | 46724 | 46655 | -0.3% | **46347** | 46461 | -0.2% |
| mint of one that is there, reverts | **2410** | 2621 | 2615 | 2571 | -6.3% | **2254** | 2377 | -5.2% |
| safeMint, no code | **49302** | 49797 | 49785 | 49826 | -1.0% | **49147** | 49522 | -0.8% |
| safeMint, a contract | **76637** | 77192 | 77178 | 77168 | -0.7% | **76482** | 76864 | -0.5% |
| burn | **14420** | 14899 | 14891 | 14809 | -2.6% | **14271** | 14571 | -2.1% |
| transferFrom, by the one approved | **39566** | 39856 | 39846 | 39786 | -0.6% | **39444** | 39614 | -0.4% |
| transferFrom, by an operator | **38825** | 39105 | 39096 | 39029 | -0.5% | **38703** | 38857 | -0.4% |
| approve, by an operator | **28601** | 28894 | 28886 | 28728 | -0.4% | **28445** | 28578 | -0.5% |
| ownerOf | **2368** | 2546 | 2543 | 2594 | -6.9% | **2246** | 2334 | -3.8% |
| ownerOf nobody's, reverts | **2371** | 2465 | 2461 | 2561 | -3.7% | **2249** | 2301 | -2.3% |
| balanceOf | **2383** | 2609 | 2605 | 2612 | -8.5% | **2233** | 2330 | -4.2% |
| getApproved | **4478** | 4687 | 4682 | 4529 | -1.1% | **4356** | 4401 | -1.0% |
| isApprovedForAll | **2411** | 2704 | 2700 | 2801 | -10.7% | **2272** | 2390 | -4.9% |
| tokenURI | **2387** | 2857 | 2768 | 2942 | -13.8% | **2267** | 2550 | -11.1% |
| supportsInterface | 269 | 376 | 374 | 231 | +16.5% | **127** | 149 | -14.8% |
| name | **190** | 505 | 418 | 454 | -54.5% | **67** | 278 | -75.9% |
| symbol | **188** | 559 | 472 | 674 | -60.2% | **67** | 289 | -76.8% |

The rows with "a contract" pay for the receiver of the tests, which writes what it
was told into its storage.

### ERC4626

The asset is an ERC-20 token of the tests, and what it takes is in each row that
calls it, the same for all codes.

| Osaka | Tarn | upstream | osaka | ir | Against the lowest | Tarn, method alone | Lowest, method alone | Method alone |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| transfer, to a new holder | **29273** | 29506 | 29500 | 29641 | -0.8% | **29109** | 29191 | -0.3% |
| transfer | **12173** | 12406 | 12400 | 12541 | -1.8% | **12009** | 12091 | -0.7% |
| transfer, too much, reverts | **2427** | 2564 | 2558 | 2776 | -5.1% | **2263** | 2326 | -2.7% |
| approve | **24239** | 24469 | 24462 | 24305 | -0.3% | **24074** | 24163 | -0.4% |
| approve of Permit2, reverts | **275** | 430 | 425 | 340 | -19.1% | **110** | 198 | -44.4% |
| transferFrom, no allowance, reverts | **2517** | 2800 | 2794 | 2677 | -6.0% | **2319** | 2469 | -6.1% |
| transferFrom by Permit2 | **12227** | 12618 | 12612 | 12418 | -1.5% | **12029** | 12210 | -1.5% |
| transferFrom | **17354** | 17757 | 17751 | 17589 | -1.3% | **17156** | 17381 | -1.3% |
| transferFrom, infinite allowance | **14425** | 14819 | 14813 | 14637 | -1.4% | **14227** | 14429 | -1.4% |
| permit | **50023** | 50431 | 50419 | 50610 | -0.8% | **49860** | 50006 | -0.3% |
| permit, expired, reverts | **346** | 685 | 676 | 945 | -48.8% | **183** | 341 | -46.3% |
| permit, not signed, reverts | **6068** | 6451 | 6439 | 6688 | -5.8% | **5905** | 6084 | -2.9% |
| balanceOf | **2383** | 2622 | 2619 | 2661 | -9.0% | **2220** | 2299 | -3.4% |
| allowance | **2438** | 2774 | 2769 | 3105 | -12.0% | **2276** | 2457 | -7.4% |
| allowance of Permit2 | **269** | 614 | 609 | 947 | -55.8% | **107** | 299 | -64.2% |
| totalSupply | **2307** | 2371 | 2370 | 2358 | -2.2% | **2143** | 2162 | -0.9% |
| nonces | **2384** | 2557 | 2554 | 2683 | -6.7% | **2220** | 2299 | -3.4% |
| DOMAIN_SEPARATOR | **327** | 409 | 408 | 469 | -19.9% | **163** | 217 | -24.9% |
| name | **210** | 528 | 441 | 407 | -48.4% | **67** | 254 | -73.6% |
| symbol | **209** | 560 | 473 | 737 | -55.8% | **67** | 265 | -74.7% |
| decimals | **185** | 357 | 354 | 299 | -38.1% | **43** | 69 | -37.7% |
| deposit | **47208** | 47705 | 47686 | 47459 | -0.5% | **47017** | 47119 | -0.2% |
| mint | **47294** | 47753 | 47734 | 47623 | -0.7% | **47096** | 47217 | -0.3% |
| withdraw | **32252** | 33209 | 33182 | 32904 | -2.0% | **32089** | 32410 | -1.0% |
| redeem | **30484** | 31211 | 31189 | 31009 | -1.7% | **30281** | 30493 | -0.7% |
| redeem, too much, reverts | **2461** | 2805 | 2798 | 2892 | -12.0% | **2258** | 2376 | -5.0% |
| withdraw for another | **37412** | 38434 | 38406 | 38114 | -1.8% | **37249** | 37620 | -1.0% |
| redeem for another | **35644** | 36436 | 36413 | 36219 | -1.6% | **35441** | 35703 | -0.7% |
| redeem for another, no allowance, reverts | **12562** | 13176 | 13162 | 13103 | -4.1% | **12359** | 12587 | -1.8% |
| asset | **247** | 285 | 284 | 361 | -13.0% | **64** | 76 | -15.8% |
| totalAssets | 5777 | 5804 | 5800 | 5679 | +1.7% | 5612 | **5603** | +0.2% |
| convertToShares | **7970** | 8258 | 8251 | 8452 | -3.4% | **7829** | 7892 | -0.8% |
| convertToAssets | 8017 | 8294 | 8287 | 8012 | +0.1% | **7833** | 7892 | -0.7% |
| previewDeposit | **8009** | 8341 | 8333 | 8559 | -3.9% | **7828** | 7892 | -0.8% |
| previewMint | **8073** | 8367 | 8359 | 8462 | -3.4% | **7890** | 7990 | -1.3% |
| previewWithdraw | **8063** | 8380 | 8372 | 8154 | -1.1% | **7879** | 7990 | -1.4% |
| previewRedeem | **7998** | 8310 | 8302 | 8210 | -2.6% | **7834** | 7892 | -0.7% |
| maxDeposit | **240** | 392 | 389 | 455 | -38.3% | **57** | 159 | -64.2% |
| maxMint | **221** | 392 | 389 | 697 | -43.2% | **58** | 159 | -63.5% |
| maxWithdraw | **10188** | 10582 | 10574 | 10697 | -3.7% | **10006** | 10115 | -1.1% |
| maxRedeem | **2401** | 2608 | 2605 | 2925 | -7.8% | **2219** | 2299 | -3.5% |
| convertToAssets, 512 bits | 4238 | 4544 | 4534 | 4233 | +0.1% | **4054** | 4113 | -1.4% |

### Where Tarn loses

- **OwnableRoles**: `renounceRoles` as called, by 20 gas, and
  `requestOwnershipHandover` with the method alone, by 5. The build finds its 16
  methods by halves of the selectors, with 7 forks, and so does solc. Beside a build
  that asks for them in the order of the source, of 1,196 bytes, 16 rows cost 21 to
  240 gas less and two more: `transferOwnership` 66 and `requestOwnershipHandover`
  24, which that order asks for early.
- **Ownable** has seven methods, asked for in the order of the source:
  `owner`, the sixth, loses 23 gas.
- **`requestOwnershipHandover` and `cancelOwnershipHandover`** lose 5 to 8 gas
  with the method alone too. These hash one slot, write it and log.
- **WETH**: `approve`, `approve` of Permit2, `totalSupply` and both rows of
  `withdraw` lose 5 to 19 gas as called. All are lower with the method alone.
- **ERC721**: `supportsInterface` as called, by 38 gas. It is found by 142 gas and
  in the build ir by 82. By itself it takes 22 gas less.
- **ERC4626**: `totalAssets` by 98 gas as called and by 9 by itself, the one method
  that does nothing but ask the asset. `convertToAssets` loses 5 gas as called in
  both of its rows and takes 59 less by itself.

### Size and deployment

| Runtime bytes | Tarn | upstream | osaka | ir | Against the smallest |
| --- | ---: | ---: | ---: | ---: | ---: |
| ownable | **533** | 734 | 712 | 673 | -20.8% |
| ownable-roles | **1,237** | 1,609 | 1,563 | 1,357 | -8.8% |
| erc20 | **1,720** | 2,497 | 2,417 | 2,236 | -23.1% |
| weth | **1,762** | 2,683 | 2,587 | 2,268 | -22.3% |
| erc721 | 4,545 | 3,242 | 3,121 | **2,780** | +63.5% |
| erc4626 | 9,067 | 4,561 | 4,424 | **3,928** | +130.8% |

At the 1,530 gas that a byte of code costs under Glamsterdam the first four are
214,200, 183,600, 789,480 and 774,180 gas less than the smallest build, and
`erc721` is 2,700,450 and `erc4626` 7,862,670 gas more. This is computed
from the sizes and not measured, and is without the rest of a creation.

**The last two are more than half as large again and more than twice as large.** They
are built for gas, and there the compiler writes shared steps again for each method and
for each way through its branches. The seven places of `erc721` that log a `Transfer` or
an `Approval` have 20 LOG4 in the code, and in `erc4626` the quotient of 512 bits is
there once for each use, with 45 MULMOD in all. Of the calls in the
table the largest gain in a successful one that writes is 702 gas, of `withdraw` for
another. So at that price the vault needs some 11,000 such calls to earn its bytes back.

With `opt = "size"` in Tarn.toml they have 3,295 and 6,799 bytes, which is still 18.5% and
73.1% more than the smallest build of the original. These two were built once to see
their size, without a proof, and no gas here is of them.

`make check` compares what it built with these codes. They are newer than the figures
above, which are of the codes before the
[schedules of an ordered frame](../../docs/design/layout.md#schedules-of-an-ordered-frame).
The page is to be measured again. No row of the tables above got dearer as called:

| Code | Bytes now | SHA-256 of `out/Witness.hex` |
| --- | ---: | --- |
| ownable | 525 | `83668663e676983c63202d43d4b7ddb22ae23cc856cbe5e81f74ebd3c3758e4d` |
| ownable-roles | 1,218 | `0f99c31a7d57ac57eb93458ac55aa474c8dc0a2aba7dd7b70cffe8a58047bc37` |
| erc20 | 1,703 | `1ce16f3214dc3ef4bcd023941a727b7db62b49b0fdd61da552b969b66fea90d9` |
| weth | 1,722 | `16b723a2719bdbed913b8a832fb33d751eb2a18965f2a1a7f3c6ea57bdbe7600` |
| erc721 | 4,443 | `92c8f89c837b26bb6d70acf70e80bf36d25b1803547eba17048665fba7e8f588` |
| erc4626 | 9,053 | `395aff585109de7ce8dc9e1e4695032642e31add800fbc70a27050736a8f738a` |

## What is checked by running

`make compare` puts Tarn's proved bytes and three builds of the original at one
address in turn. Each call starts from the same state for each of them and has to
end the same way: the same returned bytes or revert data, the same logs, the same
words in every slot that either wrote, and the same balances. The state then goes
on with what one of the four did, each in its turn.

- 12 fuzz tests of 5,000 runs with a fixed seed. In six a run is a series of calls
  by a few accounts, of a token with Permit2 among them, of Ownable with time
  between the calls and of ERC721 with a receiver among them that has code. In three
  it is a `permit` with a real signature, or with one part of it wrong. The last
  three are bytes of any length for a receiver, every price of the vault for any
  supply and any assets, products of more than 256 bits among them, and a way into
  the vault and out again. After each call of WETH the supply is compared with its
  ether.
- Chosen edges: a handover in its last second and one second later, roles of all
  bits, transfers to oneself, to zero and of more than there is, the infinite
  allowance, Permit2 in each of its cases, a permit used twice, sent late, by
  another key or with the other `s`, the domain on two chains, a mint that
  overflows, a receiver that takes no ether, and one that withdraws again while it
  is paid.
- For ERC721 receivers that answer with the selector, with another word, with too few
  bytes or with a revert, with data and without, and one that moves the token on
  before it answers. Words with something in the bits that the original leaves to a
  contract, and a balance at its limit of 2^32 - 1.
- For ERC4626 assets that answer with 1, with another word, with nothing, with too
  little or with a revert, have no code or no `balanceOf`, or call the vault back in
  the middle of a payment. And the first depositor who makes a gift to the vault
  before the next one comes, and ends with a loss.
- For each method calldata of every length from none to all of it, with bytes
  after it, with value, and in a static frame.
- The constructors: the same runtime, storage and log for each build.

59 tests, 41 of them with chosen inputs besides the 12 that are fuzzed and the 6
that measure. That they catch a wrong code was tried by hand: one byte changed in a
topic, a seed of a slot, the 48 hours or an error makes each suite fail.

## What is proved

`tarn build` proves `Verified.bytecode`, that the runtime does what `dispatch` of
Main.lean does for every call and every state, `Verified.encodedCall`, that
calldata as Solidity encodes it reaches its method, and for a constructor
`Created.bytecode`. What that is good for is in the Spec of each. All of it has
the axioms `[propext, Quot.sound]` alone.

**The theorems marked with a star are about the deployed bytes**: they end in
`Tarn.EVM.Runs` of the runtime. The others are about the source, Main.lean. By
`Verified.bytecode` the bytes do what the source does, but no theorem of the Spec
says it of these again.

| Contract | Theorem | Says |
| --- | --- | --- |
| both with an owner | `owner_only`, `transfer_result`, `transfer_zero`, `renounce_result` | The three methods of the owner revert with `Unauthorized` for anyone else. For the owner they set the next one, log it and write no other slot. Zero is refused |
| | `request_result`, `cancel_result`, `complete_result`, `complete_late` | A request lasts 48 hours and is of its sender alone. The owner completes it once, and not when it is over |
| | `runtime_create` * | The constructor returns exactly the runtime and sets the owner that its argument names |
| ownable | `runtime_stranger` * | Whatever anyone but the owner sends, no slot changes but the one of its own request. With `owner_stays` the owner stays |
| | `runtime_transfer` * | `transferOwnership` by the owner in the bytes |
| ownable-roles | `admin_only`, `grant_result`, `revoke_result`, `renounce_result` | Only the owner gives roles or takes them from others. Each bit is afterwards what it should be, for one account |
| | `roles_check`, `owner_check`, `roles_answers` | Whom each modifier lets through, and what `hasAnyRole` and `hasAllRoles` answer |
| | `runtime_stranger` * | Whatever anyone but the owner sends, it has no role that it had not, and the owner, the roles of others and their requests are as they were |
| | `runtime_grant` * | `grantRoles` by the owner in the bytes |
| erc20 and weth | `transfer_result`, `transferFrom_result`, `approve_result` | Each way in which the method can end: what moved, which allowance was used, which error with which cause. No other slot changed |
| | `permit_result` | A permit that returns had the owner's signature over these values, this chain, this contract and the nonce at hand, and used the nonce up. Else it ends with the error for its cause |
| | `no_overflow` | The unchecked sum of a receiver's balance never wraps where the supply is the sum of the balances |
| erc20 | `runtime_every_call` * | After any call the supply is still the sum of the balances, only `mint` and `burn` changed it, and nobody but the sender lost more than they allowed the sender. Permit2 is allowed everything |
| | `runtime_transfer` *, `runtime_transferFrom` *, `runtime_permit` * | These three in the bytes |
| weth | `runtime_receive` *, `deposit_result` | As many new tokens as wei sent |
| | `runtime_withdraw` * | The tokens are gone first. Then exactly as many wei go to the caller, and where that fails all is undone |
| | `runtime_solvent` * | After any call the contract has at least as much ether as there are tokens, whoever a withdrawal pays and however deep that one calls WETH again. `redeemable`: so there is ether for all that anyone holds |
| erc721 | `runtime_every_call` * | After any call each balance is still the number of the tokens that the account has, and every token with an owner is with one of the accounts, whatever a receiver does in between, calls of this contract included |
| | `runtime_stranger` * | Whoever is neither the owner of a token nor approved for it nor an operator cannot take it or give anyone leave to, not in one call and not in all that a receiver nests in it |
| | `runtime_transferFrom` * | It returns only if `src` had the token and the sender may move it. Then `dst` has it, which is not zero, nobody is approved for it any more, one balance is less by one and one more, and no other slot changed. Else it ends with the error for its cause |
| | `runtime_unwilling` * | A safe transfer or safe mint to an account with code that does not answer with the selector never returns |
| | `Books.no_more`, `fresh_books` | All balances together are no more than there are tokens. A new contract has its books in order |
| erc4626 | `runtime_deposit` *, `runtime_mint` *, `runtime_withdraw` *, `runtime_redeem` * | The amount that each returns: shares made and assets paid are rounded down, assets asked for and shares burned are rounded up. What was asked of the asset, which slots changed, that the sender of the last two owns the shares or had an allowance for them, and that a share is worth no less afterwards |
| | `runtime_worth` * | The six methods `convertTo` and `preview` return that amount and change nothing |
| | `runtime_round_trip` * | Shares from a `deposit` that are redeemed next bring back no more than was paid |
| | `runtime_every_call` * | After any call the supply is still the sum of the shares, whatever the asset does in between, calls of the vault included |
| | `runtime_stranger` * | Nobody takes shares from an owner who gave them no allowance or gets one, not in one call and not in all that the asset nests in it. A `permit` for that owner is a call of its own, and Permit2 is allowed everything |
| | `runtime_create` * | The constructor returns the runtime with the asset that its argument names after it, and writes nothing |
| | `toShares_mono`, `toAssets_mono`, `price_in`, `price_out`, `no_gain` | More for more, and of the two formulas alone what the theorems above use |

What this does not cover:

- The sum of the balances is over a finite set of accounts that has everyone whom
  the calls name, for ERC721 also over a finite set of tokens, and it is assumed that
  their slots differ (`Apart`, and `Lone` for the allowances of the vault). That is
  what Solidity takes for granted of Keccak-256, whose hash is a parameter here. It
  cannot be said of all 2^160 accounts: of so many some two share a slot, if the
  hash behaves as a random one. Each Spec has a state in which all of its
  assumptions hold.
- That others change a contract only by calling it or by sending it ether is assumed
  where it asks somebody (`Touched`): in `runtime_solvent` of WETH, and in
  `runtime_every_call` and `runtime_stranger` of ERC721 and of the vault. The rules of
  the EVM say so for a contract without DELEGATECALL. Calls that name more accounts or
  tokens than the sets have are not in it.
- What the asset of a vault does. `h`, what it says that the vault has, is a parameter,
  and so is whether a payment that it took moved anything. That a share is worth no
  less holds if the asset then has exactly the assets more or less that were asked
  for, so not for one that takes a fee.
- The theorems of the four methods that move assets and of the six prices are of an
  asset that does not call the vault back and says the same balance as long as the
  call runs (`Quiet`). `runtime_every_call` and `runtime_stranger` take any asset.
- That a method of the vault returns. These theorems say what holds when it does, and
  else that all was undone.
- That a share is worth no less after `withdraw` and `redeem` is said where the owner has
  no more shares than there are, which `runtime_every_call` keeps.
- Whether an account signed a permit. The answer of ecrecover is a parameter.
- That these are Solady's contracts. No theorem mentions its Solidity: that is
  tested.
- Gas, and that a call with enough of it does not run out.

## Time and memory

One process at a time, with `LEAN_NUM_THREADS=1`, on an Apple Silicon Mac with
other work on it. The memory is the peak of the largest process and that of all
together. The build is `tarn build`, without the Spec, which takes 2 to 5 s more
at 1.7 GB. That of `erc4626` is with its Spec and with the modules of the library that it
uses. Its audit asks for five claims. The other four, asked for alone, took 317 to 346 s
each and 2,333 / 2,452 MB at most.

| Contract | Build and proof | Peak memory | `make audit` of it alone, with two fresh replays | Peak memory |
| --- | ---: | ---: | ---: | ---: |
| ownable | 8 s | 1,859 / 1,932 MB | 229 s | 2,219 / 2,283 MB |
| ownable-roles | 12 s | 1,917 / 1,973 MB | 353 s | 2,614 / 2,668 MB |
| erc20 | 9 s | 1,832 / 1,905 MB | 325 s | 2,813 / 2,865 MB |
| weth | 8 s | 1,835 / 1,908 MB | 312 s | 2,797 / 2,856 MB |
| erc721 | 97 s | 2,028 / 2,124 MB | 783 s | 2,228 / 2,293 MB |
| erc4626 | 473 s | 2,305 / 2,378 MB | 2,521 s | 2,427 / 2,486 MB |

## How the source differs from the Solidity

- **`WETH` has no `Deposit` and `Withdrawal`.** That is no difference: Solady's
  has none either. It logs the `Transfer` of a mint and of a burn, unlike WETH9.
- **What a contract overrides is fixed.** `_guardInitializeOwner` is off,
  `_ownershipHandoverValidFor` is 48 hours, `_givePermit2InfiniteAllowance` is on
  and `_versionHash` is that of "1", as in the original unless it is overridden.
  The hooks `_beforeTokenTransfer` and `_afterTokenTransfer` are empty there and
  absent here.
- **The hash of the name is a constant**, in Main.lean and through
  `_constantNameHash` in the Solidity beside it. Without that the original hashes
  its name in each `permit` and would cost more.
- **`OwnableRoles` is without its internal functions**: `_setRoles`,
  `_rolesFromOrdinals` and `_ordinalsFromRoles`, which no method reaches.
  `_spendAllowance`, `_transfer` and `_approve` of `ERC20` neither.
- **A call of ecrecover that fails**, which on a real chain is only for want of
  gas, reverts here with no data and in the original with `InvalidPermit`. The
  model asks for that. No test reaches it.
- **A signature of nobody**, for which ecrecover answers with no bytes, is refused
  here because the signer is zero. The original then compares `owner` with the
  digest itself. The two differ only for an `owner` equal to the digest.
- **ERC721 is without its internal functions** that no method reaches: `_setAux`,
  `_setExtraData`, `_mintAndSetExtraDataUnchecked` and the like. Their bits are
  left as they are, which `testOtherBits` tries.
- **`bytes` whose padding is cut off**: `safeTransferFrom` and `safeMint` with them
  revert here with no data, and solc takes them. No encoder writes that.
- **The gas for `balanceOf` of the asset is `2^256 - 2`** and in the original what
  `gas()` gives. The EVM gives a call no more than it has either way.
- **`DepositMoreThanMax` and `MintMoreThanMax` are not here.** The limits are 2^256 - 1
  as in the original, so no amount is above them.
- `transferFrom` and `burn` are written with the parts that `transfer` and `mint`
  have too. The order of the checks and of the writes is the original's.

## What Tarn cannot do yet

Met on the way and left as it is, with no change of the compiler and no trick in
the source:

1. A `View` cannot hash packed bytes ("unsupported Tx primitive"), so what reads a
   slot of a mapping of this layout is a `Query`. The ABI says `view` either way.
2. A read-only method with an `if` or a test that reverts has to be a `Query` too, as
   the empty methods behind the modifiers are.
3. `tarn_do` refuses `boolWord` of a comparison of words, and `hasAnyRole` and
   `hasAllRoles` return from two branches.
4. `|||`, `&&&` and `^^^` on `U256` are refused with "cannot read the number
   2^256", which does not name the cause. The roles are computed with `wor`, `wand`
   and `wxor` on the words.
5. A helper of another file needs a line `tx_inline`, and a project reads only its
   own directory. So Owned.lean and Token.lean are copies in two and three projects,
   and Words.lean, WideProof.lean and Nested.lean are in the vault again.
   `make copies` compares them.
6. The rules of `tarn_spec` have none for a `Query` with a packed hash. Each Spec has
   its own (`slot_wp`), of a few lines.
7. A parameter cannot be a `bytes4`. `supportsInterface` is `raw` in the table: it reads
   its calldata itself and has the test of the size and of the bits below the four
   bytes in its source, where a parameter would have them from the table.
8. A STATICCALL of unknown code in a `Query` cannot pass on the gas that is left. It
   takes a constant, and `2^256 - 1` is the mark of a precompile. The error does not
   say that.
9. `Core.req` takes no answer of a call as its error, so the revert of a receiver is
   passed on in a branch of its own.
10. A build for gas has no limit on how often it writes a shared step again but the
   size of a contract. What that costs is [above](#size-and-deployment).
11. The rules of `tarn_spec` have none for `Tx.gas`, and one in each Spec is of three
   lines.
