# check   the build as one code, then under a limit made up here, which makes
#         it a router with facets and proves them. Negative, with a cut that is
#         wrong each time, both side by side in revm, and the exported library
#         under Foundry.
# audit   check, then `tarn audit` of all three codes.
RUNS ?= 5000
TARN := ../../target/release/tarn
# The code has 716 B and two immutable words. No chain has such a limit.
LIMIT := 520

.PHONY: check regen audit

check: regen
	cd formal && lake build +Negative
	cd ../.. && cargo test --offline --release -p evmrun --test facets -- --ignored --nocapture
	TARN_SPLIT_LIMIT=$(LIMIT) $(TARN) test
	! TARN_SPLIT_LIMIT=$(LIMIT) $(TARN) audit --ethlib > out/ethlib.log 2>&1
	grep -q "does not take a contract that is a router and facets" out/ethlib.log

# One process for all of the proofs would hold them all at once.
audit: check
	TARN_SPLIT_LIMIT=$(LIMIT) $(TARN) audit > out/audit.log 2>&1 || { cat out/audit.log; exit 1; }
	! grep "In one process" out/audit.log
	tail -n 9 out/audit.log

# A method that has to stay in the router is in no facet. One body with two
# selectors is in one facet, once. With so many runs a fork is worth its bytes
# in the facet of six methods.
regen:
	$(TARN) build --runs $(RUNS) --no-verify
	test ! -f out/facets.json
	cp out/Witness.hex out/One.hex
	TARN_SPLIT_LIMIT=$(LIMIT) $(TARN) build --runs $(RUNS) > out/split.log
	grep -q "^  .facets. the router, 436 B: 3 of 10 methods" out/split.log
	! grep "^facet\|\[facets\] Facet" out/split.log | grep -q "0xc74073a1\|0xacefafae"
	grep -q "Facet0 at .* B, with a fork: " out/split.log
	test -f out/FacetsDeploy.sol
