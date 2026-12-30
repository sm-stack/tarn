# check   the build as one code, then under a limit made up here, which makes
#         it a router with facets and proves them. Negative, with a cut that is
#         wrong each time, both side by side in revm, and the exported library
#         under Foundry. Then refill, whose router takes two methods back, and
#         recover, whose facet asks ecrecover.
# audit   check, then `tarn audit` of all three codes, of refill and of recover.
RUNS ?= 5000
TARN := ../../target/release/tarn
# The code has 716 B and two immutable words. No chain has such a limit.
LIMIT := 520

# The code of refill has 389 B and an immutable word.
REFILL := 400
RECOVER := 300

.PHONY: check regen refill recover audit

check: regen refill recover
	cd formal && lake build +Negative
	cd ../.. && cargo test --offline --release -p evmrun --test facets -- --ignored --nocapture
	TARN_SPLIT_LIMIT=$(LIMIT) $(TARN) test
	# The theorem of the split code is about a run, and the other about none.
	TARN_SPLIT_LIMIT=$(LIMIT) $(TARN) audit --claim Statements.split --claim Statements.apart --strict-axioms > out/claims.log
	test "$$(grep -c "^  machine  .*reaches Tarn.EVM.RunsBundle, a run" out/claims.log)" = 1
	test "$$(grep -c "^  machine  .*the statement is about no run of bytecode" out/claims.log)" = 1
	! TARN_SPLIT_LIMIT=$(LIMIT) $(TARN) audit --ethlib > out/ethlib.log 2>&1
	grep -q "does not take a contract that is a router and facets" out/ethlib.log

# One process for all of the proofs would hold them all at once.
audit: check
	TARN_SPLIT_LIMIT=$(LIMIT) $(TARN) audit > out/audit.log 2>&1 || { cat out/audit.log; exit 1; }
	! grep "In one process" out/audit.log
	tail -n 9 out/audit.log
	cd refill && TARN_SPLIT_LIMIT=$(REFILL) ../$(TARN) audit
	cd recover && TARN_SPLIT_LIMIT=$(RECOVER) ../$(TARN) audit

# Both views leave before `mix` does, and come back once it has. `mix` stays out.
refill:
	cd refill && TARN_SPLIT_LIMIT=$(REFILL) ../$(TARN) build > out.log && mv out.log out/split.log
	grep -q "^  .facets. the router, .*: 3 of 4 methods" refill/out/split.log
	grep -q "Facet0 at .*: 0xb4bb58fb$$" refill/out/split.log

# The bytes 5f 19 fa are the call of ecrecover. On the side where it failed there
# is a mark in place of the REVERT and its three zeros.
recover:
	cd recover && TARN_SPLIT_LIMIT=$(RECOVER) ../$(TARN) build > out.log && mv out.log out/split.log
	grep -q "5f19fa61....575f5f61....565b" recover/out/Facet0.hex
	! grep -q "5f19fa" recover/out/Witness.hex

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
