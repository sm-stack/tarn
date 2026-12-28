# check   the build as one code, then under a limit made up here, which makes
#         it a router with facets and proves them. Negative, with a cut that is
#         wrong each time, and both side by side in revm.
RUNS ?= 2000
TARN := ../../target/release/tarn
# The code has 716 B and two immutable words. No chain has such a limit.
LIMIT := 520

.PHONY: check regen

check: regen
	cd formal && lake build +Negative
	cd ../.. && cargo test --offline --release -p evmrun --test facets -- --ignored --nocapture

# A method that has to stay in the router is in no facet. One body with two
# selectors is in one facet, once.
regen:
	$(TARN) build --runs $(RUNS) --no-verify
	test ! -f out/facets.json
	cp out/Witness.hex out/One.hex
	TARN_SPLIT_LIMIT=$(LIMIT) $(TARN) build --runs $(RUNS) > out/split.log
	grep -q "^  .facets. the router, 447 B: 3 of 10 methods" out/split.log
	! grep "^facet\|\[facets\] Facet" out/split.log | grep -q "0xc74073a1\|0xacefafae"
	! $(TARN) audit > out/audit.log 2>&1
	grep -q "the last build is a router and facets" out/audit.log
