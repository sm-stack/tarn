# check   the build, the theorems and Negative, then split as a router and a
#         facet, and both contracts in revm.
# audit   check, then `tarn audit` of both.
RUNS ?= 200
TARN := ../../target/release/tarn
# The code of split has 444 B and an immutable word. No chain has such a limit.
LIMIT := 430
# The method that reads the table and the table are more than this.
SMALL := 200

.PHONY: check regen split audit

check: regen split
	cd formal && lake build +Negative
	cd ../.. && cargo test --offline --release -p evmrun --test tables -- --ignored --nocapture

regen:
	$(TARN) build --runs $(RUNS)

# `letter` stays in the router although it is called least.
split:
	! (cd split && TARN_SPLIT_LIMIT=$(SMALL) ../$(TARN) build --no-verify) > out/small.log 2>&1
	grep -q "it reads a table of constants, which lies in the router's code" out/small.log
	cd split && TARN_SPLIT_LIMIT=$(LIMIT) ../$(TARN) build --runs $(RUNS) > out/split.log
	grep -q "^  .facets. the router, .*: 2 of 3 methods" split/out/split.log
	! grep "^facet\|\[facets\] Facet" split/out/split.log | grep -q "0xb9ff5ec9"

audit: check
	$(TARN) audit
	cd split && TARN_SPLIT_LIMIT=$(LIMIT) ../$(TARN) audit
