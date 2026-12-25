# check   the build, the theorems, and the runtime in revm.
# audit   check, then `tarn audit` of the runtime.
RUNS ?= 2000
TARN := ../../target/release/tarn

.PHONY: check regen audit

check: regen
	grep -q 'bytes32\[\] calldata slots' out/IDynamic.sol
	cd ../.. && cargo test --offline --release -p evmrun --test dynamic -- --ignored

regen:
	$(TARN) build --runs $(RUNS)

audit: check
	$(TARN) audit --summary
	$(TARN) audit
