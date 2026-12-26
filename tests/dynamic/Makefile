# check   the build, the theorems, and the runtime in revm beside what solc
#         makes of baseline/ with 2,000 runs and with the most.
# audit   check, then `tarn audit` of the runtime.
RUNS ?= 2000
TARN := ../../target/release/tarn

.PHONY: check regen baseline audit

check: regen baseline
	grep -q 'bytes32\[\] calldata slots' out/IDynamic.sol
	grep -q "returns (bytes32\[\] memory)" out/IDynamic.sol
	cd ../.. && cargo test --offline --release -p evmrun --test dynamic -- --ignored

baseline:
	cd baseline && forge build --offline && FOUNDRY_PROFILE=most forge build --offline

regen:
	$(TARN) build --runs $(RUNS)

audit: check
	$(TARN) audit --summary
	$(TARN) audit
