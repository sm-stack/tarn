# check   the build, the theorems, and the runtime in revm beside what solc
#         makes of baseline/ with 2,000 runs and with the most.
# audit   check, then `tarn audit` of the runtime.
RUNS ?= 2000
TARN := ../../target/release/tarn

.PHONY: check regen baseline audit

check: regen baseline
	grep -q 'event SafeSetup(address indexed initiator, address\[\] owners, uint256 threshold' out/IEncode.sol
	grep -q 'event Batched(bytes4 indexed kind, uint256\[\] values, address\[\] targets)' out/IEncode.sol
	cd ../.. && cargo test --offline --release -p evmrun --test encode -- --ignored

baseline:
	cd baseline && forge build && FOUNDRY_PROFILE=most forge build

regen:
	$(TARN) build --runs $(RUNS)

audit: check
	$(TARN) audit --summary
	$(TARN) audit
