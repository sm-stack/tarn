# check   the build, the theorems, Negative, the interface that is exported,
#         and the runtime in revm.
# audit   check, then `tarn audit` of the runtime.
RUNS ?= 200
TARN := ../../target/release/tarn

.PHONY: check regen audit

check: regen
	cd formal && lake build +Negative
	grep -q "struct Order { OrderComponents parameters; bytes signature; }" out/IPlaces.sol
	grep -q "function cancel(OrderComponents\[\] calldata orders)" out/IPlaces.sol
	! grep -q "Tuple1\|field0" out/IPlaces.sol
	cd ../.. && cargo test --offline --release -p evmrun --test places -- --ignored

regen:
	$(TARN) build --runs $(RUNS)

audit: check
	$(TARN) audit --summary
	$(TARN) audit
