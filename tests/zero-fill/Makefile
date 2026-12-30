TARN := ../../target/release/tarn

.PHONY: check audit

check:
	$(TARN) build
	cd formal && lake build +Negative
	cd ../.. && cargo test --offline --release -p evmrun --test zero_fill -- --ignored

audit: check
	$(TARN) audit
