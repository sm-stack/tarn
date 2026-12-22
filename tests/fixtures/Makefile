# Each works in directories of its own.
PROJECTS := highlevel_frontend highlevel_types highlevel_returns region_return mixed_static_returns

.PHONY: check
check:
	lake build
	cd ../.. && cargo test --release --test project -- --ignored --exact --nocapture --test-threads=2 $(PROJECTS)
	cd nested-calldata && ../../../target/release/tarn test
	cd nested-calldata && ../../../target/release/tarn build --fast
	cd nested-calldata && ../../../target/release/tarn verify -j 2
	cd nested-calldata && ../../../target/release/tarn audit -j 2
	cd nested-calldata && forge test

.PHONY: bench
bench:
	cargo run --release -p bench -- fixtures-compare

.PHONY: roundtrip
roundtrip:
	cd mixed-returns && ../../../target/release/tarn build --fast
	cargo run --release -p bench -- fixtures-roundtrip
