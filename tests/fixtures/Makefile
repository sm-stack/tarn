# One at a time: `make check` already runs directories side by side. With
# `--workspace` cargo builds the same `tarn` as `make build`. Without it,
# the two replace each other in target/release while tests run them.
PROJECTS := highlevel_frontend highlevel_types highlevel_returns region_return mixed_static_returns

.PHONY: check
check:
	lake build
	cd ../.. && cargo test --release --workspace --test project -- --ignored --exact --nocapture --test-threads=1 $(PROJECTS)
	cd nested-calldata && ../../../target/release/tarn test
	cd nested-calldata && ../../../target/release/tarn build --fast
	cd nested-calldata && ../../../target/release/tarn build --proof-only -j 2
	cd nested-calldata && ../../../target/release/tarn audit -j 2
	cd nested-calldata && forge test

.PHONY: bench
bench:
	cargo run --release -p bench -- fixtures-compare

.PHONY: roundtrip
roundtrip:
	cd mixed-returns && ../../../target/release/tarn build --fast
	cargo run --release -p bench -- fixtures-roundtrip
