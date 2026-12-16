.PHONY: check
check:
	lake build
	cd ../.. && cargo test --release --test project highlevel_frontend -- --ignored --exact --nocapture
	cd ../.. && cargo test --release --test project highlevel_types -- --ignored --exact --nocapture
	cd ../.. && cargo test --release --test project highlevel_returns -- --ignored --exact --nocapture
	cd ../.. && cargo test --release --test project region_return -- --ignored --exact --nocapture
	cd ../.. && cargo test --release --test project mixed_static_returns -- --ignored --exact --nocapture
	cd nested-calldata && ../../../target/release/adder test
	cd nested-calldata && ../../../target/release/adder build --fast
	cd nested-calldata && ../../../target/release/adder verify -j 2
	cd nested-calldata && ../../../target/release/adder audit -j 2
	cd nested-calldata && forge test

.PHONY: bench
bench:
	cargo run --release -p bench -- fixtures-compare

.PHONY: roundtrip
roundtrip:
	cd mixed-returns && ../../../target/release/adder build --fast
	cargo run --release -p bench -- fixtures-roundtrip
