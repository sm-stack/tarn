.PHONY: check
check:
	lake build
	cd ../.. && cargo test --release --test project highlevel_frontend -- --ignored --exact --nocapture
	cd ../.. && cargo test --release --test project highlevel_types -- --ignored --exact --nocapture
	cd ../.. && cargo test --release --test project highlevel_returns -- --ignored --exact --nocapture
	cd ../.. && cargo test --release --test project region_return -- --ignored --exact --nocapture
	cd ../.. && cargo test --release --test project mixed_static_returns -- --ignored --exact --nocapture
	cd f7 && ../../../target/release/adder test
	cd f7 && ../../../target/release/adder build --fast
	cd f7 && ../../../target/release/adder verify -j 4
	cd f7 && ../../../target/release/adder audit -j 4
	cd f7 && forge test

.PHONY: bench
bench:
	python3 bench.py
