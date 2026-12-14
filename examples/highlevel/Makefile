.PHONY: check
check:
	lake build
	cd ../.. && cargo test --release --test project highlevel_frontend -- --ignored --exact --nocapture
	cd ../.. && cargo test --release --test project highlevel_types -- --ignored --exact --nocapture
	cd ../.. && cargo test --release --test project highlevel_returns -- --ignored --exact --nocapture
	cd ../.. && cargo test --release --test project region_return -- --ignored --exact --nocapture
	cd ../.. && cargo test --release --test project mixed_static_returns -- --ignored --exact --nocapture

.PHONY: bench
bench:
	python3 bench.py
