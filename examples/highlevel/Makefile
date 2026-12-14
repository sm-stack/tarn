.PHONY: check
check:
	lake build
	cd ../.. && cargo test --release --test project highlevel_frontend -- --ignored --exact --nocapture
	cd ../.. && cargo test --release --test project highlevel_types -- --ignored --exact --nocapture

.PHONY: bench
bench:
	python3 bench.py
