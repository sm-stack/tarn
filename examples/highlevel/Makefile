.PHONY: check
check:
	lake build
	cd ../.. && cargo test --release --test project highlevel_frontend -- --ignored --exact --nocapture

.PHONY: bench
bench:
	python3 bench.py
