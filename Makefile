# build   the optimizer, the EVM runner and the example crates.
# test    Rust unit tests.
# lean    the checker and its soundness proof.
# check   test, lean, then every example's own check.

EXAMPLES := $(wildcard examples/*)

.PHONY: build test lean check

build:
	cargo build --release --workspace

test:
	cargo test --release --workspace

lean:
	cd formal && lake build

check: build test lean
	for example in $(EXAMPLES); do $(MAKE) -C $$example check || exit 1; done
