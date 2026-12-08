# build   the optimizer, the EVM runner and the example crates.
# test    Rust unit tests.
# lean    the checker and its soundness proof.
# rules   test, lean, then the check of every kernel under tests/: those
#         written to take a rule of the checker or a path of the optimizer.
# check   rules, then every example's own check.

EXAMPLES := $(wildcard examples/*)
TESTS    := $(wildcard tests/*)

.PHONY: build test lean rules check

build:
	cargo build --release --workspace

test:
	cargo test --release --workspace

lean:
	cd formal && lake build

# The opcodes `adder pack` reads a code by are the model's.
rules: build test lean
	./target/release/adder opcodes > target/opcodes.txt
	cd formal && lake env lean --run Opcodes.lean | diff ../target/opcodes.txt -
	for dir in $(TESTS); do $(MAKE) -C $$dir check || exit 1; done

check: rules
	for dir in $(EXAMPLES); do $(MAKE) -C $$dir check || exit 1; done
