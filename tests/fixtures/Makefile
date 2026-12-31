# Each package checks the bytecode theorem and runs all of its ABI cases.
TYPED := fast guarded missing standalone pair typed sum merkle rlp
TARN := $(abspath ../../target/release/tarn)

.PHONY: check bench roundtrip
check:
	for project in $(TYPED); do (cd typed-abi/$$project && $(TARN) test) || exit 1; done
	cd mixed-returns && $(TARN) test
	cd mixed-returns && $(TARN) audit --claim Statements.Verified.bytecode
	$(MAKE) bench

bench:
	cargo run --release -p bench -- fixtures-compare

roundtrip:
	cd mixed-returns && $(TARN) build --fast
	cargo run --release -p bench -- fixtures-roundtrip
