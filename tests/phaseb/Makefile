TARN := ../../target/release/tarn

.PHONY: regen check

regen:
	mkdir -p out
	cd formal && lake build +Main +Fixtures
	cd formal && lake env lean --run Export.lean graph
	$(TARN) build
	set -e; while read n counted; do $(TARN) lean out/$$n.graph out "$$n" --verify-ir --hot 1 --reduce-words 1 --counted-return $$counted > out/$$n.trace; done < out/entries
	cd formal && lake env lean --run Export.lean

check: regen
	$(TARN) verify
	cd formal && lake build +ExtraProofs
	cd formal && lake env lean Negative.lean
	cd formal && lake env lean ../Measure.lean
	grep -q 'simplified, shared.*17 B' out/Witness.trace
	grep -q '^xor ' out/Witness.graph
	! grep -q '^xor ' out/Witness.ir
	test -s out/Witness.rewrite
	cd ../.. && cargo test --offline --release -p evmrun --test phaseb -- kernels --ignored --nocapture --test-threads=1

.PHONY: audit
audit: check
	$(TARN) audit
include ../external.mk
