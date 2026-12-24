TARN := ../../target/release/tarn

.PHONY: regen check

regen:
	mkdir -p out
	cd formal && lake build +Main +Fixtures +Pipeline
	$(TARN) build --no-verify
	cd formal && lake env lean --run Export.lean sh -ec 'cd ..; while read n counted; do \
	  $(TARN) lean out/$$n.graph out "$$n" --verify-ir --hot 1 --reduce-words 1 --counted-return $$counted > out/$$n.trace; done < out/entries'

check: regen
	$(TARN) build --proof-only
	cd formal && lake build +ExtraProofs +Negative
	cd formal && lake env lean ../Measure.lean
	grep -q 'simplified, shared.*17 B' out/Witness.trace
	grep -q '^wsub ' out/Witness.graph
	! grep -q '^wsub ' out/Witness.ir
	test -s out/Witness.rewrite
	cd formal && lake build +Tarn.Tx.Generate && lake env lean --run Skipped.lean > ../out/Skipped.trace
	grep -qx '  tidy skipped: a join has no line' out/Skipped.trace
	cd ../.. && cargo test --offline --release -p evmrun --test phaseb -- kernels --ignored --nocapture --test-threads=1

.PHONY: audit
audit: check
	$(TARN) audit
include ../external.mk
