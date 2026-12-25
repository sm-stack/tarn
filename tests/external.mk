# Run from either Tx fixture. Each table is specialized and checked locally.
.PHONY: external
check: external
external:
	mkdir -p out
	cd formal && lake build +Api +Tarn.Tx.Generate +Pipeline
	$(TARN) audit --summary Api
	cd formal && lake env lean --run ../../ApiExport.lean sh -ec 'cd ..; for entry in Api Context Metadata; do \
	  $(TARN) lean out/$$entry.graph out $$entry --verify-ir > out/$$entry.trace; done'
	cd formal && lake build +ApiWitness
	cd formal && lake env lean ../../ApiProof.lean
	cd ../.. && cargo test --offline --release -p evmrun --test external -- $(notdir $(CURDIR)) --ignored --nocapture
