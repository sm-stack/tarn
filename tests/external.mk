# Run from either Tx fixture. Each table is specialized and checked locally.
.PHONY: external
check: external
external:
	mkdir -p out
	cd formal && lake build +Api +Tarn.Tx.Generate
	$(TARN) inspect Api
	set -e; for entry in Api Context Metadata; do \
	  (cd formal && lake env lean --run ../../ApiExport.lean $$entry graph > ../out/$$entry.graph); \
	  $(TARN) lean out/$$entry.graph out $$entry --verify-ir > out/$$entry.trace; \
	  (cd formal && lake env lean --run ../../ApiExport.lean $$entry cert); \
	done
	cp out/Api.lean formal/ApiWitness.lean
	for entry in Context Metadata; do sed "/^import /d;s/Verified/$$entry/g" out/$$entry.lean >> formal/ApiWitness.lean; done
	cd formal && lake build +ApiWitness && lake env lean ../../ApiProof.lean
	cd ../.. && cargo test --offline --release -p evmrun --test external -- $(notdir $(CURDIR)) --ignored --nocapture
