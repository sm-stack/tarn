# check   the layout lock, the build, the theorems, Spec and Negative, what
#         the claim about reentry rests on, and the runtime in revm.
# audit   check, then `tarn audit` of the runtime.
RUNS ?= 2000
TARN := ../../target/release/tarn

.PHONY: check layout regen audit

check: regen
	cd formal && lake build +Spec +Negative
	$(TARN) inspect --claim Spec.PayoutsSpec.books_reentered --strict-axioms
	cd ../.. && cargo test --offline --release -p evmrun --test payouts -- --ignored

layout:
	mkdir -p out
	cd formal && lake build +Main +Tarn.Tx.Generate
	cd formal && lake env lean --run Export.lean > ../out/storage.lock.json
	diff -u storage.lock.json out/storage.lock.json

regen: layout
	$(TARN) build --runs $(RUNS)
	$(TARN) verify

audit: check
	$(TARN) inspect
	$(TARN) audit
