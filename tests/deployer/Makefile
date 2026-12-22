# A runtime followed by initcode and by an immutable word.
# check   the layout lock, the build, the theorems, Negative, and the
#         constructor and what it deploys in revm.
# audit   check, then `tarn audit` of the runtime. With another last byte in
#         the initcode it is refused.
RUNS ?= 2000
TARN := ../../target/release/tarn

.PHONY: check layout regen audit

check: regen
	cd formal && lake build +Negative
	cd ../.. && cargo test --offline --release -p evmrun --test deployer -- --ignored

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
	! $(TARN) audit 0x$$(sed "s/f3$$/00/" out/Witness.hex)
