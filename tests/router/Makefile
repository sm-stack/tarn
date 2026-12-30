# Two projects that call each other. vault/ and router/ are Tx projects of
# their own, and the tests here run both runtimes in one world.
# check   for each: the layout lock, the build, the theorems, Spec and
#         Negative. Then the calls between them in revm.
# audit   check, then `tarn audit` of both runtimes.
RUNS ?= 2000
TARN := ../../../target/release/tarn

.PHONY: check layout regen audit

check: regen
	cd vault/src && lake build +SafeSpec +Negative
	cd router/src && lake build +Negative
	cd ../.. && cargo test --offline --release -p evmrun --test router -- --ignored

layout:
	mkdir -p vault/out router/out
	cd vault/src && lake build +Main +Tarn.Tx.Generate
	cd router/src && lake build +Main +Tarn.Tx.Generate
	cd vault/src && lake env lean --run Export.lean > ../out/storage.lock.json
	cd router/src && lake env lean --run Export.lean > ../out/storage.lock.json
	diff -u vault/storage.lock.json vault/out/storage.lock.json
	diff -u router/storage.lock.json router/out/storage.lock.json

regen: layout
	cd vault && $(TARN) build --runs $(RUNS)
	cd router && $(TARN) build --runs $(RUNS)

audit: check
	cd vault && $(TARN) audit --summary
	cd vault && $(TARN) audit
	cd router && $(TARN) audit --summary
	cd router && $(TARN) audit
