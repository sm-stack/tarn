# The targets that tests/batch, tests/erc721 and tests/permit share. Each
# names itself in FIXTURE before it includes this.
# check   the layout lock, the build, both theorems, Spec and Negative, and
#         the Osaka runner against its model.
# audit   check, then `tarn audit` of the runtime.
# osaka   the same calls beside Reference.sol from solc 0.8.34, and its
#         layout against the lock. Needs forge and that solc installed.
RUNS ?= 2000
TARN := ../../target/release/tarn
RUN := cargo run --offline --release -p evmrun --example tokens -- $(FIXTURE)

.PHONY: check layout regen audit osaka

check: regen
	cd formal && lake build +Spec +Negative
	$(RUN)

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

osaka: regen
	mkdir -p out/reference/src
	cp Reference.sol out/reference/src/
	forge build --offline -j 1 --root out/reference --use 0.8.34 --evm-version osaka \
	  --optimize --optimizer-runs $(RUNS) --via-ir --no-cache --extra-output storageLayout
	$(RUN) --solc
