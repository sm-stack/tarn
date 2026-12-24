# check   the layout lock, the build, both theorems, Spec and Negative, and
#         the Osaka runner against its model.
# audit   check, then `tarn audit` of the runtime and of a deployed code.
# osaka   the same calls beside Reference.sol from solc 0.8.34, and its
#         layout against the lock. Needs forge and that solc installed.
RUNS ?= 2000
TARN := ../../target/release/tarn
RUN := cargo run --offline --release -p evmrun --example vault

.PHONY: check layout regen tamper audit osaka

check: tamper
	cd formal && lake build +Spec +Negative
	$(TARN) audit --claim Spec.VaultSpec.deposit_result --strict-axioms
	$(RUN)

# Change the first byte of the constructor, then the last of its runtime.
tamper: regen
	cp out/Creation.hex out/Creation.good
	sed "s/^../00/" out/Creation.good > out/Creation.hex
	! $(TARN) build --proof-only > out/tamper.log 2>&1
	sed "s/..$$/00/" out/Creation.good > out/Creation.hex
	! $(TARN) build --proof-only >> out/tamper.log 2>&1
	mv out/Creation.good out/Creation.hex
	grep -q "runtime mismatch at byte 0" out/tamper.log
	grep -q "does not end in the runtime" out/tamper.log

layout:
	mkdir -p out
	cd formal && lake build +Main +Tarn.Tx.Generate
	cd formal && lake env lean --run Export.lean > ../out/storage.lock.json
	diff -u storage.lock.json out/storage.lock.json

regen: layout
	$(TARN) build --runs $(RUNS)

# A deployed code is the runtime with the two words after it. One byte less
# or a word more is not what the manifest describes.
audit: check
	$(TARN) audit --summary
	$(TARN) audit
	printf '%s%064x%064x' "$$(tr -d '\n' < out/Witness.hex)" 4660 86 > out/Deployed.hex
	$(TARN) audit out/Deployed.hex
	sed "s/..$$//" out/Deployed.hex > out/Short.hex
	! $(TARN) audit out/Short.hex

osaka: regen
	mkdir -p out/reference/src
	cp Reference.sol out/reference/src/
	forge build --offline -j 1 --root out/reference --use 0.8.34 --evm-version osaka \
	  --optimize --optimizer-runs $(RUNS) --via-ir --no-cache --extra-output storageLayout
	$(RUN) -- --solc
