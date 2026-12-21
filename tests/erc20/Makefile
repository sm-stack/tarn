RUNS ?= 2000
TARN := ../../target/release/tarn
RUN := cargo run --offline --release -p evmrun --example erc20
SOLADY ?= out/reference/src/ERC20.sol
SOLADY_SHA := 0b96ce470f2ab3facccaa56c7aa9dd244dffb967ac9331f0747b5ad1c68f203d

.PHONY: check layout regen audit osaka measure

check: regen
	cd formal && lake build +Spec
	cd formal && lake env lean Negative.lean
	cd formal && lake env lean ../Dependencies.lean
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
	cd formal && lake env leanchecker --fresh Spec

# Optional only. Supply Solady v0.1.26 locally. Neither target fetches it.
osaka: regen
	mkdir -p out/reference/src
	if [ "$(SOLADY)" != out/reference/src/ERC20.sol ]; then cp "$(SOLADY)" out/reference/src/ERC20.sol; fi
	echo "$(SOLADY_SHA)  out/reference/src/ERC20.sol" | shasum -a 256 -c -
	cp Reference.sol out/reference/src/
	forge build --offline -j 1 --root out/reference --use 0.8.34 --evm-version osaka \
	  --optimize --optimizer-runs $(RUNS) --via-ir --no-cache --extra-output storageLayout
	$(RUN) -- --solady

# Run the timed commands directly, bypassing Lake's cached log replay.
measure: regen
	cd formal && time lake env lean Main.lean
	cd formal && lake env lean ../Measure.lean
	cd formal && lake env lean "$$PWD/Statements.lean"
