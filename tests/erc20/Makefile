RUNS ?= 2000
TARN := ../../target/release/tarn
RUN := cargo run --offline --release -p evmrun --example erc20
SOLADY ?= out/reference/src/ERC20.sol
SOLADY_SHA := 0b96ce470f2ab3facccaa56c7aa9dd244dffb967ac9331f0747b5ad1c68f203d

.PHONY: check layout regen tamper blocks audit osaka measure

check: tamper
	cd formal && lake build +Spec +Negative +Dependencies
	$(TARN) audit --claim Spec.TokenSpec.move_result --strict-axioms
	$(TARN) audit --claim Statements.Verified.bytecode
	$(RUN)
	$(MAKE) blocks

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

# The same bytes proved from the blocks of the witness. Then the ways of the
# first branch change places, and the second block starts a byte further on.
# However this ends, the witness that `regen` wrote is put back.
WITNESS := formal/Witness.lean
blocks: regen
	cp $(WITNESS) out/Witness.arms
	cp out/Witness.hex out/Witness.arms.hex
	@set -eu; \
	trap 'cp out/Witness.arms $(WITNESS)' EXIT; trap 'exit 1' HUP INT TERM; \
	refused() { \
	  if cmp -s $(WITNESS) out/Witness.blocks; then echo "$$1: nothing was changed"; exit 1; fi; \
	  if $(TARN) build --proof-only > out/$$1.log 2>&1; then echo "$$1: accepted"; exit 1; fi; \
	  grep -q "Statements.lean.*Tactic .decide" out/$$1.log || { cat out/$$1.log; exit 1; }; \
	  echo "$$1: refused"; \
	}; \
	TARN_CFG_BLOCKS=1 $(TARN) build --runs $(RUNS); \
	cmp out/Witness.hex out/Witness.arms.hex; \
	cp $(WITNESS) out/Witness.blocks; \
	sed -E "/^def blocks/s/\(\.branch ([0-9]+) ([0-9]+) ([0-9]+),/(.branch \1 \3 \2,/" out/Witness.blocks > $(WITNESS); \
	refused target; \
	at=$$(sed -n "/^def blocks/p" out/Witness.blocks | grep -o "{entry := ⟨[0-9]*," | sed -n 2p | tr -dc 0-9); \
	sed "/^def blocks/s/{entry := ⟨$$at,/{entry := ⟨$$((at + 1)),/" out/Witness.blocks > $(WITNESS); \
	refused entry

layout:
	mkdir -p out
	cd formal && lake build +Main +Tarn.Tx.Generate
	cd formal && lake env lean --run Export.lean > ../out/storage.lock.json
	diff -u storage.lock.json out/storage.lock.json

regen: layout
	$(TARN) build --runs $(RUNS)

audit: check
	$(TARN) audit --summary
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
