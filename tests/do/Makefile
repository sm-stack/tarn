# Retain the EVM differential and gas tests on the reference bytecode.
# The ordered compiler's proof tests run in the project suite.
ROOT    := ../..
EVMRUN  := $(ROOT)/target/release/evmrun
INPUTS  := $(ROOT)/target/release/calldata-rs
EXP64   := $(ROOT)/tests/fixtures/legacy/exp64
CALLDATA := $(ROOT)/tests/fixtures/legacy/calldata
MERKLE  := $(ROOT)/tests/fixtures/legacy/merkle
CONTROL := $(ROOT)/tests/control
PATHS   := $(ROOT)/target/release/merkle-rs
POW     := fc58222a
SUM     := 0194db8e
VERIFY  := 5a9a49c7
AT      := 68b03208
ROUNDS  := e6da9213
UNTIL   := 98817720
OVER    := 14f9e59b
MIX     := f95d0e98
LARGEST := e4cf3e51
ODD     := 9f192c29
STOP    := baseline/out-r500/Stop.sol
CALLS   := $(ROOT)/target/release/do-rs
U128    := cap:0:0x100000000000000000000000000000000 cap:1:0x100000000000000000000000000000000 cap:2:0x100000000000000000000000000000000
EDGES   := 0000000000000000000000000000000000000000000000000000000000000000 \
           0000000000000000000000000000000000000000000000000000000000000001 \
           0000000000000000000000000000000000000000000000000000000000000002 \
           0000000000000000000000000000000000000000000000010000000000000000 \
           0000000000000000000000000000000080000000000000000000000000000000 \
           00000000000000000000000000000000ffffffffffffffffffffffffffffffff \
           0000000000000000000000000000000100000000000000000000000000000000 \
           ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

.PHONY: check diff cost tools same
check: cost same

tools:
	$(MAKE) -C $(ROOT) build
	cd baseline && forge build

same:
	cmp artifacts/sum-checked.hex $(CALLDATA)/artifacts/sum-checked.hex
	cmp artifacts/sum-checked.gas $(CALLDATA)/artifacts/sum-checked.gas
	cmp artifacts/pow.hex $(EXP64)/artifacts/pow.hex
	cmp artifacts/pow.gas $(EXP64)/artifacts/pow.gas
	cmp artifacts/rounds.hex $(CONTROL)/artifacts/rounds-plain.hex
	cmp artifacts/rounds.gas $(CONTROL)/artifacts/rounds-plain.gas

diff: tools
	mkdir -p out
	for a in $(EDGES); do for b in $(EDGES); do for c in $(EDGES); do echo "$$a$$b$$c"; done; done; done > out/edges3.txt
	$(EVMRUN) diff $(EXP64)/artifacts/pow.hex artifacts/pow.hex 3 5000 $(POW) in:out/edges3.txt
	$(EVMRUN) diff $(EXP64)/artifacts/pow.hex artifacts/pow.hex 3 5000 $(POW) bits:0 bits:1 bits:2
	$(EVMRUN) diff $(EXP64)/artifacts/pow.hex artifacts/pow.hex 3 5000 $(POW) cap:0:3 cap:1:3 cap:2:3
	$(EVMRUN) diff $(EXP64)/artifacts/pow.hex artifacts/pow.hex 3 5000 $(POW) $(U128)
	$(EVMRUN) diff $(EXP64)/artifacts/pow.hex artifacts/pow.hex 3 1000 $(POW) $(U128) value:1
	$(INPUTS) sum 5000 > out/sum.txt
	$(INPUTS) sum 5000 bad > out/sum-bad.txt
	$(EVMRUN) diff $(CALLDATA)/artifacts/sum-checked.hex artifacts/sum-checked.hex 1 0 $(SUM) in:out/sum.txt
	$(EVMRUN) diff $(CALLDATA)/artifacts/sum-checked.hex artifacts/sum-checked.hex 1 5000 $(SUM) in:out/sum-bad.txt
	$(PATHS) paths 5000 > out/paths.txt
	$(PATHS) paths-at 5000 > out/paths-at.txt
	$(EVMRUN) diff $(MERKLE)/artifacts/verify.hex artifacts/verify.hex 3 0 $(VERIFY) in:out/paths.txt
	$(EVMRUN) diff $(MERKLE)/artifacts/verify-at.hex artifacts/verify-at.hex 4 0 $(AT) in:out/paths-at.txt
	$(EVMRUN) diff $(CONTROL)/artifacts/rounds-plain.hex artifacts/rounds.hex 2 5000 $(ROUNDS) cap:1:17
	$(EVMRUN) diff $(CONTROL)/artifacts/rounds-plain.hex artifacts/rounds.hex 2 1000 $(ROUNDS) cap:1:40
	$(CALLS) stop 5000 > out/stop.txt
	$(EVMRUN) diff $(STOP)/SumUntil.json artifacts/sum-until.hex 2 0 $(UNTIL) in:out/stop.txt
	$(EVMRUN) diff $(STOP)/FirstOver.json artifacts/first-over.hex 2 0 $(OVER) in:out/stop.txt
	$(EVMRUN) diff $(STOP)/MixUntil.json artifacts/mix-until.hex 2 0 $(MIX) in:out/stop.txt
	$(EVMRUN) diff $(STOP)/Largest.json artifacts/largest.hex 2 0 $(LARGEST) in:out/stop.txt
	$(EVMRUN) diff $(STOP)/SumOdd.json artifacts/sum-odd.hex 2 0 $(ODD) in:out/stop.txt

cost: diff
	$(EVMRUN) cost artifacts/pow.hex artifacts/pow.gas 3 5000 $(POW) $(U128) in:out/edges3.txt path:any
	$(EVMRUN) cost artifacts/sum-checked.hex artifacts/sum-checked.gas 1 0 $(SUM) in:out/sum.txt
	$(EVMRUN) cost artifacts/verify.hex artifacts/verify.gas 3 0 $(VERIFY) in:out/paths.txt
	$(EVMRUN) cost artifacts/verify-at.hex artifacts/verify-at.gas 4 0 $(AT) in:out/paths-at.txt
	$(EVMRUN) cost artifacts/rounds.hex artifacts/rounds.gas 2 1000 $(ROUNDS) cap:1:17
	$(EVMRUN) cost artifacts/sum-until.hex artifacts/sum-until.gas 2 0 $(UNTIL) in:out/stop.txt
	$(EVMRUN) cost artifacts/first-over.hex artifacts/first-over.gas 2 0 $(OVER) in:out/stop.txt
	$(EVMRUN) cost artifacts/mix-until.hex artifacts/mix-until.gas 2 0 $(MIX) in:out/stop.txt
	$(EVMRUN) cost artifacts/largest.hex artifacts/largest.gas 2 0 $(LARGEST) in:out/stop.txt
	$(EVMRUN) cost artifacts/sum-odd.hex artifacts/sum-odd.gas 2 0 $(ODD) in:out/stop.txt
