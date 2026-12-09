# Functions written with `do`: two of the examples', `exp64`'s `powChecked`
# and `calldata`'s `sumChecked`, rewritten with `throw`, `if` and Nat's own
# arithmetic, and held to the examples' code. A test of the reader of `do`
# functions (`formal/Adder/Do.lean`), not an example.
#
# check   Lean proofs, `same`, tamper rejection, the EVM comparison and the
#         cost model.
# same    the code of `sumChecked` is the example's byte for byte, and so
#         is what the cost model says of it; `powChecked`'s is not (its
#         `if` is laid out from the other side: `docs/design/reader.md`),
#         and must not grow past the example's.
# regen   rebuild the artifacts from the Lean sources.
# proofs  rewrite only the Lean files that prove them.

ROOT    := ../..
ADDER   := $(ROOT)/target/release/adder
EVMRUN  := $(ROOT)/target/release/evmrun
INPUTS  := $(ROOT)/target/release/calldata-rs
EXP64   := $(ROOT)/examples/exp64
CALLDATA := $(ROOT)/examples/calldata
GEN     := lake env lean --run Gen.lean
EXPORT  := lake env lean --run Export.lean
# pow(uint128,uint128,uint128) and sum(uint256[])
POW     := fc58222a
SUM     := 0194db8e
U128    := cap:0:0x100000000000000000000000000000000 cap:1:0x100000000000000000000000000000000 cap:2:0x100000000000000000000000000000000
EDGES   := 0000000000000000000000000000000000000000000000000000000000000000 \
           0000000000000000000000000000000000000000000000000000000000000001 \
           0000000000000000000000000000000000000000000000000000000000000002 \
           0000000000000000000000000000000000000000000000010000000000000000 \
           0000000000000000000000000000000080000000000000000000000000000000 \
           00000000000000000000000000000000ffffffffffffffffffffffffffffffff \
           0000000000000000000000000000000100000000000000000000000000000000 \
           ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

.PHONY: check lean same tamper diff cost regen proofs tools

check: lean same tamper diff cost

tools:
	$(MAKE) -C $(ROOT) build

lean:
	cd formal && lake build

same:
	cmp artifacts/sum-checked.hex $(CALLDATA)/artifacts/sum-checked.hex
	cmp artifacts/sum-checked.gas $(CALLDATA)/artifacts/sum-checked.gas
	test $$(wc -c < artifacts/pow.hex) -le $$(wc -c < $(EXP64)/artifacts/pow.hex)

# Each corrupted artifact must be refused: the code by the lower check, the
# facts about its kernel of words by the upper one.
tamper: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && $(GEN) pow tamper Do.PowTamper Do.PowArtifact ../artifacts/pow.hex ../artifacts/pow.ir ../artifacts/pow.plan PowTamper.lean
	cd formal && $(GEN) pow tamper-facts Do.PowFactsTamper Do.PowArtifact ../artifacts/pow.hex ../artifacts/pow.ir ../artifacts/pow.facts PowFactsTamper.lean
	cd formal && $(GEN) sum-checked-$$(cat ../artifacts/sum-checked.form) tamper-facts Do.SumCheckedFactsTamper Do.SumCheckedArtifact ../artifacts/sum-checked.hex ../artifacts/sum-checked.ir ../artifacts/sum-checked.facts ../artifacts/sum-checked.plan SumCheckedFactsTamper.lean
	cd formal && lake env lean PowTamper.lean && lake env lean PowFactsTamper.lean && lake env lean SumCheckedFactsTamper.lean

# The baseline is the example's own code, which its check holds to the
# library's: the same inputs as there, a value sent among them.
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

cost: diff
	$(EVMRUN) cost artifacts/pow.hex artifacts/pow.gas 3 5000 $(POW) $(U128) in:out/edges3.txt path:any
	$(EVMRUN) cost artifacts/sum-checked.hex artifacts/sum-checked.gas 1 0 $(SUM) in:out/sum.txt

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Do.Pow Do.Sum
	cd formal && for k in pow sum-checked sum-checked-by4; do $(EXPORT) $$k > ../out/$$k.graph || exit 1; done
	$(ADDER) lean out/pow.graph artifacts pow
	$(ADDER) lean out/sum-checked.graph artifacts sum-checked --as by1 --form by4=out/sum-checked-by4.graph --turns 16
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Do.Pow Do.Sum
	cd formal && $(GEN) pow structured Do.PowArtifact ../artifacts/pow.hex ../artifacts/pow.ir ../artifacts/pow.facts ../artifacts/pow.plan Do/PowArtifact.lean
	cd formal && $(GEN) sum-checked-$$(cat ../artifacts/sum-checked.form) structured Do.SumCheckedArtifact ../artifacts/sum-checked.hex ../artifacts/sum-checked.ir ../artifacts/sum-checked.facts ../artifacts/sum-checked.plan Do/SumCheckedArtifact.lean
