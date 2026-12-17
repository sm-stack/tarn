# Functions written with `do`: two reference functions, `exp64`'s `powChecked`
# and `calldata`'s `sumChecked`, rewritten with `throw`, `if` and Nat's own
# arithmetic; and three loops written with `for`, `merkle`'s `verify` and
# `verifyAt` and `tests/control`'s `roundsPlain`. Each is held to the code
# it is rewritten from. And loops written here, held to Solidity written
# here (`baseline/`): four that stop, with `break` and `throw` in a `for`,
# the kernels that take the checker's rule for a loop whose turn leaves
# it by itself (`loop_leaves`), `sumOdd` with a branch that joins between
# its two ways out; and `largest`, whose choice the cost model keeps
# computed with no branch, the kernel that takes the upper checker's rule
# for that (`maskOk`).
# A test of the reader of `do` functions (`formal/Adder/Surface/Do.lean`), not an
# example.
#
# check   Lean proofs, `same`, tamper rejection, the EVM comparison and the
#         cost model.
# same    `sumChecked` and `powChecked` match the fixtures byte for byte
#         in both runtime and gas model. `powChecked` uses explicit throws
#         and a two-sided branch on the same entry arguments as exp64.
#         `rounds` matches the control test byte for byte.
#         `verify` and `verifyAt` are the code of
#         the reference kernels as written, built here each time: the
#         reference artifacts are those kernels unrolled, which a `for`
#         is not.
# regen   rebuild the artifacts from the Lean sources.
# proofs  rewrite only the Lean files that prove them.

ROOT    := ../..
ADDER   := $(ROOT)/target/release/adder
EVMRUN  := $(ROOT)/target/release/evmrun
INPUTS  := $(ROOT)/target/release/calldata-rs
EXP64   := $(ROOT)/tests/fixtures/legacy/exp64
CALLDATA := $(ROOT)/tests/fixtures/legacy/calldata
MERKLE  := $(ROOT)/tests/fixtures/legacy/merkle
CONTROL := $(ROOT)/tests/control
PATHS   := $(ROOT)/target/release/merkle-rs
GEN     := lake env lean --run Gen.lean
EXPORT  := lake env lean --run Export.lean
# pow(uint128,uint128,uint128) and sum(uint256[])
POW     := fc58222a
SUM     := 0194db8e
# verify(bytes32[],bytes32,bytes32), verifyAt(bytes32[],bytes32,bytes32,uint256)
# and rounds(uint256,uint256)
VERIFY  := 5a9a49c7
AT      := 68b03208
ROUNDS  := e6da9213
# sumUntil, firstOver and mixUntil, each (uint256[],uint256)
UNTIL   := 98817720
OVER    := 14f9e59b
MIX     := f95d0e98
# largest(uint256[],uint256), a `for` with no way out: the mask kept
LARGEST := e4cf3e51
# sumOdd(uint256[],uint256)
ODD     := 9f192c29
STOPS   := sum-until first-over mix-until largest sum-odd
STOP    := baseline/out-r500/Stop.sol
CALLS   := $(ROOT)/target/release/do-rs
FORS    := verify verify-at rounds
U128    := cap:0:0x100000000000000000000000000000000 cap:1:0x100000000000000000000000000000000 cap:2:0x100000000000000000000000000000000
EDGES   := 0000000000000000000000000000000000000000000000000000000000000000 \
           0000000000000000000000000000000000000000000000000000000000000001 \
           0000000000000000000000000000000000000000000000000000000000000002 \
           0000000000000000000000000000000000000000000000010000000000000000 \
           0000000000000000000000000000000080000000000000000000000000000000 \
           00000000000000000000000000000000ffffffffffffffffffffffffffffffff \
           0000000000000000000000000000000100000000000000000000000000000000 \
           ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

.PHONY: check scalar lean same tamper diff cost regen proofs tools

check: lean scalar same tamper diff cost

# `tamper` runs `tamper-run` where what it reads has changed.
include $(ROOT)/tamper.mk

tools:
	$(MAKE) -C $(ROOT) build
	cd baseline && forge build

lean:
	cd formal && lake build

same:
	cmp artifacts/sum-checked.hex $(CALLDATA)/artifacts/sum-checked.hex
	cmp artifacts/sum-checked.gas $(CALLDATA)/artifacts/sum-checked.gas
	cmp artifacts/pow.hex $(EXP64)/artifacts/pow.hex
	cmp artifacts/pow.gas $(EXP64)/artifacts/pow.gas
	cmp artifacts/rounds.hex $(CONTROL)/artifacts/rounds-plain.hex
	cmp artifacts/rounds.gas $(CONTROL)/artifacts/rounds-plain.gas
	mkdir -p out/same
	cd formal && for k in verify verify-at; do $(EXPORT) as-written-$$k > ../out/as-written-$$k.graph || exit 1; done
	for k in verify verify-at; do $(ADDER) lean out/as-written-$$k.graph out/same $$k > /dev/null || exit 1; done
	for k in verify verify-at; do cmp artifacts/$$k.hex out/same/$$k.hex || exit 1; cmp artifacts/$$k.gas out/same/$$k.gas || exit 1; done

# Each corrupted artifact must be refused: the code by the lower check, the
# facts about its kernel of words by the upper one.
tamper-run: lean
	$(MAKE) -C $(ROOT) lean
	cd formal && $(GEN) pow tamper Do.PowTamper Do.PowArtifact ../artifacts/pow.hex ../artifacts/pow.ir ../artifacts/pow.plan PowTamper.lean
	cd formal && $(GEN) pow tamper-facts Do.PowFactsTamper Do.PowArtifact ../artifacts/pow.hex ../artifacts/pow.ir ../artifacts/pow.facts PowFactsTamper.lean
	cd formal && $(GEN) sum-checked-$$(cat ../artifacts/sum-checked.form) tamper-facts Do.SumCheckedFactsTamper Do.SumCheckedArtifact ../artifacts/sum-checked.hex ../artifacts/sum-checked.ir ../artifacts/sum-checked.facts ../artifacts/sum-checked.plan SumCheckedFactsTamper.lean
	cd formal && lake env lean PowTamper.lean && lake env lean PowFactsTamper.lean && lake env lean SumCheckedFactsTamper.lean
	cd formal && $(GEN) verify-at tamper-facts Do.VerifyAtFactsTamper Do.VerifyAtArtifact ../artifacts/verify-at.hex ../artifacts/verify-at.ir ../artifacts/verify-at.facts ../artifacts/verify-at.plan VerifyAtFactsTamper.lean
	cd formal && $(GEN) rounds tamper Do.RoundsTamper Do.RoundsArtifact ../artifacts/rounds.hex ../artifacts/rounds.ir ../artifacts/rounds.plan RoundsTamper.lean
	cd formal && $(GEN) rounds tamper-facts Do.RoundsFactsTamper Do.RoundsArtifact ../artifacts/rounds.hex ../artifacts/rounds.ir ../artifacts/rounds.facts ../artifacts/rounds.plan RoundsFactsTamper.lean
	cd formal && lake env lean VerifyAtFactsTamper.lean && lake env lean RoundsTamper.lean && lake env lean RoundsFactsTamper.lean
	cd formal && $(GEN) sum-until tamper-facts Do.SumUntilFactsTamper Do.SumUntilArtifact ../artifacts/sum-until.hex ../artifacts/sum-until.ir ../artifacts/sum-until.facts ../artifacts/sum-until.plan SumUntilFactsTamper.lean
	cd formal && $(GEN) first-over tamper-facts Do.FirstOverFactsTamper Do.FirstOverArtifact ../artifacts/first-over.hex ../artifacts/first-over.ir ../artifacts/first-over.facts ../artifacts/first-over.plan FirstOverFactsTamper.lean
	cd formal && $(GEN) mix-until tamper-facts Do.MixUntilFactsTamper Do.MixUntilArtifact ../artifacts/mix-until.hex ../artifacts/mix-until.ir ../artifacts/mix-until.facts ../artifacts/mix-until.plan MixUntilFactsTamper.lean
	cd formal && lake env lean SumUntilFactsTamper.lean && lake env lean FirstOverFactsTamper.lean && lake env lean MixUntilFactsTamper.lean
	cd formal && $(GEN) largest tamper-facts Do.LargestFactsTamper Do.LargestArtifact ../artifacts/largest.hex ../artifacts/largest.ir ../artifacts/largest.facts ../artifacts/largest.plan LargestFactsTamper.lean
	cd formal && lake env lean LargestFactsTamper.lean
	grep -q "a choice computed with no branch with its arms exchanged" formal/LargestFactsTamper.lean
	cd formal && $(GEN) sum-odd tamper-facts Do.SumOddFactsTamper Do.SumOddArtifact ../artifacts/sum-odd.hex ../artifacts/sum-odd.ir ../artifacts/sum-odd.facts ../artifacts/sum-odd.plan SumOddFactsTamper.lean
	cd formal && lake env lean SumOddFactsTamper.lean
	grep -q "a way out of a turn on the path where the turn goes on" formal/FirstOverFactsTamper.lean
	grep -q "the end of a turn read as what the kernel's turn leaves without how the test came out" formal/FirstOverFactsTamper.lean
	grep -q "a way out of a turn with another state than the turn leaves" formal/FirstOverFactsTamper.lean
	grep -q "a REVERT in a turn said to carry other bytes" formal/SumUntilFactsTamper.lean
	grep -q "a REVERT in a turn on the path where its requirement holds" formal/SumUntilFactsTamper.lean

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

regen: tools
	$(MAKE) -C $(ROOT) lean
	mkdir -p out
	cd formal && lake build Do.Pow Do.Sum Do.For Do.Stop Do.Scalar
	cd formal && for k in pow sum-checked sum-checked-by4 $(FORS) $(STOPS); do $(EXPORT) $$k > ../out/$$k.graph || exit 1; done
	$(ADDER) lean out/pow.graph artifacts pow
	$(ADDER) lean out/sum-checked.graph artifacts sum-checked --as by1 --form by4=out/sum-checked-by4.graph --turns 16
	for k in $(FORS) $(STOPS); do $(ADDER) lean out/$$k.graph artifacts $$k || exit 1; done
	$(MAKE) proofs

proofs:
	$(MAKE) -C $(ROOT) lean
	cd formal && lake build Do.Pow Do.Sum Do.For Do.Stop Do.Scalar
	cd formal && $(GEN) pow structured Do.PowArtifact ../artifacts/pow.hex ../artifacts/pow.ir ../artifacts/pow.facts ../artifacts/pow.plan Do/PowArtifact.lean
	cd formal && $(GEN) sum-checked-$$(cat ../artifacts/sum-checked.form) structured Do.SumCheckedArtifact ../artifacts/sum-checked.hex ../artifacts/sum-checked.ir ../artifacts/sum-checked.facts ../artifacts/sum-checked.plan Do/SumCheckedArtifact.lean
	cd formal && $(GEN) verify structured Do.VerifyArtifact ../artifacts/verify.hex ../artifacts/verify.ir ../artifacts/verify.facts ../artifacts/verify.plan Do/VerifyArtifact.lean
	cd formal && $(GEN) verify-at structured Do.VerifyAtArtifact ../artifacts/verify-at.hex ../artifacts/verify-at.ir ../artifacts/verify-at.facts ../artifacts/verify-at.plan Do/VerifyAtArtifact.lean
	cd formal && $(GEN) rounds structured Do.RoundsArtifact ../artifacts/rounds.hex ../artifacts/rounds.ir ../artifacts/rounds.facts ../artifacts/rounds.plan Do/RoundsArtifact.lean
	cd formal && $(GEN) sum-until structured Do.SumUntilArtifact ../artifacts/sum-until.hex ../artifacts/sum-until.ir ../artifacts/sum-until.facts ../artifacts/sum-until.plan Do/SumUntilArtifact.lean
	cd formal && $(GEN) first-over structured Do.FirstOverArtifact ../artifacts/first-over.hex ../artifacts/first-over.ir ../artifacts/first-over.facts ../artifacts/first-over.plan Do/FirstOverArtifact.lean
	cd formal && $(GEN) mix-until structured Do.MixUntilArtifact ../artifacts/mix-until.hex ../artifacts/mix-until.ir ../artifacts/mix-until.facts ../artifacts/mix-until.plan Do/MixUntilArtifact.lean
	cd formal && $(GEN) largest structured Do.LargestArtifact ../artifacts/largest.hex ../artifacts/largest.ir ../artifacts/largest.facts ../artifacts/largest.plan Do/LargestArtifact.lean
	cd formal && $(GEN) sum-odd structured Do.SumOddArtifact ../artifacts/sum-odd.hex ../artifacts/sum-odd.ir ../artifacts/sum-odd.facts ../artifacts/sum-odd.plan Do/SumOddArtifact.lean

# Exercise the scalar checker directly, independent of imperative lowering.
# Regenerate the two proofs here so changes in rule selection fail the test.
scalar: tools
	mkdir -p out/scalar
	cd formal && lake build Do.Scalar Do.Pow Do.Sum Do.For Do.Stop
	for k in forks stop; do \
	  (cd formal && $(EXPORT) $$k) > out/scalar/$$k.graph && \
	  $(ADDER) lean out/scalar/$$k.graph out/scalar $$k >/dev/null || exit 1; \
	done
	cd formal && for pair in forks:ForksProof stop:StopProof; do \
	  k=$${pair%:*}; mod=$${pair#*:}; f=../out/scalar/$$k; \
	  $(GEN) $$k structured Scalar.$$k $$f.hex $$f.ir $$f.facts $$f.plan ../out/scalar/$$mod.lean && \
	  lake env lean -R ../out/scalar -o ../out/scalar/$$mod.olean ../out/scalar/$$mod.lean || exit 1; \
	done
	for rule in pieceOk tableOk_split bothZero reversedForkOk loop_leaves leaveOk goesOk endsOk \
	  turnJumpOk turnJump_to forkVal_to asksOk failed_with last_asked refine_asked; do \
	  grep -qw "$$rule" out/scalar/ForksProof.lean out/scalar/StopProof.lean || { echo "Missing scalar rule $$rule"; exit 1; }; \
	done
	cd formal && lake env sh -c 'LEAN_PATH="../out/scalar:$$LEAN_PATH" lean ScalarMutants.lean'
