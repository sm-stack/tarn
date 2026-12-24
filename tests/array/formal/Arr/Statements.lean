/-
STATEMENTS for functions that keep arrays.

What to read. Each theorem states an ordinary Lean function that returns
`May (List Nat)`: the functions (`Arr/Functions.lean`: `sortUnique` with
`shift`, `layer`, `batchInv` with `powP`, `runMax`, `packRuns`, `window`, `Arr/Rom.lean` for `tariff` and
`score`, `Arr/Leaf.lean` for `gates`, `Arr/Nested.lean` for `distribute`, `scanRows` and `twoPass`, and `Arr/Slices.lean`
for `digest` and `tagged`, `Arr/Workspace.lean` for `filterPair` and `oddTotals`,
`Arr/Scoped.lean` for `scaled` and `buckets`, `Arr/Precompiles.lean`
for `power` and `sha`, and `Arr/Sized.lean` for `sized`), what they are
written with (`formal/Tarn/Plain.lean`: `May`, which is
`Except (List Nat)`, and `Outcome.of`, which reads a value returned as
the words returned and the bytes raised as the bytes of the revert; the
arithmetic on words, `keccak`, `keccakBytes` and `arrBytes`, the bytes a
hash takes of an array), Lean's own `do`, `if`, `throw`,
`for ... in [0:n]` with `let mut` and `break`, and its `Array Nat` with
`Array.replicate`, `a[i]!`, `a.set! i v` and `a.size`, and `Machine.lean`
with `Call`, `W`, `P` and `Outcome` from `Lang.lean`. Nothing of the
kernel language, of `DoArr.lean` or of the reader: an array of a function
is Lean's, wherever the code keeps it.

The checkers (`Check.lean`, `Region.lean`, `Rom.lean`, `Precompile.lean`, `ArrLoop.lean`,
`RefineArr.lean`), their soundness proofs, `DoArr.lean` and
`ArrPlain.lean`, the reader and the generated artifact files need no
review: Lean's kernel checks them. Nor does the copy of each kernel the
optimizer lowered (`artifacts/<name>.low`).

What these do not say. That a function is the Solidity under `baseline/`:
`make diff` runs both on 5,000 calls laid out as the ABI lays them out,
and a call that is not so laid out is not compared. `Chain` supplies both the hash and the
precompiles. The proofs assume no properties of their implementations. The model has no
gas, and its memory is as large as an address: that the code's regions
fit a real call's memory is not said.

`Machine.lean` reads with `Tx/Tree.lean`. Each `_stock` theorem is what the
checker proves, on the machine of `Evm.lean`: a step of the proof, and
nothing to review.
-/
import Tarn.Proof.Machine
import Arr.Functions
import Arr.Rom
import Arr.Leaf
import Arr.SortArtifact
import Arr.LayerArtifact
import Arr.BatchArtifact
import Arr.MaxArtifact
import Arr.PackArtifact
import Arr.WindowArtifact
import Arr.TariffArtifact
import Arr.ScoreArtifact
import Arr.GatesArtifact
import Arr.DistributeArtifact
import Arr.ScanRowsArtifact
import Arr.TwoPassArtifact
import Arr.DigestArtifact
import Arr.TaggedArtifact
import Arr.FilterPairArtifact
import Arr.OddTotalsArtifact
import Arr.ScaledArtifact
import Arr.BucketsArtifact
import Arr.PowerArtifact
import Arr.ShaArtifact
import Arr.CompactArtifact
import Arr.ShrinkArtifact
import Arr.SnapshotArtifact
import Arr.ForkBufferArtifact
import Arr.SizedArtifact

open Tarn
open Tx (TxCall Own)

namespace Arr

/-! The modulus is the default `P`; the functions compute on words alone. -/
example : sortUnique.kernel.modulus = P := rfl
example : layer.kernel.modulus = P := rfl
example : batchInv.kernel.modulus = P := rfl
example : runMax.kernel.modulus = P := rfl
example : packRuns.kernel.modulus = P := rfl

/-- The bytes compiled from `sortUnique`. -/
noncomputable def sortUniqueCode : List Nat := SortArtifact.code

theorem sortUnique_stock (cd : Call) :
    Runs cd sortUniqueCode (.of (sortUnique cd (cd 4) (cd 36))) :=
  sortUnique.outcome cd ▸ SortArtifact.runs cd

/-- On every call the code does what `sortUnique` says of the words at 4
    and 36: it reverts with no data where the array's length or the count
    of its distinct words is 2^32 or more, and else returns that count
    and the hash of the sorted distinct words. -/
theorem sortUnique_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own sortUniqueCode (EVM.ended own (.of (sortUnique cd.toCall (cd.toCall 4) (cd.toCall 36)))) :=
  (EVM.runs_of_stock (by decide +kernel) sortUnique_stock cd own :)

/-- info: 'Arr.sortUnique_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sortUnique_bytecode

/-- The bytes compiled from `layer`. -/
noncomputable def layerCode : List Nat := LayerArtifact.code

theorem layer_stock (cd : Call) :
    Runs cd layerCode (.of (layer cd (cd 4) (cd 36))) :=
  layer.outcome cd ▸ LayerArtifact.runs cd

/-- On every call the code does what `layer` says: the hash of each two
    words kept in a second array, and the hash of that array. -/
theorem layer_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own layerCode (EVM.ended own (.of (layer cd.toCall (cd.toCall 4) (cd.toCall 36)))) :=
  (EVM.runs_of_stock (by decide +kernel) layer_stock cd own :)

/-- info: 'Arr.layer_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms layer_bytecode

/-- The bytes compiled from `batchInv`. -/
noncomputable def batchInvCode : List Nat := BatchArtifact.code

theorem batchInv_stock (cd : Call) :
    Runs cd batchInvCode (.of (batchInv cd (cd 4) (cd 36))) :=
  batchInv.outcome cd ▸ BatchArtifact.runs cd

/-- On every call the code does what `batchInv` says: the products kept,
    one power in a function, and the hash of what the way back leaves. -/
theorem batchInv_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own batchInvCode (EVM.ended own (.of (batchInv cd.toCall (cd.toCall 4) (cd.toCall 36)))) :=
  (EVM.runs_of_stock (by decide +kernel) batchInv_stock cd own :)

/-- info: 'Arr.batchInv_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms batchInv_bytecode

/-- The bytes compiled from `runMax`. -/
noncomputable def runMaxCode : List Nat := MaxArtifact.code

theorem runMax_stock (cd : Call) :
    Runs cd runMaxCode (.of (runMax cd (cd 4) (cd 36))) :=
  runMax.outcome cd ▸ MaxArtifact.runs cd

/-- On every call the code does what `runMax` says: a loop that stops at
    the first zero, a store under a choice in its turn. -/
theorem runMax_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own runMaxCode (EVM.ended own (.of (runMax cd.toCall (cd.toCall 4) (cd.toCall 36)))) :=
  (EVM.runs_of_stock (by decide +kernel) runMax_stock cd own :)

/-- info: 'Arr.runMax_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms runMax_bytecode

/-- The bytes compiled from `packRuns`. -/
noncomputable def packRunsCode : List Nat := PackArtifact.code

theorem packRuns_stock (cd : Call) :
    Runs cd packRunsCode (.of (packRuns cd (cd 4) (cd 36))) :=
  packRuns.outcome cd ▸ PackArtifact.runs cd

/-- On every call the code packs equal neighbours and reverts on an
    unpaired zero, including one in the last slot. -/
theorem packRuns_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own packRunsCode (EVM.ended own (.of (packRuns cd.toCall (cd.toCall 4) (cd.toCall 36)))) :=
  (EVM.runs_of_stock (by decide +kernel) packRuns_stock cd own :)

/-- info: 'Arr.packRuns_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms packRuns_bytecode

theorem window_stock (cd : Call) :
    Runs cd WindowArtifact.code (.of (window cd)) :=
  window.outcome cd ▸ WindowArtifact.runs cd

theorem window_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own WindowArtifact.code (EVM.ended own (.of (window cd.toCall))) :=
  (EVM.runs_of_stock (by decide +kernel) window_stock cd own :)

/-- info: 'Arr.window_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms window_bytecode

theorem tariff_stock (cd : Call) :
    Runs cd TariffArtifact.code (.of (tariff (cd 4))) :=
  tariff.outcome cd ▸ TariffArtifact.runs cd

theorem tariff_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own TariffArtifact.code (EVM.ended own (.of (tariff (cd.toCall 4)))) :=
  (EVM.runs_of_stock (by decide +kernel) tariff_stock cd own :)

/-- info: 'Arr.tariff_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms tariff_bytecode

theorem score_stock (cd : Call) :
    Runs cd ScoreArtifact.code (.of (score (cd 4) (cd 36))) :=
  score.outcome cd ▸ ScoreArtifact.runs cd

theorem score_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own ScoreArtifact.code (EVM.ended own (.of (score (cd.toCall 4) (cd.toCall 36)))) :=
  (EVM.runs_of_stock (by decide +kernel) score_stock cd own :)

/-- info: 'Arr.score_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms score_bytecode

theorem gates_stock (cd : Call) :
    Runs cd GatesArtifact.code (.of (gates (cd 4))) :=
  gates.outcome cd ▸ GatesArtifact.runs cd

theorem gates_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own GatesArtifact.code (EVM.ended own (.of (gates (cd.toCall 4)))) :=
  (EVM.runs_of_stock (by decide +kernel) gates_stock cd own :)

/-- info: 'Arr.gates_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms gates_bytecode

theorem distribute_stock (cd : Call) :
    Runs cd DistributeArtifact.code (.of (distribute (cd 4) (cd 36))) :=
  distribute.outcome cd ▸ DistributeArtifact.runs cd

theorem distribute_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own DistributeArtifact.code (EVM.ended own (.of (distribute (cd.toCall 4) (cd.toCall 36)))) :=
  (EVM.runs_of_stock (by decide +kernel) distribute_stock cd own :)

/-- info: 'Arr.distribute_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms distribute_bytecode

theorem scanRows_stock (cd : Call) :
    Runs cd ScanRowsArtifact.code (.of (scanRows (cd 4) (cd 36))) :=
  scanRows.outcome cd ▸ ScanRowsArtifact.runs cd

theorem scanRows_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own ScanRowsArtifact.code (EVM.ended own (.of (scanRows (cd.toCall 4) (cd.toCall 36)))) :=
  (EVM.runs_of_stock (by decide +kernel) scanRows_stock cd own :)

/-- info: 'Arr.scanRows_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms scanRows_bytecode

theorem twoPass_stock (cd : Call) :
    Runs cd TwoPassArtifact.code (.of (twoPass (cd 4))) :=
  twoPass.outcome cd ▸ TwoPassArtifact.runs cd

theorem twoPass_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own TwoPassArtifact.code (EVM.ended own (.of (twoPass (cd.toCall 4)))) :=
  (EVM.runs_of_stock (by decide +kernel) twoPass_stock cd own :)

/-- info: 'Arr.twoPass_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms twoPass_bytecode

theorem digest_stock (cd : Call) :
    Runs cd DigestArtifact.code (.of (digest cd (cd 4) (cd 36))) :=
  digest.outcome cd ▸ DigestArtifact.runs cd

theorem digest_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own DigestArtifact.code (EVM.ended own (.of (digest cd.toCall (cd.toCall 4) (cd.toCall 36)))) :=
  (EVM.runs_of_stock (by decide +kernel) digest_stock cd own :)

/-- info: 'Arr.digest_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms digest_bytecode

theorem tagged_stock (cd : Call) :
    Runs cd TaggedArtifact.code (.of (tagged cd (cd 4) (cd 36) (cd 68))) :=
  tagged.outcome cd ▸ TaggedArtifact.runs cd

theorem tagged_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own TaggedArtifact.code (EVM.ended own (.of (tagged cd.toCall (cd.toCall 4) (cd.toCall 36) (cd.toCall 68)))) :=
  (EVM.runs_of_stock (by decide +kernel) tagged_stock cd own :)

/-- info: 'Arr.tagged_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms tagged_bytecode

theorem filterPair_stock (cd : Call) :
    Runs cd FilterPairArtifact.code (.of (filterPair cd (cd 4))) :=
  filterPair.outcome cd ▸ FilterPairArtifact.runs cd

-- Without the seal the elaborator runs `filterPair` to see what `Runs` says.
seal EVM.Runs in
theorem filterPair_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own FilterPairArtifact.code (EVM.ended own (.of (filterPair cd.toCall (cd.toCall 4)))) :=
  (EVM.runs_of_stock (by decide +kernel) filterPair_stock cd own :)

/-- info: 'Arr.filterPair_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms filterPair_bytecode

theorem oddTotals_stock (cd : Call) :
    Runs cd OddTotalsArtifact.code (.of (oddTotals cd)) :=
  oddTotals.outcome cd ▸ OddTotalsArtifact.runs cd

theorem oddTotals_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own OddTotalsArtifact.code (EVM.ended own (.of (oddTotals cd.toCall))) :=
  (EVM.runs_of_stock (by decide +kernel) oddTotals_stock cd own :)

/-- info: 'Arr.oddTotals_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms oddTotals_bytecode

theorem scaled_stock (cd : Call) :
    Runs cd ScaledArtifact.code (.of (scaled cd (cd 4))) :=
  scaled.outcome cd ▸ ScaledArtifact.runs cd

theorem scaled_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own ScaledArtifact.code (EVM.ended own (.of (scaled cd.toCall (cd.toCall 4)))) :=
  (EVM.runs_of_stock (by decide +kernel) scaled_stock cd own :)

/-- info: 'Arr.scaled_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms scaled_bytecode

theorem buckets_stock (cd : Call) :
    Runs cd BucketsArtifact.code (.of (buckets cd (cd 4))) :=
  buckets.outcome cd ▸ BucketsArtifact.runs cd

theorem buckets_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own BucketsArtifact.code (EVM.ended own (.of (buckets cd.toCall (cd.toCall 4)))) :=
  (EVM.runs_of_stock (by decide +kernel) buckets_stock cd own :)

/-- info: 'Arr.buckets_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms buckets_bytecode

theorem power_stock (cd : Call) :
    Runs cd PowerArtifact.code (.of (power cd (cd 4) (cd 36) (cd 68))) :=
  power.outcome cd ▸ PowerArtifact.runs cd

theorem power_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own PowerArtifact.code (EVM.ended own (.of (power cd.toCall (cd.toCall 4) (cd.toCall 36) (cd.toCall 68)))) :=
  (EVM.runs_of_stock (by decide +kernel) power_stock cd own :)

/-- info: 'Arr.power_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms power_bytecode

theorem sha_stock (cd : Call) :
    Runs cd ShaArtifact.code (.of (sha cd (cd 4) (cd 36))) :=
  sha.outcome cd ▸ ShaArtifact.runs cd

theorem sha_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own ShaArtifact.code (EVM.ended own (.of (sha cd.toCall (cd.toCall 4) (cd.toCall 36)))) :=
  (EVM.runs_of_stock (by decide +kernel) sha_stock cd own :)

/-- info: 'Arr.sha_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sha_bytecode

theorem shrink_stock (cd : Call) :
    Runs cd ShrinkArtifact.code (.of (shrink cd (cd 4))) :=
  shrink.outcome cd ▸ ShrinkArtifact.runs cd

theorem shrink_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own ShrinkArtifact.code (EVM.ended own (.of (shrink cd.toCall (cd.toCall 4)))) :=
  (EVM.runs_of_stock (by decide +kernel) shrink_stock cd own :)

/-- info: 'Arr.shrink_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms shrink_bytecode

theorem snapshot_stock (cd : Call) :
    Runs cd SnapshotArtifact.code (.of (snapshot cd (cd 4) (cd 36) (cd 68) (cd 100))) :=
  snapshot.outcome cd ▸ SnapshotArtifact.runs cd

theorem snapshot_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own SnapshotArtifact.code (EVM.ended own (.of (snapshot cd.toCall (cd.toCall 4) (cd.toCall 36) (cd.toCall 68) (cd.toCall 100)))) :=
  (EVM.runs_of_stock (by decide +kernel) snapshot_stock cd own :)

/-- info: 'Arr.snapshot_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms snapshot_bytecode

theorem forkBuffer_stock (cd : Call) :
    Runs cd ForkBufferArtifact.code (.of (forkBuffer cd (cd 4) (cd 36) (cd 68))) :=
  forkBuffer.outcome cd ▸ ForkBufferArtifact.runs cd

theorem forkBuffer_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own ForkBufferArtifact.code (EVM.ended own (.of (forkBuffer cd.toCall (cd.toCall 4) (cd.toCall 36) (cd.toCall 68)))) :=
  (EVM.runs_of_stock (by decide +kernel) forkBuffer_stock cd own :)

/-- info: 'Arr.forkBuffer_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms forkBuffer_bytecode

theorem sized_stock (cd : Call) :
    Runs cd SizedArtifact.code (.of (sized cd (cd 4) (cd 36))) :=
  sized.outcome cd ▸ SizedArtifact.runs cd

theorem sized_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own SizedArtifact.code (EVM.ended own (.of (sized cd.toCall (cd.toCall 4) (cd.toCall 36)))) :=
  (EVM.runs_of_stock (by decide +kernel) sized_stock cd own :)

/-- info: 'Arr.sized_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sized_bytecode

theorem compact_stock (cd : Call) :
    Runs cd CompactArtifact.code (.of (compact cd (cd 4))) :=
  compact.outcome cd ▸ CompactArtifact.runs cd

theorem compact_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own CompactArtifact.code (EVM.ended own (.of (compact cd.toCall (cd.toCall 4)))) :=
  (EVM.runs_of_stock (by decide +kernel) compact_stock cd own :)

/-- info: 'Arr.compact_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms compact_bytecode

end Arr
