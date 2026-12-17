/-
STATEMENTS for functions that keep arrays.

What to read. Each theorem states an ordinary Lean function that returns
`May (List Nat)`: the functions (`Arr/Functions.lean`: `sortUnique` with
`shift`, `layer`, `batchInv` with `powP`, `runMax`, `packRuns`, `window`, and `Arr/Rom.lean` for `tariff` and
`score`, `Arr/Nested.lean` for `distribute`, `scanRows` and `twoPass`, and `Arr/Slices.lean`
for `digest` and `tagged`, `Arr/Workspace.lean` for `filterPair` and `oddTotals`,
`Arr/Scoped.lean` for `scaled` and `buckets`, and `Arr/Precompiles.lean`
for `power` and `sha`), what they are
written with (`formal/Adder/Plain.lean`: `May`, which is
`Except (List Nat)`, and `Outcome.of`, which reads a value returned as
the words returned and the bytes raised as the bytes of the revert; the
arithmetic on words, `keccak`, `keccakBytes` and `arrBytes`, the bytes a
hash takes of an array), Lean's own `do`, `if`, `throw`,
`for ... in [0:n]` with `let mut` and `break`, and its `Array Nat` with
`Array.replicate`, `a[i]!`, `a.set! i v` and `a.size`, and `Evm.lean`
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
-/
import Adder.Proof.Sound
import Arr.Functions
import Arr.Rom
import Arr.SortArtifact
import Arr.LayerArtifact
import Arr.BatchArtifact
import Arr.MaxArtifact
import Arr.PackArtifact
import Arr.WindowArtifact
import Arr.TariffArtifact
import Arr.ScoreArtifact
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

open Adder

namespace Arr

/-! The modulus is the default `P`; the functions compute on words alone. -/
example : sortUnique.kernel.modulus = P := rfl
example : layer.kernel.modulus = P := rfl
example : batchInv.kernel.modulus = P := rfl
example : runMax.kernel.modulus = P := rfl
example : packRuns.kernel.modulus = P := rfl

/-- The bytes compiled from `sortUnique`. -/
noncomputable def sortUniqueCode : List Nat := SortArtifact.code

/-- On every call the code does what `sortUnique` says of the words at 4
    and 36: it reverts with no data where the array's length or the count
    of its distinct words is 2^32 or more, and else returns that count
    and the hash of the sorted distinct words. -/
theorem sortUnique_bytecode (cd : Call) : Runs cd sortUniqueCode (.of (sortUnique cd (cd 4) (cd 36))) :=
  sortUnique.outcome cd ▸ SortArtifact.runs cd

/-- info: 'Arr.sortUnique_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sortUnique_bytecode

/-- The bytes compiled from `layer`. -/
noncomputable def layerCode : List Nat := LayerArtifact.code

/-- On every call the code does what `layer` says: the hash of each two
    words kept in a second array, and the hash of that array. -/
theorem layer_bytecode (cd : Call) : Runs cd layerCode (.of (layer cd (cd 4) (cd 36))) :=
  layer.outcome cd ▸ LayerArtifact.runs cd

/-- info: 'Arr.layer_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms layer_bytecode

/-- The bytes compiled from `batchInv`. -/
noncomputable def batchInvCode : List Nat := BatchArtifact.code

/-- On every call the code does what `batchInv` says: the products kept,
    one power in a function, and the hash of what the way back leaves. -/
theorem batchInv_bytecode (cd : Call) : Runs cd batchInvCode (.of (batchInv cd (cd 4) (cd 36))) :=
  batchInv.outcome cd ▸ BatchArtifact.runs cd

/-- info: 'Arr.batchInv_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms batchInv_bytecode

/-- The bytes compiled from `runMax`. -/
noncomputable def runMaxCode : List Nat := MaxArtifact.code

/-- On every call the code does what `runMax` says: a loop that stops at
    the first zero, a store under a choice in its turn. -/
theorem runMax_bytecode (cd : Call) : Runs cd runMaxCode (.of (runMax cd (cd 4) (cd 36))) :=
  runMax.outcome cd ▸ MaxArtifact.runs cd

/-- info: 'Arr.runMax_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms runMax_bytecode

/-- The bytes compiled from `packRuns`. -/
noncomputable def packRunsCode : List Nat := PackArtifact.code

/-- On every call the code packs equal neighbours and reverts on an
    unpaired zero, including one in the last slot. -/
theorem packRuns_bytecode (cd : Call) : Runs cd packRunsCode (.of (packRuns cd (cd 4) (cd 36))) :=
  packRuns.outcome cd ▸ PackArtifact.runs cd

/-- info: 'Arr.packRuns_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms packRuns_bytecode

theorem window_bytecode (cd : Call) : Runs cd WindowArtifact.code (.of (window cd)) :=
  window.outcome cd ▸ WindowArtifact.runs cd

/-- info: 'Arr.window_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms window_bytecode

theorem tariff_bytecode (cd : Call) : Runs cd TariffArtifact.code (.of (tariff (cd 4))) :=
  tariff.outcome cd ▸ TariffArtifact.runs cd

/-- info: 'Arr.tariff_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms tariff_bytecode

theorem score_bytecode (cd : Call) : Runs cd ScoreArtifact.code (.of (score (cd 4) (cd 36))) :=
  score.outcome cd ▸ ScoreArtifact.runs cd

/-- info: 'Arr.score_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms score_bytecode

theorem distribute_bytecode (cd : Call) : Runs cd DistributeArtifact.code (.of (distribute (cd 4) (cd 36))) :=
  distribute.outcome cd ▸ DistributeArtifact.runs cd

/-- info: 'Arr.distribute_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms distribute_bytecode

theorem scanRows_bytecode (cd : Call) : Runs cd ScanRowsArtifact.code (.of (scanRows (cd 4) (cd 36))) :=
  scanRows.outcome cd ▸ ScanRowsArtifact.runs cd

/-- info: 'Arr.scanRows_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms scanRows_bytecode

theorem twoPass_bytecode (cd : Call) : Runs cd TwoPassArtifact.code (.of (twoPass (cd 4))) :=
  twoPass.outcome cd ▸ TwoPassArtifact.runs cd

/-- info: 'Arr.twoPass_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms twoPass_bytecode

theorem digest_bytecode (cd : Call) :
    Runs cd DigestArtifact.code (.of (digest cd (cd 4) (cd 36))) :=
  digest.outcome cd ▸ DigestArtifact.runs cd

/-- info: 'Arr.digest_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms digest_bytecode

theorem tagged_bytecode (cd : Call) :
    Runs cd TaggedArtifact.code (.of (tagged cd (cd 4) (cd 36) (cd 68))) :=
  tagged.outcome cd ▸ TaggedArtifact.runs cd

/-- info: 'Arr.tagged_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms tagged_bytecode

theorem filterPair_bytecode (cd : Call) :
    Runs cd FilterPairArtifact.code (.of (filterPair cd (cd 4))) :=
  filterPair.outcome cd ▸ FilterPairArtifact.runs cd

/-- info: 'Arr.filterPair_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms filterPair_bytecode

theorem oddTotals_bytecode (cd : Call) :
    Runs cd OddTotalsArtifact.code (.of (oddTotals cd)) :=
  oddTotals.outcome cd ▸ OddTotalsArtifact.runs cd

/-- info: 'Arr.oddTotals_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms oddTotals_bytecode

theorem scaled_bytecode (cd : Call) :
    Runs cd ScaledArtifact.code (.of (scaled cd (cd 4))) :=
  scaled.outcome cd ▸ ScaledArtifact.runs cd

/-- info: 'Arr.scaled_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms scaled_bytecode

theorem buckets_bytecode (cd : Call) :
    Runs cd BucketsArtifact.code (.of (buckets cd (cd 4))) :=
  buckets.outcome cd ▸ BucketsArtifact.runs cd

/-- info: 'Arr.buckets_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms buckets_bytecode

theorem power_bytecode (cd : Call) :
    Runs cd PowerArtifact.code (.of (power cd (cd 4) (cd 36) (cd 68))) :=
  power.outcome cd ▸ PowerArtifact.runs cd

/-- info: 'Arr.power_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms power_bytecode

theorem sha_bytecode (cd : Call) :
    Runs cd ShaArtifact.code (.of (sha cd (cd 4) (cd 36))) :=
  sha.outcome cd ▸ ShaArtifact.runs cd

/-- info: 'Arr.sha_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sha_bytecode

theorem shrink_bytecode (cd : Call) :
    Runs cd ShrinkArtifact.code (.of (shrink cd (cd 4))) :=
  shrink.outcome cd ▸ ShrinkArtifact.runs cd

/-- info: 'Arr.shrink_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms shrink_bytecode

theorem snapshot_bytecode (cd : Call) :
    Runs cd SnapshotArtifact.code (.of (snapshot cd (cd 4) (cd 36) (cd 68) (cd 100))) :=
  snapshot.outcome cd ▸ SnapshotArtifact.runs cd

/-- info: 'Arr.snapshot_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms snapshot_bytecode

theorem forkBuffer_bytecode (cd : Call) :
    Runs cd ForkBufferArtifact.code (.of (forkBuffer cd (cd 4) (cd 36) (cd 68))) :=
  forkBuffer.outcome cd ▸ ForkBufferArtifact.runs cd

/-- info: 'Arr.forkBuffer_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms forkBuffer_bytecode

theorem compact_bytecode (cd : Call) :
    Runs cd CompactArtifact.code (.of (compact cd (cd 4))) :=
  compact.outcome cd ▸ CompactArtifact.runs cd

/-- info: 'Arr.compact_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms compact_bytecode

end Arr
