/-
STATEMENTS for kernels that keep arrays.

What to read. Each theorem states a kernel written by hand in
`formal/Adder/Kernel.lean`'s language: the kernels (`Arr/Kernels.lean`:
`sortKernel`, `layerKernel`, `batchKernel`, `maxKernel`,
`sortReadKernel`, `maxReadKernel` and their bodies), what that language
means (`Kernel.lean`: `Compiled.outcome` with `den`, `aden`, `loopsOf`
and `applied`, an array a list of words,
`aget` 0 past its end and `aset` nothing there), and `Evm.lean` with
`Call`, `W`, `P` and `Outcome` from `Lang.lean`. This is not the trust
boundary of an example: the kernel language is read here, where a
theorem of `examples/` states `Lang.lean`'s or an ordinary function.

The checker (`Check.lean`, `Region.lean`, `ArrLoop.lean`,
`RefineArr.lean`), its soundness proof and the generated artifact files
need no review: Lean's kernel checks them. Nor does the copy of each
kernel the optimizer lowered (`artifacts/<name>.low`): the code is
checked against it, it against the kernel, and the theorem names the
kernel alone.

What these do not say. That a kernel is the function written beside it
(`sortUnique`, `layer`, `batchInv`, `runMax`): the two are compared on
sample calls (`#guard agree`), and no theorem states it. That a kernel is
the Solidity under `baseline/`: `make diff` runs both on 5,000 calls laid
out as the ABI lays them out, and a call that is not so laid out is not
compared. The hash is a parameter (`Chain`): nothing here is about
Keccak-256. The model has no gas, and its memory is as large as an
address: that the code's regions fit a real call's memory is not said.
-/
import Adder.Sound
import Arr.Kernels
import Arr.SortArtifact
import Arr.LayerArtifact
import Arr.BatchArtifact
import Arr.MaxArtifact
import Arr.SortReadArtifact
import Arr.MaxReadArtifact

open Adder

namespace Arr

/-! The modulus is the default `P`; the kernels compute on words alone. -/
example : sortUniqueK.modulus = P := rfl
example : layerK.modulus = P := rfl
example : batchInvK.modulus = P := rfl
example : runMaxK.modulus = P := rfl
example : sortReadK.modulus = P := rfl
example : runMaxReadK.modulus = P := rfl

/-- The bytes compiled from `sortUniqueK`. -/
def sortUniqueCode : List Nat := SortArtifact.code

/-- On every call the code does what the kernel says: it reverts with no
    data where the array's length or the count of its distinct words is
    2^32 or more, and else returns that count and the hash of the sorted
    distinct words. -/
theorem sortUnique_bytecode (cd : Call) : Runs cd sortUniqueCode (sortUniqueK.outcome cd) :=
  SortArtifact.runs cd

/-- info: 'Arr.sortUnique_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sortUnique_bytecode

/-- The bytes compiled from `layerK`. -/
def layerCode : List Nat := LayerArtifact.code

/-- On every call the code does what the kernel says: the hash of each two
    words kept in a second array, and the hash of that array. -/
theorem layer_bytecode (cd : Call) : Runs cd layerCode (layerK.outcome cd) :=
  LayerArtifact.runs cd

/-- info: 'Arr.layer_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms layer_bytecode

/-- The bytes compiled from `batchInvK`. -/
def batchInvCode : List Nat := BatchArtifact.code

/-- On every call the code does what the kernel says: the products kept,
    one power in a function, and the hash of what the way back leaves. -/
theorem batchInv_bytecode (cd : Call) : Runs cd batchInvCode (batchInvK.outcome cd) :=
  BatchArtifact.runs cd

/-- info: 'Arr.batchInv_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms batchInv_bytecode

/-- The bytes compiled from `runMaxK`. -/
def runMaxCode : List Nat := MaxArtifact.code

/-- On every call the code does what the kernel says: a loop that stops at
    the first zero, a store under a choice in its turn. -/
theorem runMax_bytecode (cd : Call) : Runs cd runMaxCode (runMaxK.outcome cd) :=
  MaxArtifact.runs cd

/-- info: 'Arr.runMax_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms runMax_bytecode

/-- The bytes compiled from `sortReadK`. -/
def sortReadCode : List Nat := SortReadArtifact.code

/-- On every call the code does what the kernel says, the sorted array
    read after the loop that counts by the name it had before it. -/
theorem sortRead_bytecode (cd : Call) : Runs cd sortReadCode (sortReadK.outcome cd) :=
  SortReadArtifact.runs cd

/-- info: 'Arr.sortRead_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sortRead_bytecode

/-- The bytes compiled from `runMaxReadK`. -/
def runMaxReadCode : List Nat := MaxReadArtifact.code

/-- On every call the code does what the kernel says: an entry named
    three times in a turn, and a choice of arrays over a choice. -/
theorem runMaxRead_bytecode (cd : Call) : Runs cd runMaxReadCode (runMaxReadK.outcome cd) :=
  MaxReadArtifact.runs cd

/-- info: 'Arr.runMaxRead_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms runMaxRead_bytecode

end Arr
