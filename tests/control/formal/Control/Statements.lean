/-
STATEMENTS for the kernels with control flow. They are tests: each was
written to take a rule of the checker or a path of the optimizer, and none
is meant to be used.

What to read: the kernels written with `Build` (`Control/GoldRounds.lean`,
whose modulus is another: `modulo` in `Build.lean` names it, and
`Control/Calls.lean`, whose kernels call functions), and in the compiler's
`formal/Tarn`, `IR.lean` and `Lang.lean` (what a kernel means) and `Machine.lean` (what the
opcodes do, and what `Runs` and `ended` say). The checker, its soundness proof and the
generated artifact files need no review: Lean's kernel checks them.

`roundsPlain_bytecode`, `twoPowersPlain_bytecode`, `twoWaysPlain_bytecode`,
`skipWayPlain_bytecode`, `landThen_bytecode`, `landIn_bytecode`,
`landWays_bytecode`, `pickPair_bytecode`, `pickApart_bytecode`,
`blendTwice_bytecode`, `lateSum_bytecode`, `lateSumCalled_bytecode`,
`askTwice_bytecode`, `sideAsk_bytecode`, `pickWord_bytecode` and
`bitPairs_bytecode` state
ordinary Lean functions. To read them takes the functions (`Control/Plain.lean`, with the constants of
`Control/Rounds.lean`), what they are written with
(`formal/Tarn/Plain.lean`: the arithmetic, `iterate`, `entryAt` and
`keccakOf`; and `P`, `maskFor`, `Outcome` and `Chain` in `Lang.lean`), and
`Machine.lean` with `Call` and `W`: nothing of the kernel language, and no
loop of it.

`Machine.lean` reads with `Tx/Tree.lean`. Each `_stock` theorem is what the
checker proves, on the machine of `Evm.lean`: a step of the proof, and
nothing to review.
-/
import Tarn.Proof.Machine
import Control.Rounds
import Control.GoldRounds
import Control.GoldRoundsArtifact
import Control.Plain
import Control.RoundsPlainArtifact
import Control.Calls
import Control.TowerArtifact
import Control.TwoPowersPlainArtifact
import Control.TwoPicksArtifact
import Control.TwoWaysPlainArtifact
import Control.SkipWayPlainArtifact
import Control.HashRoundsArtifact
import Control.TwoHashesArtifact
import Control.LandThenArtifact
import Control.LandInArtifact
import Control.LandWaysArtifact
import Control.PickPairArtifact
import Control.PickApartArtifact
import Control.BlendTwiceArtifact
import Control.LateSumArtifact
import Control.LateSumCalledArtifact
import Control.AskTwiceArtifact
import Control.SideAskArtifact
import Control.PickWordArtifact
import Control.BitPairsArtifact

open Tarn
open Tx (TxCall Own)

namespace Control

/-! The modulus of each kernel here is `P`, the BN254 scalar field's order:
    the one a kernel has when it names none (`Compiled` in `IR.lean`). -/

example : roundsPlain.kernel.modulus = P := rfl

/-- The modulus of `goldRounds` is the Goldilocks prime, named with `modulo`. -/
example : (compile goldRounds).modulus = goldilocks := rfl

/-- The bytes compiled from `goldRounds`: its code, then its table of constants. -/
def goldRoundsCode : List Nat := GoldRoundsArtifact.code

theorem goldRounds_stock (cd : Call) :
    Runs cd goldRoundsCode (outcome goldRounds cd) :=
  GoldRoundsArtifact.runs cd

/-- On every calldata the code does what `goldRounds` says, modulo the
    Goldilocks prime: it reverts where the number of turns is 9 or more, and
    otherwise returns the state after that many turns, each reading its
    constant from the table. -/
theorem goldRounds_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own goldRoundsCode (EVM.ended own (outcome goldRounds cd.toCall)) :=
  (EVM.runs_of_stock (by decide +kernel) goldRounds_stock cd own :)

/-- info: 'Control.goldRounds_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms goldRounds_bytecode

/-- The bytes compiled from `roundsPlain`: its code, then its table of
    constants. The kernel `rounds` of `Control/Rounds.lean`, written with
    `Build`, is laid out to the same bytes, which each check compares; of
    that kernel nothing is proved. -/
def roundsPlainCode : List Nat := RoundsPlainArtifact.code

theorem roundsPlain_stock (cd : Call) :
    Runs cd roundsPlainCode (roundsPlain (cd 4) (cd 36)) := by
  have h : Runs cd roundsPlainCode (roundsPlain.kernel.outcome cd) := RoundsPlainArtifact.runs cd
  rwa [roundsPlain.outcome] at h

/-- On every calldata the code does what `roundsPlain` of the two argument
    words is: a revert from 17 turns on, and else the state after them. -/
theorem roundsPlain_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own roundsPlainCode (EVM.ended own (roundsPlain (cd.toCall 4) (cd.toCall 36))) :=
  (EVM.runs_of_stock (by decide +kernel) roundsPlain_stock cd own :)

/-- info: 'Control.roundsPlain_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms roundsPlain_bytecode

/-! Kernels with functions (`Control/Calls.lean`). What a `call` node means
    is `applied` in `IR.lean`: the function's body, its parameters the
    arguments. -/

example : (compile tower).modulus = P := rfl

/-- The bytes compiled from `tower`: a loop whose turn calls a function,
    which calls twice the function that holds a loop. -/
def towerCode : List Nat := TowerArtifact.code

theorem tower_stock (cd : Call) :
    Returns cd towerCode (denote tower cd) :=
  TowerArtifact.returns cd

/-- On every calldata, whatever the two counts, the code returns what
    `tower` denotes. -/
theorem tower_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own towerCode (EVM.ended own (.returns (denote tower cd.toCall))) :=
  (EVM.runs_of_stock (by decide +kernel) tower_stock cd own :)

/-- info: 'Control.tower_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms tower_bytecode

/-! `TowerArtifact.fn1_returns` is the code of `power` alone, inside those
    bytes: entered with its two
    arguments and a return address on the stack, over anything, it comes to
    that address with its result in their place. The result is that of the
    body of the kernel of words the code was laid out from;
    `TowerArtifact.fnRel1` says that body's results are the source's
    function's, on arguments that are related. -/

/-- info: 'Control.TowerArtifact.fn1_returns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TowerArtifact.fn1_returns

/-! A plain function that calls one (`Control/Plain.lean`): `powerOf` is
    marked `@[internal]`, and the reader keeps it a function of the kernel. What is stated is the function as written. The bytes
    were laid out from one of two kernels, with that function called or
    with it written out where it is called, whichever the optimizer
    found cheaper; each kernel has its own theorem that it is the function,
    and the artifact file states the code by the one that is its kernel's
    (`function`), so that nothing here names the form. -/

/-- The bytes compiled from `twoPowersPlain`. -/
def twoPowersPlainCode : List Nat := TwoPowersPlainArtifact.code

theorem twoPowersPlain_stock (cd : Call) :
    Returns cd twoPowersPlainCode [twoPowersPlain (cd 4) (cd 36)] :=
  TwoPowersPlainArtifact.function cd

/-- On every calldata the code returns `twoPowersPlain` of the two argument words. -/
theorem twoPowersPlain_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own twoPowersPlainCode (EVM.ended own (.returns [twoPowersPlain (cd.toCall 4) (cd.toCall 36)])) :=
  (EVM.runs_of_stock (by decide +kernel) twoPowersPlain_stock cd own :)

/-- info: 'Control.twoPowersPlain_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms twoPowersPlain_bytecode

/-! A function that branches, called twice (`twoPicks`). -/

example : (compile twoPicks).modulus = P := rfl

/-- The bytes compiled from `twoPicks`. -/
def twoPicksCode : List Nat := TwoPicksArtifact.code

theorem twoPicks_stock (cd : Call) :
    Returns cd twoPicksCode (denote twoPicks cd) :=
  TwoPicksArtifact.returns cd

/-- On every calldata the code returns what `twoPicks` denotes, whichever
    side each call of the function takes. -/
theorem twoPicks_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own twoPicksCode (EVM.ended own (.returns (denote twoPicks cd.toCall))) :=
  (EVM.runs_of_stock (by decide +kernel) twoPicks_stock cd own :)

/-- info: 'Control.twoPicks_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms twoPicks_bytecode

/-! A function with a chain of tests of one word, called twice
    (`twoWaysPlain`, with `wayOf`): the code takes the tests as one jump
    by a table. A plain function of words: no modulus is read. -/

/-- The bytes compiled from `twoWaysPlain`. -/
def twoWaysPlainCode : List Nat := TwoWaysPlainArtifact.code

theorem twoWaysPlain_stock (cd : Call) :
    Returns cd twoWaysPlainCode [twoWaysPlain (cd 4) (cd 36) (cd 68)] := by
  have h : Returns cd twoWaysPlainCode (twoWaysPlain.kernel.denote cd) := TwoWaysPlainArtifact.returns cd
  rwa [twoWaysPlain.denote] at h

/-- On every calldata the code returns `twoWaysPlain` of the three argument words. -/
theorem twoWaysPlain_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own twoWaysPlainCode (EVM.ended own (.returns [twoWaysPlain (cd.toCall 4) (cd.toCall 36) (cd.toCall 68)])) :=
  (EVM.runs_of_stock (by decide +kernel) twoWaysPlain_stock cd own :)

/-- info: 'Control.twoWaysPlain_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms twoWaysPlain_bytecode

/-! A chain of tests of one word in the kernel's own code, whose side for 0
    computes nothing (`skipWayPlain`): the table's byte for 0 leads to
    where the sides meet, and the word tested may be any word. A plain
    function of words: no modulus is read. -/

/-- The bytes compiled from `skipWayPlain`. -/
def skipWayPlainCode : List Nat := SkipWayPlainArtifact.code

theorem skipWayPlain_stock (cd : Call) :
    Returns cd skipWayPlainCode [skipWayPlain (cd 4) (cd 36)] := by
  have h : Returns cd skipWayPlainCode (skipWayPlain.kernel.denote cd) := SkipWayPlainArtifact.returns cd
  rwa [skipWayPlain.denote] at h

/-- On every calldata the code returns `skipWayPlain` of the two argument words. -/
theorem skipWayPlain_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own skipWayPlainCode (EVM.ended own (.returns [skipWayPlain (cd.toCall 4) (cd.toCall 36)])) :=
  (EVM.runs_of_stock (by decide +kernel) skipWayPlain_stock cd own :)

/-- info: 'Control.skipWayPlain_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms skipWayPlain_bytecode

/-! Functions that write memory. `hashRounds` is a loop that reads a table
    and, in each turn, calls a function that hashes two words: the table
    is still in memory after each call. In `twoHashes` the kernel's own hash
    and the function's take their words from the same memory. Both
    theorems hold for every hash function: `Chain` in `Lang.lean`. -/

example : (compile hashRounds).modulus = P := rfl
example : (compile twoHashes).modulus = P := rfl

/-- The bytes compiled from `hashRounds`. -/
def hashRoundsCode : List Nat := HashRoundsArtifact.code

theorem hashRounds_stock (cd : Call) :
    Runs cd hashRoundsCode (outcome hashRounds cd) :=
  HashRoundsArtifact.runs cd

/-- On every calldata the code does what `hashRounds` says: it reverts
    where the count is 17 or more, and else returns the word after that
    many turns. -/
theorem hashRounds_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own hashRoundsCode (EVM.ended own (outcome hashRounds cd.toCall)) :=
  (EVM.runs_of_stock (by decide +kernel) hashRounds_stock cd own :)

/-- info: 'Control.hashRounds_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms hashRounds_bytecode

/-- The bytes compiled from `twoHashes`. -/
def twoHashesCode : List Nat := TwoHashesArtifact.code

theorem twoHashes_stock (cd : Call) :
    Returns cd twoHashesCode (denote twoHashes cd) :=
  TwoHashesArtifact.returns cd

/-- On every calldata the code returns what `twoHashes` denotes. -/
theorem twoHashes_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own twoHashesCode (EVM.ended own (.returns (denote twoHashes cd.toCall))) :=
  (EVM.runs_of_stock (by decide +kernel) twoHashes_stock cd own :)

/-- info: 'Control.twoHashes_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms twoHashes_bytecode

/-! `TwoHashesArtifact.fn0_returns` says what the function's code leaves of
    memory too: every byte outside `TwoHashesArtifact.region0`, the 64 bytes
    it stores its two words in, is as the caller had it. -/

/-- info: 'Control.TwoHashesArtifact.fn0_returns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TwoHashesArtifact.fn0_returns

/-! Functions that write their results where a hash takes them
    (`Control/Plain.lean`: `landThen`, and `landIn` with `landed`, each
    with `bothOf`). Where the results lie in memory is the optimizer's
    choice and is in no statement: the functions return values. In
    `landThen` the hash has a part after the results, stored after the last
    call; in `landIn` the calls that write are made by a function's code.
    Plain functions of words: no modulus is read. Both theorems hold for
    every hash function. -/

/-- The bytes compiled from `landThen`. -/
def landThenCode : List Nat := LandThenArtifact.code

theorem landThen_stock (cd : Call) :
    Returns cd landThenCode [landThen cd (cd 4) (cd 36) (cd 68)] := by
  have h : Returns cd landThenCode (landThen.kernel.denote cd) := LandThenArtifact.returns cd
  rwa [landThen.denote] at h

/-- On every call the code returns `landThen` of the call and its three
    argument words. -/
theorem landThen_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own landThenCode (EVM.ended own (.returns [landThen cd.toCall (cd.toCall 4) (cd.toCall 36) (cd.toCall 68)])) :=
  (EVM.runs_of_stock (by decide +kernel) landThen_stock cd own :)

/-- info: 'Control.landThen_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms landThen_bytecode

/-- The bytes compiled from `landIn`. -/
def landInCode : List Nat := LandInArtifact.code

theorem landIn_stock (cd : Call) :
    Returns cd landInCode [landIn cd (cd 4) (cd 36) (cd 68)] := by
  have h : Returns cd landInCode (landIn.kernel.denote cd) := LandInArtifact.returns cd
  rwa [landIn.denote] at h

/-- On every call the code returns `landIn` of the call and its three
    argument words. -/
theorem landIn_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own landInCode (EVM.ended own (.returns [landIn cd.toCall (cd.toCall 4) (cd.toCall 36) (cd.toCall 68)])) :=
  (EVM.runs_of_stock (by decide +kernel) landIn_stock cd own :)

/-- info: 'Control.landIn_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms landIn_bytecode

/-! `LandInArtifact.fn1_returns` is the code of `landed` alone: it comes
    back with its result, and with memory as the caller had it outside
    `LandInArtifact.region1`, which holds where `bothOf` wrote at the
    addresses `landed` gave it. -/

/-- info: 'Control.LandInArtifact.fn1_returns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LandInArtifact.fn1_returns

/-! A function that writes its results where a hash takes them and holds
    a chain of tests of a count under a mask (`Control/Plain.lean`:
    `landWays` with `twoMixed`). That its code takes the chain as one jump
    by a table, and where the results lie, is in no statement. A plain
    function of words: no modulus is read. The theorem holds for every
    hash function. -/

/-- The bytes compiled from `landWays`. -/
noncomputable def landWaysCode : List Nat := LandWaysArtifact.code

theorem landWays_stock (cd : Call) :
    Returns cd landWaysCode [landWays cd (cd 4) (cd 36) (cd 68)] := by
  have h : Returns cd landWaysCode (landWays.kernel.denote cd) := LandWaysArtifact.returns cd
  rwa [landWays.denote] at h

/-- On every call the code returns `landWays` of the call and its three
    argument words. -/
theorem landWays_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own landWaysCode (EVM.ended own (.returns [landWays cd.toCall (cd.toCall 4) (cd.toCall 36) (cd.toCall 68)])) :=
  (EVM.runs_of_stock (by decide +kernel) landWays_stock cd own :)

/-- info: 'Control.landWays_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms landWays_bytecode

/-! A value and a condition one test chooses, a call on a side
    (`Control/Plain.lean`: `pickPair` with `eitherOf` and `quotientOf`),
    in a function and in the kernel's own code. That the code makes each
    call before the two branches that read its results, whichever side
    is then taken, is in no statement. A plain function of words: no
    modulus is read. -/

/-- The bytes compiled from `pickPair`. -/
def pickPairCode : List Nat := PickPairArtifact.code

theorem pickPair_stock (cd : Call) :
    Runs cd pickPairCode (pickPair (cd 4) (cd 36) (cd 68)) := by
  have h : Runs cd pickPairCode (pickPair.kernel.outcome cd) := PickPairArtifact.runs cd
  rwa [pickPair.outcome] at h

/-- On every call the code does what `pickPair` of the three argument
    words says: it returns its word, or reverts with no data. -/
theorem pickPair_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own pickPairCode (EVM.ended own (pickPair (cd.toCall 4) (cd.toCall 36) (cd.toCall 68))) :=
  (EVM.runs_of_stock (by decide +kernel) pickPair_stock cd own :)

/-- info: 'Control.pickPair_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pickPair_bytecode

/-! Three choices of one test, one of them between results of calls made
    outside its sides (`Control/Plain.lean`: `pickApart` with
    `quotientOf`). That the code has one branch for the other two and
    one for this is in no statement. A plain function of words: no
    modulus is read. -/

/-- The bytes compiled from `pickApart`. -/
def pickApartCode : List Nat := PickApartArtifact.code

theorem pickApart_stock (cd : Call) :
    Returns cd pickApartCode (pickApart (cd 4) (cd 36) (cd 68)) := by
  have h : Returns cd pickApartCode (pickApart.kernel.denote cd) := PickApartArtifact.returns cd
  rwa [pickApart.denote] at h

/-- On every call the code returns the four words of `pickApart` of the
    three argument words. -/
theorem pickApart_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own pickApartCode (EVM.ended own (.returns (pickApart (cd.toCall 4) (cd.toCall 36) (cd.toCall 68)))) :=
  (EVM.runs_of_stock (by decide +kernel) pickApart_stock cd own :)

/-- info: 'Control.pickApart_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pickApart_bytecode

/-! A function the optimizer lays out as a second graph computes it
    (`Control/Plain.lean`: `blendTwice` with `blend`; the graph is of
    `blendHint`). The statement is of `blendTwice` as written: nothing
    of the second graph is read, and that the code computes `blend` the
    other way is in no statement. The modulus is `P`. -/

/-- The bytes compiled from `blendTwice`. -/
def blendTwiceCode : List Nat := BlendTwiceArtifact.code

theorem blendTwice_stock (cd : Call) :
    Returns cd blendTwiceCode [blendTwice (cd 4) (cd 36)] := by
  have h : Returns cd blendTwiceCode (blendTwice.kernel.denote cd) := BlendTwiceArtifact.returns cd
  rwa [blendTwice.denote] at h

/-- On every call the code returns `blendTwice` of the two argument
    words. -/
theorem blendTwice_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own blendTwiceCode (EVM.ended own (.returns [blendTwice (cd.toCall 4) (cd.toCall 36)])) :=
  (EVM.runs_of_stock (by decide +kernel) blendTwice_stock cd own :)

/-- info: 'Control.blendTwice_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms blendTwice_bytecode

/-! A function whose values are each read once, long after they are made
    (`Control/Plain.lean`: `lateSum`, with `twoOf`), laid out with each
    operation where the first that reads it needs it. Two codes, both
    stated of `lateSum` as written: the first from whichever of the two
    kernels the optimizer found cheaper, as `twoPowersPlain`'s, the
    second from the kernel that calls `twoOf`. In what order a code
    computes is in no statement. A plain function of words: no modulus. -/

/-- The bytes compiled from `lateSum`, in the form the optimizer kept. -/
def lateSumCode : List Nat := LateSumArtifact.code

theorem lateSum_stock (cd : Call) :
    Returns cd lateSumCode [lateSum (cd 4)] :=
  LateSumArtifact.function cd

/-- On every call the code returns `lateSum` of the argument word. -/
theorem lateSum_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own lateSumCode (EVM.ended own (.returns [lateSum (cd.toCall 4)])) :=
  (EVM.runs_of_stock (by decide +kernel) lateSum_stock cd own :)

/-- info: 'Control.lateSum_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms lateSum_bytecode

/-- The bytes compiled from `lateSum` with `twoOf` called. -/
def lateSumCalledCode : List Nat := LateSumCalledArtifact.code

theorem lateSumCalled_stock (cd : Call) :
    Returns cd lateSumCalledCode [lateSum (cd 4)] :=
  LateSumCalledArtifact.function cd

/-- On every call that code too returns `lateSum` of the argument word. -/
theorem lateSumCalled_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own lateSumCalledCode (EVM.ended own (.returns [lateSum (cd.toCall 4)])) :=
  (EVM.runs_of_stock (by decide +kernel) lateSumCalled_stock cd own :)

/-- info: 'Control.lateSumCalled_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms lateSumCalled_bytecode

/-! One condition required twice (`Control/Plain.lean`: `askTwice`, with
    `checkedDiv`, a helper that requires and is given what follows it).
    The helper is no function of the kernel: the theorem states
    `askTwice` as written, the helper in it. That the code tests the
    divisor twice is in no statement. A plain function of words: no
    modulus is read. -/

/-- The bytes compiled from `askTwice`. -/
def askTwiceCode : List Nat := AskTwiceArtifact.code

theorem askTwice_stock (cd : Call) :
    Runs cd askTwiceCode (askTwice (cd 4) (cd 36)) := by
  have h : Runs cd askTwiceCode (askTwice.kernel.outcome cd) := AskTwiceArtifact.runs cd
  rwa [askTwice.outcome] at h

/-- On every call the code does what `askTwice` of the two argument
    words says: it returns its word, or reverts with no data. -/
theorem askTwice_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own askTwiceCode (EVM.ended own (askTwice (cd.toCall 4) (cd.toCall 36))) :=
  (EVM.runs_of_stock (by decide +kernel) askTwice_stock cd own :)

/-- info: 'Control.askTwice_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms askTwice_bytecode

/-! A choice between outcomes (`Control/Plain.lean`: `sideAsk`, with
    `checkedDiv`): an `if` between two ways to end, each with a
    requirement of its own. The theorem states `sideAsk` as written, its
    `if` in it. That the kernel asks a side's requirement as a choice of
    the condition and 1 is the reader's, tied to the function by Lean's
    kernel, and is in no statement. A plain function of words: no modulus
    is read. -/

/-- The bytes compiled from `sideAsk`. -/
def sideAskCode : List Nat := SideAskArtifact.code

theorem sideAsk_stock (cd : Call) :
    Runs cd sideAskCode (sideAsk (cd 4) (cd 36)) := by
  have h : Runs cd sideAskCode (sideAsk.kernel.outcome cd) := SideAskArtifact.runs cd
  rwa [sideAsk.outcome] at h

/-- On every call the code does what `sideAsk` of the two argument words
    says: it returns its word, or reverts with no data or with the error. -/
theorem sideAsk_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own sideAskCode (EVM.ended own (sideAsk (cd.toCall 4) (cd.toCall 36))) :=
  (EVM.runs_of_stock (by decide +kernel) sideAsk_stock cd own :)

/-- info: 'Control.sideAsk_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sideAsk_bytecode

/-! A branch on a word of the call as it is (`Control/Plain.lean`:
    `pickWord`): the test of the choice is the first argument, which
    nothing reads before the branch. A plain function of words: no
    modulus is read. -/

/-- The bytes compiled from `pickWord`. -/
def pickWordCode : List Nat := PickWordArtifact.code

theorem pickWord_stock (cd : Call) :
    Returns cd pickWordCode [pickWord (cd 4) (cd 36) (cd 68)] := by
  have h : Returns cd pickWordCode (pickWord.kernel.denote cd) := PickWordArtifact.returns cd
  rwa [pickWord.denote] at h

/-- On every call the code returns `pickWord` of the three argument
    words. -/
theorem pickWord_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own pickWordCode (EVM.ended own (.returns [pickWord (cd.toCall 4) (cd.toCall 36) (cd.toCall 68)])) :=
  (EVM.runs_of_stock (by decide +kernel) pickWord_stock cd own :)

/-- info: 'Control.pickWord_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pickWord_bytecode

/-! Eighteen tests that each choose two values (`Control/Plain.lean`:
    `bitPairs`). The code has one branch for a test; that it was kept
    over the code with two is the optimizer's, and is in no statement. A
    plain function of words: no modulus is read. -/

/-- The bytes compiled from `bitPairs`. -/
def bitPairsCode : List Nat := BitPairsArtifact.code

theorem bitPairs_stock (cd : Call) :
    Returns cd bitPairsCode (bitPairs (cd 4)) := by
  have h : Returns cd bitPairsCode (bitPairs.kernel.denote cd) := BitPairsArtifact.returns cd
  rwa [bitPairs.denote] at h

/-- On every call the code returns the two words of `bitPairs` of the
    argument word. -/
theorem bitPairs_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own bitPairsCode (EVM.ended own (.returns (bitPairs (cd.toCall 4)))) :=
  (EVM.runs_of_stock (by decide +kernel) bitPairs_stock cd own :)

/-- info: 'Control.bitPairs_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms bitPairs_bytecode

end Control
