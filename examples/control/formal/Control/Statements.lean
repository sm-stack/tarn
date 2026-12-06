/-
STATEMENTS for the kernels with control flow.

What to read: the kernels (`Control/Pick.lean`, `Control/Pow.lean`,
`Control/Rounds.lean`, and `Control/GoldRounds.lean`, whose modulus is
another: `modulo` in `Build.lean` names it), and `Control/Calls.lean`, whose
kernels call functions, and in the compiler's
`formal/Adder`, `Lang.lean` (what a kernel means) and `Evm.lean` (what the
opcodes do, and what `Returns` says). The checker, its soundness proof and the
generated artifact files need no review: Lean's kernel checks them.

`powPlain_bytecode` and `roundsPlain_bytecode` state ordinary Lean
functions. To read them takes the functions (`Control/Plain.lean`, with the
constants of `Control/Rounds.lean`), what they are written with
(`formal/Adder/Plain.lean`: the arithmetic, `iterate` and `entryAt`; and
`P`, `maskFor` and `Outcome` in `Lang.lean`), and `Evm.lean` with
`Call` and `W`: nothing of the kernel language, and no loop of it.
-/
import Adder.Sound
import Control.Pick
import Control.PickArtifact
import Control.Pow
import Control.PowArtifact
import Control.Rounds
import Control.RoundsArtifact
import Control.GoldRounds
import Control.GoldRoundsArtifact
import Control.Plain
import Control.PowPlainArtifact
import Control.RoundsPlainArtifact
import Control.Calls
import Control.TwoPowersArtifact
import Control.TowerArtifact
import Control.TwoPowersPlainArtifact
import Control.TowerPlainArtifact
import Control.TwoPicksArtifact
import Control.TwoPicksPlainArtifact
import Control.TwoWaysPlainArtifact
import Control.SkipWayPlainArtifact
import Control.HashRoundsArtifact
import Control.TwoHashesArtifact

open Adder

namespace Control

/-! The modulus of each kernel here is `P`, the BN254 scalar field's order:
    the one a kernel has when it names none (`Compiled` in `Lang.lean`). -/

example : (compile pick).modulus = P := rfl
example : (compile pow).modulus = P := rfl
example : (compile rounds).modulus = P := rfl
example : (compile powPlain.kernel).modulus = P := rfl
example : (compile roundsPlain.kernel).modulus = P := rfl

/-- The bytes compiled from `pick`. -/
def pickCode : List Nat := PickArtifact.code

/-- On every calldata the code returns what `pick` denotes, whichever side it takes. -/
theorem pick_bytecode (cd : Call) : Returns cd pickCode (denote pick cd) :=
  PickArtifact.returns cd

/-- info: 'Control.pick_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pick_bytecode

/-- The bytes compiled from `pow`. -/
def powCode : List Nat := PowArtifact.code

/-- On every calldata, however many turns it asks for, the code returns what `pow` denotes. -/
theorem pow_bytecode (cd : Call) : Returns cd powCode (denote pow cd) :=
  PowArtifact.returns cd

/-- `pow(x, n)`: the code returns `x ^ n mod p`, where `x` and `n` are the two
    argument words. It loops `n` times, whatever `n` is. -/
theorem pow_spec (cd : Call) : Returns cd powCode [cd 4 ^ cd 36 % P] := by
  have h := pow_bytecode cd
  rw [denote_pow] at h
  exact h

/-- info: 'Control.pow_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pow_spec

/-- The bytes compiled from `rounds`: its code, then its table of constants. -/
def roundsCode : List Nat := RoundsArtifact.code

/-- On every calldata the code does what `rounds` says: it reverts where the
    number of turns is 17 or more, and otherwise returns the state after that
    many turns, each reading its constant from the table. -/
theorem rounds_bytecode (cd : Call) :
    Runs cd roundsCode (outcome rounds cd) :=
  RoundsArtifact.runs cd

/-- info: 'Control.rounds_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rounds_bytecode

/-- The modulus of `goldRounds` is the Goldilocks prime, named with `modulo`. -/
example : (compile goldRounds).modulus = goldilocks := rfl

/-- The bytes compiled from `goldRounds`: its code, then its table of constants. -/
def goldRoundsCode : List Nat := GoldRoundsArtifact.code

/-- On every calldata the code does what `goldRounds` says, modulo the
    Goldilocks prime: it reverts where the number of turns is 9 or more, and
    otherwise returns the state after that many turns, each reading its
    constant from the table. -/
theorem goldRounds_bytecode (cd : Call) :
    Runs cd goldRoundsCode (outcome goldRounds cd) :=
  GoldRoundsArtifact.runs cd

/-- info: 'Control.goldRounds_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms goldRounds_bytecode

/-- The bytes compiled from `powPlain`: those of `powCode`. -/
def powPlainCode : List Nat := PowPlainArtifact.code

/-- On every calldata, however many turns it asks for, the code returns
    `powPlain` of the two argument words: the function as it is written. -/
theorem powPlain_bytecode (cd : Call) :
    Returns cd powPlainCode [powPlain (cd 4) (cd 36)] :=
  PowPlainArtifact.function cd

/-- info: 'Control.powPlain_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms powPlain_bytecode

/-- The bytes compiled from `roundsPlain`: those of `roundsCode`. -/
def roundsPlainCode : List Nat := RoundsPlainArtifact.code

/-- On every calldata the code does what `roundsPlain` of the two argument
    words is: a revert from 17 turns on, and else the state after them. -/
theorem roundsPlain_bytecode (cd : Call) :
    Runs cd roundsPlainCode (roundsPlain (cd 4) (cd 36)) := by
  have h : Runs cd roundsPlainCode (outcome roundsPlain.kernel cd) := RoundsPlainArtifact.runs cd
  rwa [roundsPlain.outcome] at h

/-- info: 'Control.roundsPlain_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms roundsPlain_bytecode

/-! Kernels with functions (`Control/Calls.lean`). What a `call` node means
    is `applied` in `Lang.lean`: the function's body, its parameters the
    arguments. -/

example : (compile twoPowers).modulus = P := rfl
example : (compile tower).modulus = P := rfl

/-- The bytes compiled from `twoPowers`: the function `power`, which holds a
    loop, is laid out once and called twice. -/
def twoPowersCode : List Nat := TwoPowersArtifact.code

/-- On every calldata the code returns what `twoPowers` denotes. -/
theorem twoPowers_bytecode (cd : Call) : Returns cd twoPowersCode (denote twoPowers cd) :=
  TwoPowersArtifact.returns cd

/-- info: 'Control.twoPowers_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms twoPowers_bytecode

/-! `TwoPowersArtifact.fn1_returns` is the code of `power` alone, inside those
    bytes: entered with its two
    arguments and a return address on the stack, over anything, it comes to
    that address with its result in their place. The result is that of the
    body of the kernel of words the code was laid out from;
    `TwoPowersArtifact.fnRel1` says that body's results are the source's
    function's, on arguments that are related. -/

/-- info: 'Control.TwoPowersArtifact.fn1_returns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TwoPowersArtifact.fn1_returns

/-- The bytes compiled from `tower`: a loop whose turn calls a function,
    which calls twice the function that holds a loop. -/
def towerCode : List Nat := TowerArtifact.code

/-- On every calldata, whatever the two counts, the code returns what
    `tower` denotes. -/
theorem tower_bytecode (cd : Call) : Returns cd towerCode (denote tower cd) :=
  TowerArtifact.returns cd

/-- info: 'Control.tower_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms tower_bytecode

/-! The same two as plain functions (`Control/Plain.lean`): `powerOf` and
    `bothOf` are marked `@[plain_fn]`, and the reader keeps each a function
    of the kernel. What is stated is the function as written. The bytes
    were laid out from one of two kernels, with those functions called or
    with each written out where it is called, whichever the optimizer
    found cheaper; each kernel has its own theorem that it is the function,
    and the artifact file states the code by the one that is its kernel's
    (`function`), so that nothing here names the form. -/

/-- The bytes compiled from `twoPowersPlain`. -/
def twoPowersPlainCode : List Nat := TwoPowersPlainArtifact.code

/-- On every calldata the code returns `twoPowersPlain` of the two argument words. -/
theorem twoPowersPlain_bytecode (cd : Call) :
    Returns cd twoPowersPlainCode [twoPowersPlain (cd 4) (cd 36)] :=
  TwoPowersPlainArtifact.function cd

/-- info: 'Control.twoPowersPlain_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms twoPowersPlain_bytecode

/-- The bytes compiled from `towerPlain`: its one kernel calls `bothOf`,
    which calls `powerOf`, in every turn of its loop. -/
def towerPlainCode : List Nat := TowerPlainArtifact.code

/-- On every calldata, whatever the two counts, the code returns
    `towerPlain` of the three argument words. -/
theorem towerPlain_bytecode (cd : Call) :
    Returns cd towerPlainCode [towerPlain (cd 4) (cd 36) (cd 68)] := by
  have h : Returns cd towerPlainCode (denote towerPlain.kernel cd) := TowerPlainArtifact.returns cd
  rwa [towerPlain.denote] at h

/-- info: 'Control.towerPlain_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms towerPlain_bytecode

/-! A function that branches, called twice: with `Build` (`twoPicks`) and
    as a plain function (`twoPicksPlain`, whose `pickedOf` is marked
    `@[plain_fn]`). Both artifacts are the kernel with the function called. -/

example : (compile twoPicks).modulus = P := rfl

/-- The bytes compiled from `twoPicks`. -/
def twoPicksCode : List Nat := TwoPicksArtifact.code

/-- On every calldata the code returns what `twoPicks` denotes, whichever
    side each call of the function takes. -/
theorem twoPicks_bytecode (cd : Call) : Returns cd twoPicksCode (denote twoPicks cd) :=
  TwoPicksArtifact.returns cd

/-- info: 'Control.twoPicks_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms twoPicks_bytecode

/-- The bytes compiled from `twoPicksPlain`. -/
def twoPicksPlainCode : List Nat := TwoPicksPlainArtifact.code

/-- On every calldata the code returns `twoPicksPlain` of the three argument words. -/
theorem twoPicksPlain_bytecode (cd : Call) :
    Returns cd twoPicksPlainCode [twoPicksPlain (cd 4) (cd 36) (cd 68)] := by
  have h : Returns cd twoPicksPlainCode (denote twoPicksPlain.kernel cd) := TwoPicksPlainArtifact.returns cd
  rwa [twoPicksPlain.denote] at h

/-- info: 'Control.twoPicksPlain_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms twoPicksPlain_bytecode

/-! A function with a chain of tests of one word, called twice
    (`twoWaysPlain`, with `wayOf`): the code takes the tests as one jump
    by a table. A plain function of words: no modulus is read. -/

/-- The bytes compiled from `twoWaysPlain`. -/
def twoWaysPlainCode : List Nat := TwoWaysPlainArtifact.code

/-- On every calldata the code returns `twoWaysPlain` of the three argument words. -/
theorem twoWaysPlain_bytecode (cd : Call) :
    Returns cd twoWaysPlainCode [twoWaysPlain (cd 4) (cd 36) (cd 68)] := by
  have h : Returns cd twoWaysPlainCode (denote twoWaysPlain.kernel cd) := TwoWaysPlainArtifact.returns cd
  rwa [twoWaysPlain.denote] at h

/-- info: 'Control.twoWaysPlain_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms twoWaysPlain_bytecode

/-! A chain of tests of one word in the kernel's own code, whose side for 0
    computes nothing (`skipWayPlain`): the table's byte for 0 leads to
    where the sides meet, and the word tested may be any word. A plain
    function of words: no modulus is read. -/

/-- The bytes compiled from `skipWayPlain`. -/
def skipWayPlainCode : List Nat := SkipWayPlainArtifact.code

/-- On every calldata the code returns `skipWayPlain` of the two argument words. -/
theorem skipWayPlain_bytecode (cd : Call) :
    Returns cd skipWayPlainCode [skipWayPlain (cd 4) (cd 36)] := by
  have h : Returns cd skipWayPlainCode (denote skipWayPlain.kernel cd) := SkipWayPlainArtifact.returns cd
  rwa [skipWayPlain.denote] at h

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

/-- On every calldata the code does what `hashRounds` says: it reverts
    where the count is 17 or more, and else returns the word after that
    many turns. -/
theorem hashRounds_bytecode (cd : Call) : Runs cd hashRoundsCode (outcome hashRounds cd) :=
  HashRoundsArtifact.runs cd

/-- info: 'Control.hashRounds_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms hashRounds_bytecode

/-- The bytes compiled from `twoHashes`. -/
def twoHashesCode : List Nat := TwoHashesArtifact.code

/-- On every calldata the code returns what `twoHashes` denotes. -/
theorem twoHashes_bytecode (cd : Call) : Returns cd twoHashesCode (denote twoHashes cd) :=
  TwoHashesArtifact.returns cd

/-- info: 'Control.twoHashes_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms twoHashes_bytecode

/-! `TwoHashesArtifact.fn0_returns` says what the function's code leaves of
    memory too: every byte outside `TwoHashesArtifact.region0`, the 64 bytes
    it stores its two words in, is as the caller had it. -/

/-- info: 'Control.TwoHashesArtifact.fn0_returns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TwoHashesArtifact.fn0_returns

end Control
