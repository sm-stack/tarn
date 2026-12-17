import src.Main
import merklePath.src.Main
import baby.src.Main
import combinators.src.Main
import refinement.src.Main
import ArraySpec
import BabyScalar
import Calldata.Sum
import Merkle.Verify

open Adder Adder.Prelude
namespace HighLevel

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

-- Reference handlers for comparing the original decoder and low-level graphs.
def sum (cd : Call) (xs : ArraySlice) : Word :=
  xs.foldl cd 0 (fun acc x => acc + x)

def hashPair (cd : Call) (a b : Word) : Word :=
  if b < a then keccak cd [b, a] else keccak cd [a, b]

def verify (cd : Call) (proof : ArraySlice) (root leaf : Word) : Word :=
  proof.foldl cd leaf (hashPair cd) == root

theorem sum_eq (cd : Call) (first n : Word) :
    sum cd ⟨first,n⟩ = Calldata.sumFrom cd first n := rfl

theorem hash_eq (cd : Call) (a b : Word) :
    hashPair cd a b = Merkle.hashPair cd a b :=
  Read.choosePair (wlt b a) cd b a

theorem root_eq (cd : Call) (leaf first n : Word) :
    ArraySlice.foldl ⟨first,n⟩ cd leaf (hashPair cd) = Merkle.rootFrom cd leaf first n := by
  rw [show hashPair cd = Merkle.hashPair cd from funext (fun a => funext (hash_eq cd a))]
  rfl

-- Reuse the permissive policy only for direct comparisons with the original
-- contracts. The public handlers above use the typed ABI decoder.
def legacy (cd : Call) (head off : Word) (f : ArraySlice → Word) : May (List Word) := do
  let size := dataSize cd
  require! !(callValue cd) && size >= head && off < 2 ^ 64
  let start := off + Cursor.afterSelector
  require! start + 31 < size
  let n := cd start
  require! n < 2 ^ 64
  let first := start + 32
  require! first + n * 32 <= size
  return [f ⟨first,n⟩]

def sumChecked (cd : Call) (off : Word) := legacy cd 36 off (sum cd)
def verifyChecked (cd : Call) (off root leaf : Word) :=
  legacy cd 100 off (fun xs => verify cd xs root leaf)

theorem sumChecked_eq (cd : Call) (off : Word) :
    sumChecked cd off = Calldata.sumChecked cd off := rfl

theorem verifyChecked_eq (cd : Call) (off root leaf : Word) :
    verifyChecked cd off root leaf = Merkle.verifyChecked cd off root leaf := by
  unfold verifyChecked verify
  rw [show hashPair cd = Merkle.hashPair cd from funext (fun a => funext (hash_eq cd a))]
  rfl

theorem baby_eq (cd : Call) : @babyScalar ⟨cd⟩ = compute cd := by
  unfold babyScalar compute
  simp only [Ap.coreSeq, Ap.coreLoop, Ap.coreRet, Ap.resumeOk, Surface.View.runBind,
    Surface.View.runRange, Surface.View.runPure, Surface.View.context, forIn_turns, pure_bind]
  rfl

def uncheckedSum (cd : Call) (off : Word) :=
  let start := off + Cursor.afterSelector
  sum cd ⟨start + 32, cd start⟩

def uncheckedVerify (cd : Call) (off root leaf : Word) :=
  let start := off + Cursor.afterSelector
  verify cd ⟨start + 32, cd start⟩ root leaf

plain_kernel uncheckedSum unrolled 4
plain_kernel uncheckedVerify unrolled 4
plain_kernel sumChecked unrolled 4
plain_kernel verifyChecked unrolled 4
plain_kernel hashPair
plain_kernel combine
plain_kernel babyScalar

-- Compare what the optimizer receives, including the residual turns.
example : uncheckedSum.by4.kernel = Calldata.sum.by4.kernel := rfl
example : uncheckedVerify.by4.kernel = Merkle.verify.by4.kernel := rfl
example : sumChecked.by4.kernel = Calldata.sumChecked.by4.kernel := rfl
example : verifyChecked.by4.kernel = Merkle.verifyChecked.by4.kernel := rfl
example : hashPair.kernel = Merkle.pair.kernel := rfl

open Lean in
run_cmd do
  for n in [``sum_eq, ``hash_eq, ``root_eq, ``sumChecked_eq, ``verifyChecked_eq, ``baby_eq,
            ``tab_eq, ``map_eq, ``zip_eq, ``fold_eq, ``all_eq, ``any_eq, ``combine_eq,
            ``sumChecked.by4.outcome, ``verifyChecked.by4.outcome, ``hashPair.denote,
            ``uncheckedSum.by4.denote, ``uncheckedVerify.by4.denote,
            ``combine.outcome, ``babyScalar.outcome] do
    for dep in ← collectAxioms n do
      unless [``propext, ``Quot.sound].contains dep do throwError "{n} depends on {dep}"

end HighLevel
