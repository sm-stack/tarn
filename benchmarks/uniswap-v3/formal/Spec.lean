-- SPDX-License-Identifier: GPL-2.0-or-later
/- What the runtime answers to a call of `mulDiv` as Solidity encodes it:
   `Verified.encodedCall`, which says that the bytes run the source, with
   `FullMath.mulDiv_exact`, which says what the source computes. The other
   methods have the first half alone. -/
import Statements
import FullMathProof
import Tarn.Proof.AbiWords

open Tarn hiding dispatch
open Tarn.Tx SolidityABI

namespace MathSpec

/-- `mulDiv(uint256,uint256,uint256)` in the table that the entry routes by. -/
def mulDiv : External.Method := dispatch.methods[0]

/-- `cast sig` prints the same. -/
theorem mulDiv_selector : mulDiv.selector = 0xaa9a0912 := rfl

private theorem body (x : U256) : ABI.AbiParam.body .uint256 (.num x.val) = be 32 x.val :=
  congrArg (Option.getD · []) (ite_eq_left (show x.val < 2^256 ∧ decide (x.val < 2^256) = true from
    ⟨x.bound,decide_eq_true x.bound⟩))

private theorem fits (x : U256) : ABI.Fits .uint256 (.num x.val) where
  codec_ok := ⟨scalar (· < 2^256),rfl,by
    rw [body]
    exact ite_eq_left ⟨x.bound,decide_eq_true x.bound⟩,rfl,rfl⟩
  positive := by decide
  aligned := by simp [body, be]
  size := by rw [body]; rfl
  range := trivial

private theorem canonical (a b d : U256) : ABI.Canonical mulDiv [.num a.val,.num b.val,.num d.val] := by
  have small (x : U256) : x.val < 2^256 ∧ decide (x.val < 2^256) = true := ⟨x.bound,decide_eq_true x.bound⟩
  have known : codecs [.uint 256,.uint 256,.uint 256] =
      some [scalar (· < 2^256),scalar (· < 2^256),scalar (· < 2^256)] := rfl
  have words : write [scalar (· < 2^256),scalar (· < 2^256),scalar (· < 2^256)]
      [.num a.val,.num b.val,.num d.val] 96 = some ([a.val,b.val,d.val].flatMap (be 32),[]) :=
    write_word (small a) (write_word (small b) (write_word (small d) rfl))
  refine ⟨⟨fits a,fits b,fits d,trivial⟩,?_,?_⟩
  · show ((codecs [.uint 256,.uint 256,.uint 256]).bind fun cs => putFields cs _).isSome = true
    rw [known]
    show ((write _ _ 96).map _).isSome = true
    rw [words]; rfl
  · have bytes := congrArg List.length (encodeCall_words (sel := 0xaa9a0912) known words)
    rw [List.length_map] at bytes
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq bytes) (by
      simp [wordsBytes, Kernel.bytesOf_length, W])

private theorem word (x : U256) : Word256.ofNat (number (ABI.AbiParam.body .uint256 (.num x.val))) = x := by
  rw [body, number_be 32 x.val x.bound]
  obtain ⟨_,lt⟩ := x
  simp [Word256.ofNat, Nat.mod_eq_of_lt lt]

private theorem arguments (a b d : U256) :
    ABI.decodeArgs mulDiv.params [.num a.val,.num b.val,.num d.val] = (a,b,d,()) := by
  show (Word256.ofNat _,Word256.ofNat _,Word256.ofNat _,()) = _
  exact congr (congrArg Prod.mk (word a)) (congr (congrArg Prod.mk (word b)) (congrArg (·,()) (word d)))

/-- The runtime, called with Solidity's encoding of `mulDiv(a, b, d)` and no
    value, returns `a * b / d` rounded down if `d` is not 0 and that is a word.
    Otherwise it reverts with no data. The storage stays as it was. -/
theorem runtime_mulDiv (a b d : U256) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input mulDiv [.num a.val,.num b.val,.num d.val] cd) s Verified.code
      (if d.val ≠ 0 ∧ a.val * b.val / d.val < 2^256 then Run.returns [a.val * b.val / d.val] s else .reverts []) := by
  have run := Verified.encodedCall (List.getElem_mem _) (canonical a b d) cd s (.inr free)
  have source : External.invoked mulDiv [.num a.val,.num b.val,.num d.val] cd
      (External.input mulDiv [.num a.val,.num b.val,.num d.val] cd) s =
      if d.val ≠ 0 ∧ a.val * b.val / d.val < 2^256 then Run.returns [a.val * b.val / d.val] s else .reverts [] := by
    show External.run (mulDiv.handler _ (ABI.decodeArgs mulDiv.params _)) _ s = _
    rw [arguments]
    show ((FullMath.mulDiv a b d >>= fun q => pure [q.val] : Tx (List Nat)) _ s) = _
    rw [FullMath.mulDiv_exact]
    split <;> rfl
  exact Eq.mp (congrArg (EVM.Runs _ s Verified.code) source) run

/-- info: 'MathSpec.runtime_mulDiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_mulDiv

end MathSpec
