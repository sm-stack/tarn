-- SPDX-License-Identifier: MIT
/- Calls whose arguments are one, two or three `uint256`, as Solidity encodes
   them: what `Verified.encodedCall` asks of them holds for all words, and the
   method gets these words. From benchmarks/uniswap-v3/formal/Spec.lean. The
   three projects of this directory that use the file have the same copy. -/
import Tarn.Tx.Dispatch
import Tarn.Proof.AbiWords

namespace Encoded
open Tarn hiding dispatch
open Tarn.Tx SolidityABI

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

private theorem valid : ∀ xs : List U256, ABI.Valid (xs.map fun _ => .uint256) (xs.map fun x => .num x.val)
  | [] => trivial
  | x :: xs => ⟨fits x,valid xs⟩

private theorem known : ∀ xs : List U256, codecs (ABI.abiTypes (xs.map fun _ => .uint256)) =
    some (xs.map fun _ => scalar (· < 2^256))
  | [] => rfl
  | _ :: xs => by
    show ((codec (.uint 256)).bind fun c => (codecs (ABI.abiTypes (xs.map fun _ => .uint256))).bind fun cs => some (c :: cs)) = _
    rw [known xs]
    rfl

private theorem words (off : Nat) : ∀ xs : List U256, write (xs.map fun _ => scalar (· < 2^256)) (xs.map fun x => .num x.val) off =
    some ((xs.map (·.val)).flatMap (be 32),[])
  | [] => rfl
  | x :: xs => write_word ⟨x.bound,decide_eq_true x.bound⟩ (words off xs)

/-- Any words are arguments of a method that takes as many. -/
theorem canonical {α : Type} {m : ABI.MethodOf α} (xs : List U256) (params : m.params = xs.map fun _ => .uint256)
    (few : xs.length ≤ 3) : ABI.Canonical m (xs.map fun x => .num x.val) := by
  refine ⟨params ▸ valid xs,?_,?_⟩
  · show ((codecs (ABI.abiTypes m.params)).bind fun cs => putFields cs _).isSome = true
    rw [params, known]
    show ((write _ _ (headSize _)).map _).isSome = true
    rw [words]
    rfl
  · have bytes := congrArg List.length (encodeCall_words (sel := m.selector.toNat) (known xs) (words _ xs))
    rw [List.length_map, BitVec.ofNat_toNat, BitVec.setWidth_eq] at bytes
    rw [params]
    refine Nat.lt_of_le_of_lt (Nat.le_of_eq bytes) ?_
    have many : ∀ ws : List Nat, (wordsBytes ws).length = 32 * ws.length := by
      intro ws
      induction ws with
      | nil => rfl
      | cons w ws ih => simp only [wordsBytes, List.length_append, Kernel.bytesOf_length, List.length_cons] at *; omega
    rw [List.length_append, Kernel.bytesOf_length, many, List.length_map]
    exact Nat.lt_of_le_of_lt (show 4 + 32 * xs.length ≤ 100 by omega) (by decide)

private theorem word (x : U256) : Word256.ofNat (number (ABI.AbiParam.body .uint256 (.num x.val))) = x := by
  rw [body, number_be 32 x.val x.bound]
  obtain ⟨_,lt⟩ := x
  simp [Word256.ofNat, Nat.mod_eq_of_lt lt]

theorem one (a : U256) : ABI.decodeArgs [.uint256] [.num a.val] = (a,()) :=
  congrArg (·,()) (word a)

theorem two (a b : U256) : ABI.decodeArgs [.uint256,.uint256] [.num a.val,.num b.val] = (a,b,()) :=
  congr (congrArg Prod.mk (word a)) (congrArg (·,()) (word b))

theorem three (a b c : U256) :
    ABI.decodeArgs [.uint256,.uint256,.uint256] [.num a.val,.num b.val,.num c.val] = (a,b,c,()) :=
  congr (congrArg Prod.mk (word a)) (congr (congrArg Prod.mk (word b)) (congrArg (·,()) (word c)))

end Encoded
