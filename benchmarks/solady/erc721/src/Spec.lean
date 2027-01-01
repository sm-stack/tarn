-- SPDX-License-Identifier: MIT
/- What holds of every call of the token contract, and what its deployed code
   does. NftSpec.lean has what each part of a method does, and Statements.lean
   carries it to the bytecode: both speak of the same `dispatch`. A receiver
   may call the contract back as often and as deep as it likes. -/
import Spec.Proofs

namespace NftSpec
open Tarn hiding dispatch
open Tarn.Tx Nft Nested

theorem one_call {cd : TxCall} {hs ids : List Nat} {s : Own} {I : Own → Prop} (apart : Apart cd hs ids) (named : ∀ a ∈ accounts cd, a ∈ hs) (listed : ∀ i ∈ token cd, i ∈ ids)
    (b : Books cd hs ids s) (did : ∀ t, Did cd hs ids s t → I t) :
    Run.wp (Preserves I) (dispatch cd s) (Leaves I) :=
  @Proof.one_call cd hs ids s I apart named listed b did

theorem every_call (cd : TxCall) (hs ids : List Nat) (s : Own) (apart : Apart cd hs ids) (fine : Among cd hs ids cd)
    (b : Books cd hs ids s) : Run.wp (Touched dispatch (Among cd hs ids)) (dispatch cd s) (Leaves (Books cd hs ids)) :=
  @Proof.every_call cd hs ids s apart fine b

theorem stranger (cd : TxCall) (hs ids trusted : List Nat) (owner id : Nat) (s : Own) (apart : Apart cd hs ids)
    (fine : Among cd hs ids cd) (other : cd.sender ∉ trusted) (has : owner ∈ hs) (some_ : owner ≠ 0)
    (self : owner ∈ trusted) (mem : id ∈ ids) (b : Books cd hs ids s) (g : Guarded cd hs trusted owner id s) :
    Run.wp (Touched dispatch fun c => Among cd hs ids c ∧ c.sender ∉ trusted) (dispatch cd s)
      (Leaves fun t => Books cd hs ids t ∧ Guarded cd hs trusted owner id t) :=
  @Proof.stranger cd hs ids trusted owner id s apart fine other has some_ self mem b g

theorem unwilling (cd : TxCall) (s : Own) (to : Nat) (named : to = cd.toCall 36 % 2^160 ∧
      wshr 224 (cd.toCall 0) ∈ [0x42842e0e, 0xb88d4fde] ∨ to = cd.toCall 4 % 2^160 ∧ wshr 224 (cd.toCall 0) = 0x8832e6e3) :
    Run.wp (Unwilling to) (dispatch cd s) fun x => x.left = none :=
  @Proof.unwilling cd s to named

theorem fresh_books (cd : TxCall) (hs ids : List Nat) (s : Own) (empty : ∀ k, s.slot k % W = 0) : Books cd hs ids s :=
  @Proof.fresh_books cd hs ids s empty

theorem runtime_every_call (cd : TxCall) (hs ids : List Nat) (s : Own) (apart : Apart cd hs ids)
    (fine : Among cd hs ids cd) (b : Books cd hs ids s) :
    ∃ r, Runs cd s Verified.code r ∧ r.wp (Touched dispatch (Among cd hs ids)) (Leaves (Books cd hs ids)) :=
  @Proof.runtime_every_call cd hs ids s apart fine b

theorem runtime_stranger (cd : TxCall) (hs ids trusted : List Nat) (owner id : Nat) (s : Own) (apart : Apart cd hs ids)
    (fine : Among cd hs ids cd) (other : cd.sender ∉ trusted) (has : owner ∈ hs) (some_ : owner ≠ 0)
    (self : owner ∈ trusted) (mem : id ∈ ids) (b : Books cd hs ids s) (g : Guarded cd hs trusted owner id s) :
    ∃ r, Runs cd s Verified.code r ∧ r.wp (Touched dispatch fun c => Among cd hs ids c ∧ c.sender ∉ trusted)
      (Leaves fun t => Books cd hs ids t ∧ Guarded cd hs trusted owner id t) :=
  @Proof.runtime_stranger cd hs ids trusted owner id s apart fine other has some_ self mem b g

theorem runtime_transferFrom (cd : TxCall) (s : Own) (selected : wshr 224 (cd.toCall 0) = 0x23b872dd)
    (size : 100 ≤ dataSize cd.toCall) (src : cd.toCall 4 < 2^160) (dst : cd.toCall 36 < 2^160)
    (apart : Clear cd (cd.toCall 68) (cd.toCall 4) (cd.toCall 36)) (allowed : Allowed) :
    ∃ r, Runs cd s Verified.code r ∧ r.wp allowed fun
      | .returns out t => out = [] ∧ May cd s cd.sender (cd.toCall 4) (cd.toCall 68) ∧ cd.toCall 4 ≠ 0 ∧ cd.toCall 36 ≠ 0 ∧
          Passed cd s (cd.toCall 68) (cd.toCall 4) (cd.toCall 36) t
      | .reverts e => Refused cd s (cd.toCall 4) (cd.toCall 36) (cd.toCall 68) e
      | .halts => cd.static = true
      | .raw .. | .destroys .. => False :=
  @Proof.runtime_transferFrom cd s selected size src dst apart allowed

theorem runtime_unwilling (cd : TxCall) (s : Own) (to : Nat) (named : to = cd.toCall 36 % 2^160 ∧
      wshr 224 (cd.toCall 0) ∈ [0x42842e0e, 0xb88d4fde] ∨ to = cd.toCall 4 % 2^160 ∧ wshr 224 (cd.toCall 0) = 0x8832e6e3) :
    ∃ r, Runs cd s Verified.code r ∧ r.wp (Unwilling to) fun x => x.left = none :=
  @Proof.runtime_unwilling cd s to named

end NftSpec

axioms_within [propext, Quot.sound] for
  NftSpec.one_call NftSpec.every_call NftSpec.stranger
  NftSpec.unwilling NftSpec.fresh_books NftSpec.runtime_every_call
  NftSpec.runtime_stranger NftSpec.runtime_transferFrom NftSpec.runtime_unwilling
  NftSpec.Books.no_more
