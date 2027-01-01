-- SPDX-License-Identifier: MIT
/- What the methods of Main.lean return for the arrays that a caller gives. Each
   loop runs a function of Sets.lean, for any arrays, and for arrays in order
   that function is the one that its name says. -/
import Spec.Proofs

namespace Sorted
open Tarn hiding dispatch
open Tarn.Tx SolidityABI

theorem isSorted_iff (xs : List U256) (short : xs.length < 2^64) (canonical : ABI.Canonical dispatch.methods[0] [Given.words xs]) (cd : TxCall) (s : Own)
    (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[0] [Given.words xs] cd) s Verified.code
      (.returns [if Ascending (nums xs) then 1 else 0] s) :=
  @Proof.isSorted_iff xs short canonical cd s free

theorem isSortedAndUniquified_iff (xs : List U256) (short : xs.length < 2^64) (canonical : ABI.Canonical dispatch.methods[1] [Given.words xs]) (cd : TxCall)
    (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[1] [Given.words xs] cd) s Verified.code
      (.returns [if Strict (nums xs) then 1 else 0] s) :=
  @Proof.isSortedAndUniquified_iff xs short canonical cd s free

theorem searchSorted_finds (xs : List U256) (short : xs.length < 2^64) (needle : U256) (order : Ascending (nums xs))
    (canonical : ABI.Canonical dispatch.methods[2] [Given.words xs,.num needle.val]) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    ∃ found index, EVM.Runs (External.input dispatch.methods[2] [Given.words xs,.num needle.val] cd) s Verified.code
      (.returns [if found then 1 else 0,index] s) ∧ Found (nums xs) needle.val found index :=
  @Proof.searchSorted_finds xs short needle order canonical cd s free

theorem inSorted_iff (xs : List U256) (short : xs.length < 2^64) (needle : U256) (order : Ascending (nums xs))
    (canonical : ABI.Canonical dispatch.methods[3] [Given.words xs,.num needle.val]) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[3] [Given.words xs,.num needle.val] cd) s Verified.code
      (.returns [if needle.val ∈ nums xs then 1 else 0] s) :=
  @Proof.inSorted_iff xs short needle order canonical cd s free

theorem insertionSort_sorts (xs : List U256) (short : xs.length < 2^64) (canonical : ABI.Canonical dispatch.methods[4] [Given.words xs])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    ∃ out, EVM.Runs (External.input dispatch.methods[4] [Given.words xs] cd) s Verified.code (.returns (32 :: out.length :: out) s) ∧
      Ascending out ∧ out.Perm (nums xs) :=
  @Proof.insertionSort_sorts xs short canonical cd s free

theorem sort_sorts (xs : List U256) (short : xs.length < 2^64) (canonical : ABI.Canonical dispatch.methods[5] [Given.words xs])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    ∃ out, EVM.Runs (External.input dispatch.methods[5] [Given.words xs] cd) s Verified.code (.returns (32 :: out.length :: out) s) ∧
      Ascending out ∧ out.Perm (nums xs) :=
  @Proof.sort_sorts xs short canonical cd s free

theorem hasDuplicate_iff (xs : List U256) (short : xs.length < 2^63) (canonical : ABI.Canonical dispatch.methods[6] [Given.words xs])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[6] [Given.words xs] cd) s Verified.code
      (.returns [if (nums xs).Nodup then 0 else 1] s) :=
  @Proof.hasDuplicate_iff xs short canonical cd s free

theorem copy_runs (xs : List U256) (short : xs.length < 2^59) (canonical : ABI.Canonical dispatch.methods[7] [Given.words xs])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[7] [Given.words xs] cd) s Verified.code (.returns (32 :: xs.length :: nums xs) s) :=
  @Proof.copy_runs xs short canonical cd s free

theorem reverse_runs (xs : List U256) (short : xs.length < 2^64) (canonical : ABI.Canonical dispatch.methods[8] [Given.words xs])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[8] [Given.words xs] cd) s Verified.code
      (.returns (32 :: xs.length :: (nums xs).reverse) s) :=
  @Proof.reverse_runs xs short canonical cd s free

theorem uniquifySorted_runs (xs : List U256) (short : xs.length < 2^64) (order : Ascending (nums xs))
    (canonical : ABI.Canonical dispatch.methods[9] [Given.words xs]) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    ∃ out, EVM.Runs (External.input dispatch.methods[9] [Given.words xs] cd) s Verified.code (.returns (32 :: out.length :: out) s) ∧
      Strict out ∧ ∀ x, x ∈ out ↔ x ∈ nums xs :=
  @Proof.uniquifySorted_runs xs short order canonical cd s free

theorem difference_runs (xs ys : List U256) (small : xs.length + ys.length < 2^64) (hx : Strict (nums xs)) (hy : Strict (nums ys))
    (canonical : ABI.Canonical dispatch.methods[10] [Given.words xs,Given.words ys]) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    ∃ out, EVM.Runs (External.input dispatch.methods[10] [Given.words xs,Given.words ys] cd) s Verified.code
      (.returns (32 :: out.length :: out) s) ∧ Strict out ∧ ∀ x, x ∈ out ↔ x ∈ nums xs ∧ x ∉ nums ys :=
  @Proof.difference_runs xs ys small hx hy canonical cd s free

theorem intersection_runs (xs ys : List U256) (small : xs.length + ys.length < 2^64) (hx : Strict (nums xs)) (hy : Strict (nums ys))
    (canonical : ABI.Canonical dispatch.methods[11] [Given.words xs,Given.words ys]) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    ∃ out, EVM.Runs (External.input dispatch.methods[11] [Given.words xs,Given.words ys] cd) s Verified.code
      (.returns (32 :: out.length :: out) s) ∧ Strict out ∧ ∀ x, x ∈ out ↔ x ∈ nums xs ∧ x ∈ nums ys :=
  @Proof.intersection_runs xs ys small hx hy canonical cd s free

theorem union_runs (xs ys : List U256) (small : xs.length + ys.length < 2^64) (hx : Strict (nums xs)) (hy : Strict (nums ys))
    (canonical : ABI.Canonical dispatch.methods[12] [Given.words xs,Given.words ys]) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    ∃ out, EVM.Runs (External.input dispatch.methods[12] [Given.words xs,Given.words ys] cd) s Verified.code
      (.returns (32 :: out.length :: out) s) ∧ Strict out ∧ ∀ x, x ∈ out ↔ x ∈ nums xs ∨ x ∈ nums ys :=
  @Proof.union_runs xs ys small hx hy canonical cd s free

end Sorted

axioms_within [propext, Quot.sound] for
  Sorted.isSorted_iff Sorted.isSortedAndUniquified_iff Sorted.searchSorted_finds
  Sorted.inSorted_iff Sorted.insertionSort_sorts Sorted.sort_sorts
  Sorted.hasDuplicate_iff Sorted.copy_runs Sorted.reverse_runs
  Sorted.uniquifySorted_runs Sorted.difference_runs Sorted.intersection_runs
  Sorted.union_runs
