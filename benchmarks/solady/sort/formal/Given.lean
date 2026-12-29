-- SPDX-License-Identifier: MIT
/- What a method finds in the calldata of a call as Solidity encodes it: the
   bytes of an argument `bytes` and the words of an array are those that the
   caller gave. The three projects of this directory that use the file have the
   same copy. -/
import Tarn.Tx.Dispatch
import Tarn.Proof.AbiPlace
import Tarn.Proof.AbiWords

namespace Given
open Tarn hiding dispatch
open Tarn.Tx SolidityABI

/-! ### Arguments -/

/-- An array or `bytes` of a length below 2^64 is the one that the method gets. -/
theorem taken {α β : Type} (x : Nat × Nat) (k : CallArray α → Tx β) (short : x.2 < 2^64) (cd : TxCall) (s : Own) :
    ((External.sized x).toTx >>= k) cd s = k (External.list x) cd s := by
  show ((View.need (decide (x.2 < 2^64)) >>= fun _ => pure (External.list x)).toTx >>= k) cd s = _
  rw [decide_eq_true short]
  rfl

/-- With a higher length the table reverts, and the method does not run. -/
theorem refused {α β : Type} (x : Nat × Nat) (k : CallArray α → Tx β) (long : ¬x.2 < 2^64) (cd : TxCall) (s : Own) :
    ((External.sized x).toTx >>= k) cd s = .reverts [] := by
  show ((View.need (decide (x.2 < 2^64)) >>= fun _ => pure (External.list x)).toTx >>= k) cd s = _
  rw [decide_eq_false long]
  rfl

/-- A `bytes32`. -/
def digest (x : Nat) : AbiValue := .bytes (pack (be 32 x))
/-- A `uint256[]`. The table has a `bytes32[]` as the same: both are encoded as
    words, and only the selector tells them apart. -/
def words {d : Domain} (xs : List (Word256 d)) : AbiValue := .seq (xs.map fun x => .num x.val)

/-- The bytes that a caller gives, as numbers. -/
def bytes (b : ByteArray) : List Nat := b.data.toList.map UInt8.toNat

theorem bytes_length (b : ByteArray) : (bytes b).length = b.size := by
  rw [bytes, List.length_map]
  rfl

/-! The decoder reads the word that was given. -/

private theorem ofNat_val {d : Domain} (x : Word256 d) : Word256.ofNat x.val = x := by
  obtain ⟨v,lt⟩ := x
  unfold Word256.ofNat
  congr 1
  exact Nat.mod_eq_of_lt lt

private theorem word_put {d : Domain} (x : Word256 d) : (scalar (· < 2^256)).put (.num x.val) = some (be 32 x.val) := by
  refine ite_eq_left (?_ : x.val < 2^256 ∧ decide (x.val < 2^256) = true)
  exact ⟨x.bound,decide_eq_true x.bound⟩

private theorem digest_put (x : Bytes32) : (blob (some 32)).put (digest x.val) = some (be 32 x.val) := by
  have size : (pack (be 32 x.val)).size = 32 := (List.length_map _).trans List.length_reverse |>.trans List.length_range
  show (if (pack (be 32 x.val)).size < 2^256 ∧ 32 = (pack (be 32 x.val)).size then
    some ([] ++ ((pack (be 32 x.val)).data.toList ++ pad (pack (be 32 x.val)).size)) else none) = _
  rw [size, unpack]
  exact (ite_eq_left ⟨by decide,rfl⟩).trans (congrArg some (List.append_nil _))

theorem digest_value (i off : Nat) (x : Bytes32) : ABI.AbiParam.value i off (digest x.val) .bytes32 = x := by
  have body : ABI.AbiParam.body .bytes32 (digest x.val) = be 32 x.val := congrArg (Option.getD · []) (digest_put x)
  show Word256.ofNat (number _) = x
  rw [body, number_be 32 x.val x.bound, ofNat_val]

theorem word_value (i off : Nat) (x : U256) : ABI.AbiParam.value i off (.num x.val) .uint256 = x := by
  have body : ABI.AbiParam.body .uint256 (.num x.val) = be 32 x.val := congrArg (Option.getD · []) (word_put x)
  show Word256.ofNat (number _) = x
  rw [body, number_be 32 x.val x.bound, ofNat_val]

/-- The arguments of a method that takes these words and nothing else. -/
def all : (xs : List Bytes32) → ABI.ParamsType (xs.map fun _ => .bytes32)
  | [] => ()
  | x :: xs => (x,all xs)

theorem decode : ∀ (xs : List Bytes32) (i off : Nat),
    ABI.argsAt (xs.map fun _ => .bytes32) (xs.map fun x => digest x.val) i off = all xs
  | [], _, _ => rfl
  | x :: xs, i, off => congr (congrArg Prod.mk (digest_value i off x)) (decode xs _ _)

/-! ### Bytes -/

theorem bytes_at {cd : Call} {off : Nat} {b : ByteArray} (small : b.size < 2^256)
    (h : ABI.At cd (4+off) (ABI.AbiParam.body (.tail none false) (.bytes b))) :
    bytesAt cd.data (36+off) b.size = bytes b := by
  have body : ABI.AbiParam.body (.tail none false) (.bytes b) = be 32 b.size ++ (b.data.toList ++ pad b.size) :=
    congrArg (Option.getD · []) (ite_eq_left ⟨small,rfl⟩)
  rw [body] at h
  have got := h.split.2.split.1
  rw [len, show 4 + off + 32 = 36 + off by omega] at got
  exact got

/-! ### Arrays -/

private theorem write_all {α : Type} {c : Codec} {f : α → AbiValue} {val : α → Nat} (static : c.dynamic = false)
    (put : ∀ x, c.put (f x) = some (be 32 (val x))) (off : Nat) : ∀ xs : List α,
    write (List.replicate xs.length c) (xs.map f) off = some ((xs.map val).flatMap (be 32),[])
  | [] => rfl
  | x :: xs => by
    show ((c.put (f x)).bind fun b => if c.dynamic then _ else
      (write (List.replicate xs.length c) (xs.map f) off).bind fun r => some (b ++ r.1,r.2)) = _
    rw [put, static, write_all static put off xs]
    rfl

private theorem flat : ∀ ws : List Nat, (ws.flatMap (be 32)).map UInt8.toNat = wordsBytes ws
  | [] => rfl
  | w :: ws => by rw [List.flatMap_cons, List.map_append, flat ws, bytes_eq]; rfl

private theorem flat_length : ∀ ws : List Nat, (ws.flatMap (be 32)).length = 32 * ws.length
  | [] => rfl
  | w :: ws => by rw [List.flatMap_cons, List.length_append, len, flat_length ws, List.length_cons]; omega

/-- The elements as bytes, and that they end below 2^256. -/
private theorem array_at {α : Type} {cd : TxCall} {t : AbiType} {c : Codec} {f : α → AbiValue} {val : α → Nat} {off : Nat}
    (known : codec t = some c) (static : c.dynamic = false) (put : ∀ x, c.put (f x) = some (be 32 (val x))) (xs : List α)
    (h : Place.Holds cd (.dynArray t) (.seq (xs.map f)) ⟨36+off,ABI.count (.seq (xs.map f))⟩) :
    bytesAt cd.data (36+off) (32 * xs.length) = wordsBytes (xs.map val) ∧ 36 + off + 32 * xs.length < 2^256 := by
  obtain ⟨_,b,start,hc,hp,here,room,e⟩ := h
  have at_ : 36 + off = start + 32 := congrArg Place.at_ e
  have hc' : (codec t).map arrayOf = some _ := hc
  rw [known] at hc'
  cases hc'
  have hp' : ((guard ((xs.map f).length < 2^256) : Option Unit).bind fun _ =>
      (putFields (List.replicate (xs.map f).length c) (xs.map f)).bind fun b =>
      (guard ((xs.map f).length ≤ b.length) : Option Unit).bind fun _ => some (be 32 (xs.map f).length ++ b)) = some b := hp
  rw [List.length_map] at hp'
  have w : putFields (List.replicate xs.length c) (xs.map f) = some ((xs.map val).flatMap (be 32)) := by
    show (write _ _ (headSize _)).map _ = _
    rw [write_all static put]
    exact congrArg some (List.append_nil _)
  rw [w] at hp'
  simp only [Option.bind_eq_some_iff, Option.some.injEq, exists_eq_left'] at hp'
  obtain ⟨_,_,_,_,rfl⟩ := hp'
  have got := here.split.2
  rw [len, ← at_] at got
  unfold ABI.At at got
  rw [flat, flat_length, List.length_map] at got
  rw [List.length_append, len, flat_length, List.length_map] at room
  have lt : dataSize cd.toCall < 2^256 := Nat.mod_lt _ (by decide)
  exact ⟨got,by omega⟩

private theorem word_at {cd : Call} : ∀ {ws : List Nat} {o : Nat}, (∀ w ∈ ws, w < 2^256) →
    bytesAt cd.data o (32 * ws.length) = wordsBytes ws → ∀ i, (lt : i < ws.length) → cd.word (o + 32 * i) = ws[i]
  | [], _, _, _, _, lt => absurd lt (Nat.not_lt_zero _)
  | w :: ws, o, small, h, i, lt => by
    rw [List.length_cons, show 32 * (ws.length + 1) = 32 + 32 * ws.length by omega, Kernel.bytesAt_add] at h
    have ⟨a,b⟩ := List.append_inj h (by rw [Kernel.bytesAt_length, Kernel.bytesOf_length])
    match i with
    | 0 =>
      refine ABI.At.word (x := w) ?_ (small w (by simp))
      unfold ABI.At
      rw [len, bytes_eq]
      exact a
    | i+1 =>
      have := word_at (fun x m => small x (by simp [m])) b i (by simpa using lt)
      rw [show o + 32 * (i+1) = o + 32 + 32 * i by omega]
      exact this

/-- The word at each index of an array is the one that was given. -/
private theorem item_at {cd : TxCall} {o : Nat} {ws : List Nat} (small : ∀ w ∈ ws, w < 2^256)
    (h : bytesAt cd.data o (32 * ws.length) = wordsBytes ws) (room : o + 32 * ws.length < 2^256) (i : Nat) (lt : i < ws.length) :
    cd.toCall.word (wadd o (wmul 32 i)) = ws[i] := by
  have a : wmul 32 i = 32 * i := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) room)
  have b : wadd o (32 * i) = o + 32 * i := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) room)
  rw [a, b]
  exact word_at small h i lt

theorem words_bytes {d : Domain} {cd : TxCall} {off : Nat} {xs : List (Word256 d)}
    (h : Place.Holds cd (.dynArray (.uint 256)) (words xs) ⟨36+off,ABI.count (words xs)⟩) :
    bytesAt cd.data (36+off) (32 * xs.length) = wordsBytes (xs.map (·.val)) ∧ 36 + off + 32 * xs.length < 2^256 :=
  array_at (c := scalar (· < 2^256)) (val := Word256.val) rfl rfl word_put xs h

theorem words_at {d : Domain} {cd : TxCall} {off : Nat} {xs : List (Word256 d)}
    (h : Place.Holds cd (.dynArray (.uint 256)) (words xs) ⟨36+off,ABI.count (words xs)⟩) (i : Nat) (lt : i < xs.length) :
    cd.toCall.word (wadd (36+off) (wmul 32 i)) = (xs[i]).val := by
  obtain ⟨a,b⟩ := words_bytes h
  have := item_at (ws := xs.map (·.val)) (by simp only [List.mem_map]; rintro _ ⟨x,_,rfl⟩; exact x.bound)
    (by rw [List.length_map]; exact a) (by rw [List.length_map]; exact b) i (by rw [List.length_map]; exact lt)
  rw [this, List.getElem_map]

theorem words_count {d : Domain} (xs : List (Word256 d)) : ABI.count (words xs) = xs.length := List.length_map _

end Given
