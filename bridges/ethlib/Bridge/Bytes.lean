import Bridge.Memory

namespace Osaka
open EthLib.Base EthLib.Execution.Evm Adder

-- These elementary round-trip lemmas follow Adder/Proof/Sound.lean so the bridge
-- can depend on the three source modules alone.
theorem beNat_append (l : List Nat) (b : Nat) : ∀ acc, beNat (l ++ [b]) acc = beNat l acc * 256 + b := by
  induction l with
  | nil => intro acc; rfl
  | cons a l ih => intro acc; simp [beNat, ih]

theorem bytesAt_lt (f : Nat → Nat) : ∀ (n o b : Nat), b ∈ bytesAt f o n → b < 256
  | 0, _, _, h => by simp [bytesAt] at h
  | n + 1, o, b, h => by
      simp only [bytesAt, List.mem_cons] at h
      rcases h with rfl | h
      · exact Nat.mod_lt _ (by decide)
      · exact bytesAt_lt f n (o + 1) b h

theorem bytesAt_add (f : Nat → Nat) : ∀ (a b o : Nat), bytesAt f o (a + b) = bytesAt f o a ++ bytesAt f (o + a) b
  | 0, b, o => by simp [bytesAt]
  | a + 1, b, o => by
      rw [show a + 1 + b = (a + b) + 1 by omega]
      simp only [bytesAt, List.cons_append]
      rw [bytesAt_add f a b (o + 1), show o + 1 + a = o + (a + 1) by omega]

theorem bytesRev_beNat : ∀ (l : List Nat), (∀ b ∈ l, b < 256) → bytesRev l.length (beNat l.reverse 0) = l
  | [], _ => rfl
  | a :: l, h => by
      have ha : a < 256 := h a (by simp)
      have ih := bytesRev_beNat l (fun b hb => h b (by simp [hb]))
      simp only [List.reverse_cons, List.length_cons, beNat_append, bytesRev]
      rw [show (beNat l.reverse 0 * 256 + a) % 256 = a by omega,
        show (beNat l.reverse 0 * 256 + a) / 256 = beNat l.reverse 0 by omega, ih]

theorem bytesOf_beNat (l : List Nat) (h : ∀ b ∈ l, b < 256) : bytesOf l.length (beNat l 0) = l := by
  have := bytesRev_beNat l.reverse (fun b hb => h b (by simpa using hb))
  simp only [List.length_reverse, List.reverse_reverse] at this
  simp [bytesOf, this]

theorem bytesAt_word (f : Nat → Nat) (o : Nat) : bytesAt f o 32 = bytesOf 32 (Adder.loadWord f o) := by
  have := bytesOf_beNat (bytesAt f o 32) (fun b hb => bytesAt_lt f 32 o b hb)
  rw [len_at] at this
  exact this.symm

theorem bytesAt_words (mem : Nat → Nat) : ∀ (n o : Nat), bytesAt mem o (32 * n) = wordsBytes (readWords mem o n)
  | 0, _ => rfl
  | n + 1, o => by
      rw [show 32 * (n + 1) = 32 + 32 * n by omega, bytesAt_add, bytesAt_words mem n (o + 32), bytesAt_word]
      rfl

theorem ofBE_eq (l : List UInt8) : ByteOrder.ofBE l = beNat (l.map UInt8.toNat) 0 := by
  rw [ByteOrder.ofBE_eq_foldl]
  generalize 0 = a
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => rw [List.foldl_cons, List.map_cons, beNat, ih, Nat.mul_comm 256]

theorem read_eq (b : ByteArray) (h : b.size ≤ 32) :
    (BitVec.ofNat 256 (ByteOrder.ofBE b.data.toList)).toNat = beNat (bytes b) 0 := by
  have lt := ByteOrder.ofBE_lt b.data.toList
  have bound : ByteOrder.ofBE b.data.toList < 2 ^ 256 := by
    apply Nat.lt_of_lt_of_le lt
    change _ ≤ 256 ^ 32
    exact Nat.pow_le_pow_right (by decide) (by simpa)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, ofBE_eq]; rfl

theorem load_eq (b : ByteArray) (o : Nat) :
    (EthLib.Execution.Evm.loadWord b o 32).toNat = Adder.loadWord (mem b) o := by
  unfold EthLib.Execution.Evm.loadWord Adder.loadWord bufferRead
  rw [read_eq _ (by rw [← length_bytes, padded, len_at]; exact Nat.le_refl _), padded]

theorem load_slice {b : ByteArray} {o : Nat} (h : Fits b o 32) :
    (EthLib.Execution.Evm.loadWord (memoryReadBytes b o 32) 0 32).toNat =
      Adder.loadWord (mem b) o := by
  rw [load_eq, Adder.loadWord, Adder.loadWord]
  congr 1
  apply List.ext_getElem?
  intro i
  rw [get_at, get_at, mem_mod, mem_mod, Nat.zero_add, mem, slice h, List.getD_eq_getElem?_getD,
      get_at, mem_mod]
  split <;> rfl

theorem word_eq (w : U256) : bytes (EthLib.Execution.Evm.wordBytes w) = bytesOf 32 w.toNat := by
  have go (n x : Nat) (acc : List UInt8) :
      (ByteOrder.toBE.go n x acc).map UInt8.toNat = bytesOf n x ++ acc.map UInt8.toNat := by
    induction n generalizing x acc with
    | zero => rfl
    | succ n ih =>
      rw [ByteOrder.toBE.go, ih]
      simp [bytesOf, bytesRev]
  simpa [bytes, EthLib.Execution.Evm.wordBytes, U256.toBeBytes, ByteOrder.toBE] using go 32 w.toNat []

theorem store_eq {m : ByteArray} {o : Nat} (h : Fits m o 32) (v : U256) :
    let r := memoryWrite m o (EthLib.Execution.Evm.wordBytes v)
    r.size = m.size ∧ mem r = storeWord (mem m) o v.toNat := by
  have sz : (EthLib.Execution.Evm.wordBytes v).size = 32 := (U256.toBeBytes v).size_toArray
  obtain ⟨a,b⟩ := write (o := o) (v := EthLib.Execution.Evm.wordBytes v) (by rwa [sz] : Fits m o _)
  exact ⟨a, by rw [b, sz]; unfold storeWord mem; rw [word_eq]⟩

theorem store8_eq {m : ByteArray} {o : Nat} (h : Fits m o 1) (v : U256) :
    let r := memoryWrite m o ⟨#[UInt8.ofNat v.toNat]⟩
    r.size = m.size ∧ mem r = storeByte (mem m) o v.toNat := by
  obtain ⟨a,b⟩ := write (v := ⟨#[UInt8.ofNat v.toNat]⟩) h
  refine ⟨a, ?_⟩
  rw [b]
  funext i
  unfold storeByte
  change (if o ≤ i ∧ i < o + 1 then _ else _) = _
  split
  · have : i = o := by omega
    subst i; rw [Nat.sub_self, ite_eq_left rfl]; rfl
  · rw [ite_eq_right (by omega)]

theorem copy_eq {m v src : ByteArray} {d o n : Nat} (h : Fits m d n)
    (hv : bytes v = bytesAt (mem src) o n) :
    (memoryWrite m d v).size = m.size ∧
    mem (memoryWrite m d v) = fun i => if d ≤ i ∧ i < d + n then mem src (o + (i-d)) else mem m i := by
  have sz : v.size = n := by rw [← length_bytes, hv, len_at]
  obtain ⟨a,b⟩ := write (v := v) (by rwa [sz] : Fits m d _)
  refine ⟨a, ?_⟩
  rw [b, sz]
  funext i
  split
  · rw [mem, hv, List.getD_eq_getElem?_getD, get_at, ite_eq_left (by omega), mem_mod]; rfl
  · rfl

end Osaka
