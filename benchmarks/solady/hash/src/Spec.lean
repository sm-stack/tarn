-- SPDX-License-Identifier: MIT
/- That each method of Main.lean returns the hash of exactly the bytes that its
   name says, on the arguments that a caller encodes as Solidity does. The hash
   is a parameter of Tarn's model, so nothing is said here of KECCAK256. -/
import Statements
import Given

namespace Hash
open Tarn hiding dispatch
open Tarn.Tx SolidityABI

/-- The bytes from `first` up to `last`, or up to their end if that comes
    first. There are none where `last` is no higher than `first`. -/
def cut (bs : List Nat) (first last : Nat) : List Nat := (bs.drop first).take (last - first)

/-! ### The source -/

theorem ofWords_exact (ws : List Nat) (cd : TxCall) (s : Own) :
    ofWords ws cd s = .pure (Word256.ofNat (cd.chain.hash (wordsBytes ws) % W)) s := rfl

theorem whole_exact (b : CallBytes) (cd : TxCall) (s : Own) :
    whole b cd s = if b.len < 2^64 then .pure (Word256.ofNat (cd.chain.hash (bytesAt cd.data b.off b.len) % W)) s
      else .reverts [] := by
  unfold whole
  show Run.bind (View.toTx (View.need (decide (b.len < 2^64)) >>= _) cd s) _ = _
  by_cases h : b.len < 2^64
  · rw [decide_eq_true h, ite_eq_left h]
    rfl
  · rw [decide_eq_false h, ite_eq_right h]; rfl

private theorem cut_at (f : Nat → Nat) (o n first last : Nat) (le : first ≤ last) (hi : last ≤ n) :
    bytesAt f (o + first) (last - first) = cut (bytesAt f o n) first last := by
  unfold cut
  obtain ⟨d,rfl⟩ : ∃ d, n = first + d := ⟨n - first,by omega⟩
  rw [Kernel.bytesAt_add, List.drop_left' (Kernel.bytesAt_length ..), Kernel.bytesAt_take _ _ (by omega)]

/-- `last` is not past the end. -/
theorem between_exact (b : CallBytes) (first last : U256) (cd : TxCall) (s : Own) (small : b.len < 2^64)
    (room : b.off + b.len < 2^256) (hi : last.val ≤ b.len) :
    between b first last cd s =
      .pure (Word256.ofNat (cd.chain.hash (cut (bytesAt cd.data b.off b.len) first.val last.val) % W)) s := by
  unfold between
  by_cases h : last ≤ first
  · have h' : last.val ≤ first.val := h
    rw [ite_eq_left h, show cut _ first.val last.val = [] by simp [cut, Nat.sub_eq_zero_of_le h']]
    rfl
  · have h' : first.val < last.val := Nat.lt_of_not_le h
    have a : wadd b.off first.val = b.off + first.val := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) room)
    have c : wsub last.val first.val = last.val - first.val := by
      have := last.bound
      unfold wsub
      omega
    rw [ite_eq_right h]
    show whole _ cd s = _
    rw [whole_exact, a, c, ite_eq_left (by show last.val - first.val < 2^64; omega)]
    show RunWith.pure _ s = _
    rw [cut_at _ _ b.len _ _ (Nat.le_of_lt h') hi]

theorem part_exact (b : CallBytes) (first last : U256) (cd : TxCall) (s : Own) (small : b.len < 2^64)
    (room : b.off + b.len < 2^256) :
    part b first last cd s =
      .pure (Word256.ofNat (cd.chain.hash (cut (bytesAt cd.data b.off b.len) first.val last.val) % W)) s := by
  have fits : (Word256.ofNat b.len : U256).val = b.len := Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))
  by_cases h : b.len < last.val
  · have e : part b first last cd s = between b first (Word256.ofNat b.len) cd s := by
      unfold part
      simp only [h, ite_true]
    rw [e, between_exact b first _ cd s small room (by rw [fits]; exact Nat.le_refl _), fits]
    congr 4
    unfold cut
    rw [List.take_of_length_le (i := b.len - _) (by simp [Kernel.bytesAt_length]),
      List.take_of_length_le (i := last.val - _) (by simp [Kernel.bytesAt_length]; omega)]
  · have e : part b first last cd s = between b first last cd s := by
      unfold part
      simp only [h, ite_false]
    rw [e, between_exact b first last cd s small room (Nat.le_of_not_lt h)]

theorem rest_exact (b : CallBytes) (first : U256) (cd : TxCall) (s : Own) (small : b.len < 2^64)
    (room : b.off + b.len < 2^256) :
    rest b first cd s = .pure (Word256.ofNat (cd.chain.hash ((bytesAt cd.data b.off b.len).drop first.val) % W)) s := by
  have fits : (Word256.ofNat b.len : U256).val = b.len := Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))
  unfold rest
  rw [between_exact b first _ cd s small room (by rw [fits]; exact Nat.le_refl _), fits]
  congr 4
  unfold cut
  rw [List.take_of_length_le (by simp [Kernel.bytesAt_length])]

theorem same_exact (a : Bytes32) (b : CallBytes) (cd : TxCall) (s : Own) :
    same a b cd s = .pure (decide (b.len = 32 ∧ bytesAt cd.data b.off 32 = bytesOf 32 a.val)) s := by
  have key : cd.toCall.word b.off = a.val ↔ bytesAt cd.data b.off 32 = bytesOf 32 a.val := by
    rw [Kernel.bytesAt_word]
    refine ⟨fun h => by rw [← h]; rfl,fun h => ?_⟩
    have := congrArg (beNat · 0) h
    simp only [Kernel.beNat_bytesOf] at this
    exact (Nat.mod_eq_of_lt (cd.toCall.word_lt b.off)).symm.trans (this.trans (Nat.mod_eq_of_lt a.bound))
  unfold same
  show (if b.len = 32 ∧ cd.toCall.word b.off = a.val then (pure true : Tx Bool) else pure false) cd s = _
  simp only [key]
  split <;> rename_i h
  · rw [decide_eq_true h]; rfl
  · rw [decide_eq_false h]; rfl

/-! ### The runtime -/

/-- `cast sig` prints the same. -/
theorem selectors : dispatch.methods.map (·.selector) =
    [0xd8389dc5,0x412f9cac,0xd28d221c,0x603c4a06,0x0a83ffe7,0xbb8c5c90,0x7ae42198,0x72174b65,0x3d06dcc2,0xa9444e09,
     0x54ea8619,0xde037a66,0x13c64595,0x2b4fb566,0x1d5acd82,0xb470ef9c,0xb757024d,0x00d07523,0xb263a636,0xaa1e84de,
     0xd831f853,0xfae6362d,0x9a3a7746,0x07283091,0xa9ebe2d3,0xcfe72f32,0xaba0456d] := rfl

/-- What a method does whose arguments are the words `xs` and which hashes them. -/
private theorem invoked_words {m : External.Method} {xs : List Bytes32} (cd : TxCall) (s : Own)
    (params : m.params = xs.map fun _ => .bytes32)
    (runs : ∀ c, External.run (m.handler c (params ▸ Given.all xs)) = (ofWords (xs.map (·.val)) >>= fun a => pure [a.val])) :
    External.invoked m (xs.map fun x => Given.digest x.val) cd (External.input m (xs.map fun x => Given.digest x.val) cd) s =
      Run.returns [cd.chain.hash (wordsBytes (xs.map (·.val))) % W] s := by
  obtain ⟨sel,ps,handler,pay⟩ := m
  cases params
  show External.run (handler _ (ABI.argsAt _ _ _ _)) _ s = _
  rw [Given.decode, runs]
  show RunWith.pure [_ % W % W] s = _
  rw [Nat.mod_mod]
  rfl

private theorem words_method (xs : List Bytes32) (i : Nat) (len : xs.length = i + 1) (few : i < 14) :
    ∃ params : (dispatch.methods[i]'(Nat.lt_trans few (by decide))).params = xs.map fun _ => .bytes32,
      ∀ c, External.run ((dispatch.methods[i]'(Nat.lt_trans few (by decide))).handler c (params ▸ Given.all xs)) =
        (ofWords (xs.map (·.val)) >>= fun a => pure [a.val]) := by
  match i, xs, len, few with
  | 0, [a], _, _ => exact ⟨rfl,fun _ => rfl⟩
  | 1, [a,b], _, _ => exact ⟨rfl,fun _ => rfl⟩
  | 2, [a,b,c], _, _ => exact ⟨rfl,fun _ => rfl⟩
  | 3, [a,b,c,d], _, _ => exact ⟨rfl,fun _ => rfl⟩
  | 4, [a,b,c,d,e], _, _ => exact ⟨rfl,fun _ => rfl⟩
  | 5, [a,b,c,d,e,f], _, _ => exact ⟨rfl,fun _ => rfl⟩
  | 6, [a,b,c,d,e,f,g], _, _ => exact ⟨rfl,fun _ => rfl⟩
  | 7, [a,b,c,d,e,f,g,h], _, _ => exact ⟨rfl,fun _ => rfl⟩
  | 8, [a,b,c,d,e,f,g,h,i], _, _ => exact ⟨rfl,fun _ => rfl⟩
  | 9, [a,b,c,d,e,f,g,h,i,j], _, _ => exact ⟨rfl,fun _ => rfl⟩
  | 10, [a,b,c,d,e,f,g,h,i,j,k], _, _ => exact ⟨rfl,fun _ => rfl⟩
  | 11, [a,b,c,d,e,f,g,h,i,j,k,l], _, _ => exact ⟨rfl,fun _ => rfl⟩
  | 12, [a,b,c,d,e,f,g,h,i,j,k,l,m], _, _ => exact ⟨rfl,fun _ => rfl⟩
  | 13, [a,b,c,d,e,f,g,h,i,j,k,l,m,n], _, _ => exact ⟨rfl,fun _ => rfl⟩

/-- `hash` of one to fourteen words: the bytes of one after another. -/
theorem hash_words (xs : List Bytes32) (i : Nat) (len : xs.length = i + 1) (few : i < 14)
    (canonical : ABI.Canonical (dispatch.methods[i]'(Nat.lt_trans few (by decide))) (xs.map fun x => Given.digest x.val))
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input (dispatch.methods[i]'(Nat.lt_trans few (by decide))) (xs.map fun x => Given.digest x.val) cd) s
      Verified.code (.returns [cd.chain.hash (wordsBytes (xs.map (·.val))) % W] s) := by
  have run := Verified.encodedCall (List.getElem_mem (Nat.lt_trans few (by decide))) canonical cd s (.inr free)
  obtain ⟨params,runs⟩ := words_method xs i len few
  exact Eq.mp (congrArg (EVM.Runs _ s Verified.code) (invoked_words cd s params runs)) run
/-! What a call brings that gives some bytes first. -/

private theorem count_lt {v : AbiValue} {vs : List AbiValue} {ps : List ABI.AbiParam} {e : Option AbiType} {l : Bool}
    (h : ABI.Valid (.tail e l :: ps) (v :: vs)) : ABI.count v < 2^256 := h.1.range.2.1

/-- The bytes `b` lie where the decoder of a method finds its first argument. -/
private theorem first_bytes {m : External.Method} {ps : List ABI.AbiParam} {b : ByteArray} {vs : List AbiValue}
    (params : m.params = .tail none false :: ps) (canonical : ABI.Canonical m (.bytes b :: vs)) (cd : TxCall) :
    bytesAt (External.input m (.bytes b :: vs) cd).data (36 + 32 * ABI.width m.params) b.size = Given.bytes b := by
  obtain ⟨sel,qs,handler,pay⟩ := m
  cases params
  exact Given.bytes_at (count_lt canonical.valid) (canonical.layout cd.chain cd.value).2.2.2.1.1

private theorem answered {x : Tx Bytes32} {cd : TxCall} {s : Own} {n : Nat} (h : x cd s = .pure (Word256.ofNat (n % W)) s) :
    (x >>= fun a => pure [a.val] : Tx (List Nat)) cd s = Run.returns [n % W] s := by
  show Run.bind (x cd s) _ = _
  rw [h]
  exact congrArg (fun r => RunWith.pure [r] s) (Nat.mod_mod _ _)

/-- `hash` and `hashCalldata` of some bytes. -/
theorem hash_bytes (m : External.Method) (h : m = dispatch.methods[19] ∨ m = dispatch.methods[22]) (b : ByteArray)
    (small : b.size < 2^64) (canonical : ABI.Canonical m [.bytes b]) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input m [.bytes b] cd) s Verified.code (.returns [cd.chain.hash (Given.bytes b) % W] s) := by
  have mem : m ∈ dispatch.methods := by rcases h with rfl | rfl <;> exact List.getElem_mem _
  have run := Verified.encodedCall mem canonical cd s (.inr free)
  have params : m.params = [.tail none false] := by rcases h with rfl | rfl <;> rfl
  have lies := first_bytes params canonical cd
  refine Eq.mp (congrArg (EVM.Runs _ s Verified.code) ?_) run
  have e : External.invoked m [.bytes b] cd (External.input m [.bytes b] cd) s =
      (whole ⟨36 + 32,b.size⟩ >>= fun a => pure [a.val] : Tx (List Nat)) (External.input m [.bytes b] cd) s := by
    rcases h with rfl | rfl <;>
      exact Given.taken (36+32,b.size) (fun b => whole b >>= fun a => pure [a.val]) small _ _
  refine e.trans (answered ?_)
  rw [whole_exact, ite_eq_left small]
  rw [params] at lies
  exact congrArg (fun bs => RunWith.pure (Word256.ofNat (cd.chain.hash bs % W)) s) lies

/-- `hash` and `hashCalldata` of the bytes from `first` up to `last`. -/
theorem hash_part (m : External.Method) (h : m = dispatch.methods[17] ∨ m = dispatch.methods[20]) (b : ByteArray)
    (first last : U256) (small : b.size < 2^64) (canonical : ABI.Canonical m [.bytes b,.num first.val,.num last.val])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input m [.bytes b,.num first.val,.num last.val] cd) s Verified.code
      (.returns [cd.chain.hash (cut (Given.bytes b) first.val last.val) % W] s) := by
  have mem : m ∈ dispatch.methods := by rcases h with rfl | rfl <;> exact List.getElem_mem _
  have run := Verified.encodedCall mem canonical cd s (.inr free)
  have params : m.params = [.tail none false,.uint256,.uint256] := by rcases h with rfl | rfl <;> rfl
  have lies := first_bytes params canonical cd
  refine Eq.mp (congrArg (EVM.Runs _ s Verified.code) ?_) run
  have e : External.invoked m [.bytes b,.num first.val,.num last.val] cd (External.input m [.bytes b,.num first.val,.num last.val] cd) s =
      (part ⟨36 + 96,b.size⟩ first last >>= fun a => pure [a.val] : Tx (List Nat)) (External.input m [.bytes b,.num first.val,.num last.val] cd) s := by
    have a := Given.word_value 1 (96 + ABI.AbiParam.tailSize (.tail none false) (.bytes b)) first
    have c := Given.word_value 2 (96 + ABI.AbiParam.tailSize (.tail none false) (.bytes b) + 0) last
    rcases h with rfl | rfl <;>
      exact (Given.taken (36+96,b.size) (fun b => part b _ _ >>= fun a => pure [a.val]) small _ _).trans
        (congrFun (congrFun (congr (congrArg (fun x y => (part ⟨36 + 96,b.size⟩ x y >>= fun a => pure [a.val] : Tx (List Nat))) a) c) _) _)
  refine e.trans (answered ?_)
  rw [part_exact _ _ _ _ _ small (by show 36 + 96 + b.size < 2^256; omega)]
  rw [params] at lies
  exact congrArg (fun bs => RunWith.pure (Word256.ofNat (cd.chain.hash (cut bs first.val last.val) % W)) s) lies

/-- `hash` and `hashCalldata` of the bytes from `first` on. -/
theorem hash_from (m : External.Method) (h : m = dispatch.methods[18] ∨ m = dispatch.methods[21]) (b : ByteArray)
    (first : U256) (small : b.size < 2^64) (canonical : ABI.Canonical m [.bytes b,.num first.val])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input m [.bytes b,.num first.val] cd) s Verified.code
      (.returns [cd.chain.hash ((Given.bytes b).drop first.val) % W] s) := by
  have mem : m ∈ dispatch.methods := by rcases h with rfl | rfl <;> exact List.getElem_mem _
  have run := Verified.encodedCall mem canonical cd s (.inr free)
  have params : m.params = [.tail none false,.uint256] := by rcases h with rfl | rfl <;> rfl
  have lies := first_bytes params canonical cd
  refine Eq.mp (congrArg (EVM.Runs _ s Verified.code) ?_) run
  have e : External.invoked m [.bytes b,.num first.val] cd (External.input m [.bytes b,.num first.val] cd) s =
      (rest ⟨36 + 64,b.size⟩ first >>= fun a => pure [a.val] : Tx (List Nat)) (External.input m [.bytes b,.num first.val] cd) s := by
    have a := Given.word_value 1 (64 + ABI.AbiParam.tailSize (.tail none false) (.bytes b)) first
    rcases h with rfl | rfl <;>
      exact (Given.taken (36+64,b.size) (fun b => rest b _ >>= fun a => pure [a.val]) small _ _).trans
        (congrFun (congrFun (congrArg (fun x => (rest ⟨36 + 64,b.size⟩ x >>= fun a => pure [a.val] : Tx (List Nat))) a) _) _)
  refine e.trans (answered ?_)
  rw [rest_exact _ _ _ _ small (by show 36 + 64 + b.size < 2^256; omega)]
  rw [params] at lies
  exact congrArg (fun bs => RunWith.pure (Word256.ofNat (cd.chain.hash (bs.drop first.val) % W)) s) lies

/-- `hash` of an array: its elements one after another, without their number. -/
theorem hash_array (xs : List Bytes32) (small : xs.length < 2^59)
    (canonical : ABI.Canonical dispatch.methods[14] [Given.words xs]) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[14] [Given.words xs] cd) s Verified.code
      (.returns [cd.chain.hash (wordsBytes (xs.map (·.val))) % W] s) := by
  have run := Verified.encodedCall (List.getElem_mem _) canonical cd s (.inr free)
  have lies := (Given.words_bytes (off := 32) (xs := xs) (Place.given canonical cd.chain cd.value (cd := External.input _ _ cd) rfl).1).1
  refine Eq.mp (congrArg (EVM.Runs _ s Verified.code) ?_) run
  have size : wshl 5 (ABI.count (Given.words xs)) = 32 * xs.length := by
    rw [Given.words_count]
    unfold wshl
    rw [ite_eq_left (by decide), Nat.mod_eq_of_lt (by omega)]
    omega
  refine (Given.taken (36+32,ABI.count (Given.words xs)) (fun a => hashArray a >>= fun a => pure [a.val])
    (by rw [Given.words_count]; show xs.length < 2^64; omega) _ s).trans ?_
  show (whole ⟨36 + 32,wshl 5 (ABI.count (Given.words xs))⟩ >>= fun a => pure [a.val] : Tx (List Nat)) _ s = _
  refine answered ?_
  rw [size, whole_exact, ite_eq_left (by show 32 * xs.length < 2^64; omega)]
  exact congrArg (fun bs => RunWith.pure (Word256.ofNat (cd.chain.hash bs % W)) s) lies

/-- Both `eq`: whether the bytes are the 32 of the word. -/
theorem eq_iff (m : External.Method) (vs : List AbiValue) (a : Bytes32) (b : ByteArray)
    (h : (m = dispatch.methods[15] ∧ vs = [Given.digest a.val,.bytes b]) ∨ (m = dispatch.methods[16] ∧ vs = [.bytes b,Given.digest a.val]))
    (small : b.size < 2^64) (canonical : ABI.Canonical m vs) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input m vs cd) s Verified.code
      (.returns [if Given.bytes b = bytesOf 32 a.val then 1 else 0] s) := by
  have mem : m ∈ dispatch.methods := by rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact List.getElem_mem _
  have run := Verified.encodedCall mem canonical cd s (.inr free)
  have lies : bytesAt (External.input m vs cd).data 100 b.size = Given.bytes b := by
    have at_ := (canonical.layout cd.chain cd.value).2.2.2.1
    have valid := canonical.valid
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Given.bytes_at (off := 64) (valid.2.1.range.2.1) at_.2.1
    · exact Given.bytes_at (off := 64) (valid.1.range.2.1) at_.1
  refine Eq.mp (congrArg (EVM.Runs _ s Verified.code) ?_) run
  have e : External.invoked m vs cd (External.input m vs cd) s =
      (same a ⟨100,b.size⟩ >>= fun r => pure [boolWord r] : Tx (List Nat)) (External.input m vs cd) s := by
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (Given.taken (100,b.size) (fun b => same _ b >>= fun r => pure [boolWord r]) small _ _).trans (congrFun (congrFun
        (congrArg (fun x => (same x ⟨100,b.size⟩ >>= fun r => pure [boolWord r] : Tx (List Nat))) (Given.digest_value 0 64 a)) _) _)
    · exact (Given.taken (100,b.size) (fun b => same _ b >>= fun r => pure [boolWord r]) small _ _).trans (congrFun (congrFun
        (congrArg (fun x => (same x ⟨100,b.size⟩ >>= fun r => pure [boolWord r] : Tx (List Nat)))
          (Given.digest_value 1 (64 + ABI.AbiParam.tailSize (.tail none false) (.bytes b)) a)) _) _)
  refine e.trans ?_
  show Run.bind (same a ⟨100,b.size⟩ _ s) _ = _
  rw [same_exact]
  have same : (b.size = 32 ∧ bytesAt (External.input m vs cd).data 100 32 = bytesOf 32 a.val) ↔ Given.bytes b = bytesOf 32 a.val := by
    constructor
    · rintro ⟨size,eq⟩
      rw [← lies, size]
      exact eq
    · intro eq
      have size : b.size = 32 := by rw [← Given.bytes_length, eq, Kernel.bytesOf_length]
      exact ⟨size,by rw [← eq, ← lies, size]⟩
  show RunWith.pure [boolWord (decide _)] s = _
  simp only [same]
  split <;> rename_i h
  · rw [decide_eq_true h]; rfl
  · rw [decide_eq_false h]; rfl

/-- `eq` compares with one word and with nothing longer or shorter, so equal
    bytes are the same word. -/
theorem words_differ {a b : Bytes32} (h : bytesOf 32 a.val = bytesOf 32 b.val) : a = b := by
  have := congrArg (beNat · 0) h
  simp only [Kernel.beNat_bytesOf] at this
  obtain ⟨a,la⟩ := a
  obtain ⟨b,lb⟩ := b
  congr 1
  exact (Nat.mod_eq_of_lt la).symm.trans (this.trans (Nat.mod_eq_of_lt lb))

/-- info: 'Hash.hash_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hash_words

/-- info: 'Hash.hash_bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hash_bytes

/-- info: 'Hash.hash_part' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hash_part

/-- info: 'Hash.hash_from' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hash_from

/-- info: 'Hash.hash_array' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hash_array

/-- info: 'Hash.eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms eq_iff


/-! ### The SHA2-256 overloads

The model uses the chain's reply at address 2. The entry forwards exactly the
requested bytes and reverts without data if that call fails. -/

def hashed (cd : TxCall) (s : Own) (bs : List Nat) : Run :=
  match precompileWord cd.toCall .sha256 bs with
  | some w => .returns [w % W] s
  | none => .reverts []

private def ends (cd : TxCall) (s : Own) (x : Tx Bytes32) : Run :=
  (x >>= fun a => pure [a.val] : Tx (List Nat)) cd s

private theorem word_ends (cd : TxCall) (s : Own) (b : Bytes32) :
    ends cd s (sha2Word b) = hashed cd s (bytesOf 32 b.val) := by
  unfold ends sha2Word hashed
  change Run.bind (Run.bind (Tx.precompile .sha256 [b.val] cd s) _) _ = _
  rw [Tx.precompile, wordsBytes, wordsBytes, List.append_nil]
  cases precompileWord cd.toCall .sha256 (bytesOf 32 b.val) <;> rfl

private theorem slice_ends (cd : TxCall) (s : Own) (b : CallBytes) :
    ends cd s (sha2All b) = hashed cd s (bytesAt cd.data b.off b.len) := by
  unfold ends sha2All hashed
  change Run.bind (Run.bind (Tx.precompileSlice .sha256 b.off b.len cd s) _) _ = _
  rw [Tx.precompileSlice]
  cases precompileWord cd.toCall .sha256 (bytesAt cd.data b.off b.len) <;> rfl

/-- `last` is not past the end. -/
private theorem between_ends (cd : TxCall) (own : Own) (b : CallBytes) (first last : Nat)
    (room : b.off + b.len < W) (hi : last ≤ b.len) :
    ends cd own (sha2Between b first last) = hashed cd own (cut (bytesAt cd.data b.off b.len) first last) := by
  unfold sha2Between
  rw [slice_ends]
  by_cases h : first < last
  · have a : wadd b.off first = b.off + first := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) room)
    have c : wsub last first = last - first := by unfold wsub W at *; omega
    simp only [h, ite_true, a, c]
    rw [cut_at _ _ b.len _ _ (Nat.le_of_lt h) hi]
  · simp only [h, ite_false]
    rw [show cut _ first last = [] by simp [cut, Nat.sub_eq_zero_of_le (Nat.le_of_not_lt h)]]
    rfl

private theorem part_ends (cd : TxCall) (own : Own) (b : CallBytes) (first last : U256) (room : b.off + b.len < W) :
    ends cd own (sha2Part b first last) =
      hashed cd own (cut (bytesAt cd.data b.off b.len) first.val last.val) := by
  unfold sha2Part
  by_cases h : b.len < last.val
  · rw [Nat.min_eq_left (Nat.le_of_lt h)]
    rw [between_ends cd own b _ _ room (Nat.le_refl _)]
    congr 1
    unfold cut
    rw [List.take_of_length_le (i := b.len - _) (by simp [Kernel.bytesAt_length]),
      List.take_of_length_le (i := last.val - _) (by simp [Kernel.bytesAt_length]; omega)]
  · rw [Nat.min_eq_right (Nat.le_of_not_lt h)]
    exact between_ends cd own b _ _ room (Nat.le_of_not_lt h)

private theorem rest_ends (cd : TxCall) (own : Own) (b : CallBytes) (first : U256) (room : b.off + b.len < W) :
    ends cd own (sha2From b first) = hashed cd own ((bytesAt cd.data b.off b.len).drop first.val) := by
  unfold sha2From
  rw [between_ends cd own b _ _ room (Nat.le_refl _)]
  congr 1
  unfold cut
  rw [List.take_of_length_le (by simp [Kernel.bytesAt_length])]

theorem sha2_word (b : Bytes32) (canonical : ABI.Canonical dispatch.methods[23] [Given.digest b.val])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[23] [Given.digest b.val] cd) s Verified.code
      (hashed cd s (bytesOf 32 b.val)) := by
  have run := Verified.encodedCall (List.getElem_mem _) canonical cd s (.inr free)
  refine Eq.mp (congrArg (EVM.Runs _ s Verified.code) ?_) run
  let call := External.input dispatch.methods[23] [Given.digest b.val] cd
  exact (congrArg (fun x => ends call s (sha2Word x)) (Given.digest_value 0 32 b)).trans
    (word_ends call s b)

theorem sha2_all (b : ByteArray) (small : b.size < 2^64)
    (canonical : ABI.Canonical dispatch.methods[26] [.bytes b])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[26] [.bytes b] cd) s Verified.code
      (hashed cd s (Given.bytes b)) := by
  have run := Verified.encodedCall (List.getElem_mem _) canonical cd s (.inr free)
  refine Eq.mp (congrArg (EVM.Runs _ s Verified.code) ?_) run
  let call := External.input dispatch.methods[26] [.bytes b] cd
  have lies : bytesAt call.data (36 + 32) b.size = Given.bytes b :=
    first_bytes (m := dispatch.methods[26]) rfl canonical cd
  refine (Given.taken (36+32,b.size) (fun b => sha2All b >>= fun a => pure [a.val]) small call s).trans ?_
  exact (slice_ends call s ⟨36+32,b.size⟩).trans (congrArg (hashed cd s) lies)

theorem sha2_part (b : ByteArray) (first last : U256) (small : b.size < 2^64)
    (canonical : ABI.Canonical dispatch.methods[24] [.bytes b,.num first.val,.num last.val])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[24] [.bytes b,.num first.val,.num last.val] cd) s Verified.code
      (hashed cd s (cut (Given.bytes b) first.val last.val)) := by
  have run := Verified.encodedCall (List.getElem_mem _) canonical cd s (.inr free)
  refine Eq.mp (congrArg (EVM.Runs _ s Verified.code) ?_) run
  let call := External.input dispatch.methods[24] [.bytes b,.num first.val,.num last.val] cd
  have lies : bytesAt call.data (36 + 96) b.size = Given.bytes b :=
    first_bytes (m := dispatch.methods[24]) rfl canonical cd
  have room : 36 + 96 + b.size < W := by unfold W; omega
  have a := Given.word_value 1 (96 + ABI.AbiParam.tailSize (.tail none false) (.bytes b)) first
  have c := Given.word_value 2 (96 + ABI.AbiParam.tailSize (.tail none false) (.bytes b) + 0) last
  refine (Given.taken (36+96,b.size) (fun b => sha2Part b _ _ >>= fun a => pure [a.val]) small call s).trans ?_
  refine (congr (congrArg (fun x y => ends call s (sha2Part ⟨36+96,b.size⟩ x y)) a) c).trans ?_
  exact (part_ends call s ⟨36+96,b.size⟩ first last room).trans
    (congrArg (fun bs => hashed cd s (cut bs first.val last.val)) lies)

theorem sha2_from (b : ByteArray) (first : U256) (small : b.size < 2^64)
    (canonical : ABI.Canonical dispatch.methods[25] [.bytes b,.num first.val])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[25] [.bytes b,.num first.val] cd) s Verified.code
      (hashed cd s ((Given.bytes b).drop first.val)) := by
  have run := Verified.encodedCall (List.getElem_mem _) canonical cd s (.inr free)
  refine Eq.mp (congrArg (EVM.Runs _ s Verified.code) ?_) run
  let call := External.input dispatch.methods[25] [.bytes b,.num first.val] cd
  have lies : bytesAt call.data (36 + 64) b.size = Given.bytes b :=
    first_bytes (m := dispatch.methods[25]) rfl canonical cd
  have room : 36 + 64 + b.size < W := by unfold W; omega
  have a := Given.word_value 1 (64 + ABI.AbiParam.tailSize (.tail none false) (.bytes b)) first
  refine (Given.taken (36+64,b.size) (fun b => sha2From b _ >>= fun a => pure [a.val]) small call s).trans ?_
  refine (congrArg (fun x => ends call s (sha2From ⟨36+64,b.size⟩ x)) a).trans ?_
  exact (rest_ends call s ⟨36+64,b.size⟩ first room).trans
    (congrArg (fun bs : List Nat => hashed cd s (bs.drop first.val)) lies)

/-- info: 'Hash.sha2_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sha2_word

/-- info: 'Hash.sha2_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sha2_all

/-- info: 'Hash.sha2_part' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sha2_part

/-- info: 'Hash.sha2_from' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sha2_from

end Hash
