-- SPDX-License-Identifier: MIT
/- That the methods of Main.lean ask ecrecover about exactly the signature that
   the caller gave, in each of its forms, and hash the bytes that EIP-191 names.
   The hash and the answer of ecrecover are parameters of Tarn's model, so
   nothing is said here of KECCAK256 or of the curve. -/
import Statements
import Given

namespace Ecdsa
open Tarn hiding dispatch
open Tarn.Tx SolidityABI

/-! ### What the answers are made of -/

/-- The bytes of a number that is as long as they are, the highest first. -/
abbrev num (bs : List Nat) : Nat := beNat bs 0

/-- The `v`, `r` and `s` of a signature: of 65 bytes `r`, `s` and `v`, and of 64
    as in ERC-2098, where the highest bit of `s` says whether `v` is 28. There
    is no other length. -/
def signature (bs : List Nat) : Option (Nat × Nat × Nat) :=
  if bs.length = 64 then some (num (bs.drop 32) / 2^255 + 27, num (bs.take 32), num (bs.drop 32) % 2^255)
  else if bs.length = 65 then some (num (bs.drop 64), num (bs.take 32), num ((bs.drop 32).take 32))
  else none

/-- What ecrecover says of a hash and a signature: none where the call fails,
    and 0 where nobody signed. -/
def recovered (cd : TxCall) (hash : Nat) (sig : Nat × Nat × Nat) : Option Nat :=
  precompileWord cd.toCall .ecRecover (wordsBytes [hash,sig.1,sig.2.1,sig.2.2])

/-- The end of `recover`. -/
def signed (cd : TxCall) (s : Own) (hash : Nat) : Option (Nat × Nat × Nat) → Run
  | none => .reverts InvalidSignature
  | some sig => match recovered cd hash sig with
    | none => .reverts []
    | some who => if who = 0 then .reverts InvalidSignature else .returns [who % 2^160] s

/-- The end of `tryRecover`. -/
def trySigned (cd : TxCall) (s : Own) (hash : Nat) : Option (Nat × Nat × Nat) → Run
  | none => .returns [0] s
  | some sig => match recovered cd hash sig with
    | none => .reverts []
    | some who => .returns [who % 2^160] s

/-- The decimal digits of a number in ASCII. -/
def decimal (n : Nat) : List Nat := if n < 10 then [48 + n] else decimal (n / 10) ++ [48 + n % 10]

/-- "\x19Ethereum Signed Message:\n" -/
def magic : List Nat :=
  [0x19,0x45,0x74,0x68,0x65,0x72,0x65,0x75,0x6d,0x20,0x53,0x69,0x67,
   0x6e,0x65,0x64,0x20,0x4d,0x65,0x73,0x73,0x61,0x67,0x65,0x3a,0x0a]

/-- The `v` and `s` of the same signature with the lower `s`. -/
def lower (v s : Nat) : Nat × Nat := if s < HALF_N_PLUS_1 then (v,s) else (wxor v 7,wsub N s)

/-- The bytes that `canonicalHash` hashes of a signature. -/
def canonicalBytes (sig : Nat × Nat × Nat) : List Nat :=
  bytesOf 32 sig.2.1 ++ bytesOf 32 (lower sig.1 sig.2.2).2 ++ bytesOf 1 (lower sig.1 sig.2.2).1

/-! ### Facts about them -/

/-- The short form says the same as the long one. -/
theorem short_is_long (r s v : Nat) (hr : r < 2^256) (hs : s < 2^255) (hv : v = 27 ∨ v = 28) :
    signature (bytesOf 32 r ++ bytesOf 32 ((v - 27) * 2^255 + s)) = signature (bytesOf 32 r ++ bytesOf 32 s ++ bytesOf 1 v) := by
  have nums (n : Nat) (h : n < 2^256) : num (bytesOf 32 n) = n := (Kernel.beNat_bytesOf 32 n).trans (Nat.mod_eq_of_lt h)
  have one : num (bytesOf 1 v) = v := (Kernel.beNat_bytesOf 1 v).trans (Nat.mod_eq_of_lt (by omega))
  have l (n : Nat) : (bytesOf 32 n).length = 32 := Kernel.bytesOf_length 32 n
  have a : signature (bytesOf 32 r ++ bytesOf 32 ((v - 27) * 2^255 + s)) = some (v,r,s) := by
    unfold signature
    rw [ite_eq_left (by rw [List.length_append, l, l]), List.drop_left' (l r), List.take_left' (l r), nums r hr,
      nums _ (by rcases hv with rfl | rfl <;> omega)]
    have hi : ((v - 27) * 2^255 + s) / 2^255 + 27 = v := by rcases hv with rfl | rfl <;> omega
    have lo : ((v - 27) * 2^255 + s) % 2^255 = s := by rcases hv with rfl | rfl <;> omega
    rw [hi, lo]
  have b : signature (bytesOf 32 r ++ bytesOf 32 s ++ bytesOf 1 v) = some (v,r,s) := by
    unfold signature
    have len : (bytesOf 32 r ++ bytesOf 32 s ++ bytesOf 1 v).length = 65 := by
      simp only [List.length_append, Kernel.bytesOf_length]
    have both : (bytesOf 32 r ++ bytesOf 32 s).length = 64 := by rw [List.length_append, l, l]
    rw [len, ite_eq_right (by decide), ite_eq_left rfl, List.drop_left' both, one, List.append_assoc, List.take_left' (l r),
      List.drop_left' (l r), List.take_left' (l s), nums r hr, nums s (by omega)]
  rw [a, b]

/-- The lower `s` is lower, and that of the other form of a signature is the same. -/
theorem lower_low {v s : Nat} (hs : s < N) : (lower v s).2 < HALF_N_PLUS_1 := by
  unfold lower
  split
  · assumption
  · rename_i h
    show wsub N s < _
    unfold wsub
    unfold HALF_N_PLUS_1 at h ⊢
    unfold N at hs ⊢
    omega

theorem canonical_same (v r s : Nat) (hv : v = 27 ∨ v = 28) (pos : 0 < s) (hs : s < N) :
    canonicalBytes (55 - v,r,N - s) = canonicalBytes (v,r,s) := by
  have e : lower (55 - v) (N - s) = lower v s := by
    unfold lower wsub
    unfold N at hs ⊢
    unfold HALF_N_PLUS_1
    by_cases h : s < 0x7fffffffffffffffffffffffffffffff5d576e7357a4501ddfe92f46681b20a1
    · rw [ite_eq_right (by omega), ite_eq_left h]
      congr 1
      · rcases hv with rfl | rfl <;> decide
      · omega
    · rw [ite_eq_left (by omega), ite_eq_right h]
      congr 1
      · rcases hv with rfl | rfl <;> decide
      · omega
  unfold canonicalBytes
  rw [e]

/-! ### The source -/

private theorem short_v (vs : Nat) (h : vs < 2^256) : vOf vs = vs / 2^255 + 27 := by
  unfold vOf wadd wshr
  rw [ite_eq_left (by decide)]
  omega

private theorem short_s (vs : Nat) : sOf vs = vs % 2^255 := by
  unfold sOf wshr wshl
  rw [ite_eq_left (by decide), ite_eq_left (by decide)]
  omega

private theorem recover_exact (h v r s : Nat) (cd : TxCall) (own : Own) :
    Tx.recover h v r s cd own = match recovered cd h (v,r,s) with
      | none => .reverts []
      | some w => .pure w own := by
  have e : [h,v,r,s].flatMap wordBytes = wordsBytes [h,v,r,s] := by
    simp only [List.flatMap_cons, List.flatMap_nil, Kernel.wordBytes_eq]
    rfl
  unfold Tx.recover recovered
  rw [e]
  rfl

private theorem address_word (w : Nat) : (Address.ofWord w).val = w % 2^160 := Tarn.and_low 160 w

theorem signer_exact (h v r s : Nat) (cd : TxCall) (own : Own) :
    (signer h v r s >>= fun a => pure [a.val] : Tx (List Nat)) cd own = signed cd own h (some (v,r,s)) := by
  show Run.bind (Run.bind (Tx.recover h v r s cd own) _) _ = _
  rw [recover_exact]
  show _ = match recovered cd h (v,r,s) with | none => _ | some who => _
  cases recovered cd h (v,r,s) with
  | none => rfl
  | some w =>
    show Run.bind (Run.bind (Core.req (m := Tx) (decide (w ≠ 0)) InvalidSignature cd own) _) _ = _
    unfold Core.req
    by_cases z : w = 0
    · rw [decide_eq_false (not_not_intro z)]
      exact (ite_eq_left z).symm
    · rw [decide_eq_true z]
      refine Eq.trans ?_ (ite_eq_right z).symm
      exact congrArg (fun a => Run.returns [a] own) (address_word w)

theorem trySigner_exact (h v r s : Nat) (cd : TxCall) (own : Own) :
    (trySigner h v r s >>= fun a => pure [a.val] : Tx (List Nat)) cd own = trySigned cd own h (some (v,r,s)) := by
  show Run.bind (Run.bind (Tx.recover h v r s cd own) _) _ = _
  rw [recover_exact]
  show _ = match recovered cd h (v,r,s) with | none => _ | some who => _
  cases recovered cd h (v,r,s) with
  | none => rfl
  | some w => exact congrArg (fun a => Run.returns [a] own) (address_word w)

/-- The parts of a signature in the calldata are those of its bytes. -/
theorem parts_exact (sig : CallBytes) (cd : TxCall) (own : Own) (room : sig.off + 65 < 2^256) (len : sig.len = 64 ∨ sig.len = 65) :
    ∃ p, signature (bytesAt cd.data sig.off sig.len) = some p ∧ parts sig cd own = .pure p own := by
  have a : wadd sig.off 32 = sig.off + 32 := Nat.mod_eq_of_lt (Nat.lt_trans (by omega) room)
  have b : wadd sig.off 64 = sig.off + 64 := Nat.mod_eq_of_lt (Nat.lt_trans (by omega) room)
  have l (o n : Nat) : (bytesAt cd.data o n).length = n := Kernel.bytesAt_length ..
  have run : parts sig cd own = if sig.len = 64 then
      .pure (vOf (cd.toCall.word (sig.off + 32)),cd.toCall.word sig.off,sOf (cd.toCall.word (sig.off + 32))) own
      else .pure (wbyte 0 (cd.toCall.word (sig.off + 64)),cd.toCall.word sig.off,cd.toCall.word (sig.off + 32)) own := by
    unfold parts
    rw [a, b]
    by_cases h : sig.len = 64
    · simp only [h, ite_true]
      rfl
    · simp only [h, ite_false]
      rfl
  rcases len with h | h
  · refine ⟨_,?_,run.trans (ite_eq_left h)⟩
    unfold signature
    rw [l, ite_eq_left h, h, show 64 = 32 + 32 from rfl, Kernel.bytesAt_add, List.drop_left' (l _ _), List.take_left' (l _ _)]
    rw [short_v _ (cd.toCall.word_lt _), short_s]
    rfl
  · refine ⟨_,?_,run.trans (ite_eq_right (by omega))⟩
    have top (w : Nat) : wbyte 0 w = (bytesOf 32 w).getD 0 0 := by rw [← Kernel.wordBytes_eq]; rfl
    unfold signature
    rw [l, ite_eq_right (by omega), ite_eq_left h, h, show 65 = 32 + (32 + 1) from rfl, Kernel.bytesAt_add, List.take_left' (l _ _),
      show 64 = 32 + 32 from rfl, ← List.drop_drop, List.drop_left' (l _ _), Kernel.bytesAt_add, List.drop_left' (l _ _),
      List.take_left' (l _ _), top]
    have v : num (bytesAt cd.data (sig.off + 32 + 32) 1) = (bytesOf 32 (cd.toCall.word (sig.off + (32 + 32)))).getD 0 0 := by
      show _ = (bytesOf 32 (loadWord cd.data _)).getD 0 0
      rw [Kernel.getD_loadWord _ _ (by decide)]
      show 0 * 256 + _ = _
      rw [Nat.zero_mul, Nat.zero_add]
    rw [v]
    rfl

private theorem known_length {f : Nat → Nat} {o n : Nat} (h : ¬ (n = 64 ∨ n = 65)) : signature (bytesAt f o n) = none := by
  unfold signature
  rw [Kernel.bytesAt_length, ite_eq_right (fun e => h (.inl e)), ite_eq_right (fun e => h (.inr e))]

theorem signerOf_exact (hash : Bytes32) (sig : CallBytes) (cd : TxCall) (own : Own) (room : sig.off + 65 < 2^256) :
    (signerOf hash sig >>= fun a => pure [a.val] : Tx (List Nat)) cd own =
      signed cd own hash.val (signature (bytesAt cd.data sig.off sig.len)) := by
  show Run.bind (Run.bind (Core.req (m := Tx) (decide (sig.len = 64 ∨ sig.len = 65)) InvalidSignature cd own) _) _ = _
  unfold Core.req
  by_cases h : sig.len = 64 ∨ sig.len = 65
  · obtain ⟨p,e,run⟩ := parts_exact sig cd own room h
    rw [decide_eq_true h, e, ← signer_exact]
    show Run.bind (Run.bind (parts sig cd own) _) _ = _
    rw [run]
    rfl
  · rw [decide_eq_false h, known_length h]
    rfl

theorem trySignerOf_exact (hash : Bytes32) (sig : CallBytes) (cd : TxCall) (own : Own) (room : sig.off + 65 < 2^256) :
    (trySignerOf hash sig >>= fun a => pure [a.val] : Tx (List Nat)) cd own =
      trySigned cd own hash.val (signature (bytesAt cd.data sig.off sig.len)) := by
  unfold trySignerOf
  by_cases h : sig.len = 64 ∨ sig.len = 65
  · obtain ⟨p,e,run⟩ := parts_exact sig cd own room h
    rw [ite_eq_left h, e, ← trySigner_exact]
    show Run.bind (Run.bind (parts sig cd own) _) _ = _
    rw [run]
    rfl
  · rw [ite_eq_right h, known_length h]
    rfl

/-! ### Messages -/

private theorem digit_eq (n ten : Nat) (pos : 0 < ten) : digit n ten = [48 + n / ten % 10] := by
  have a : wadd 48 (wmod (wdiv n ten) 10) = 48 + n / ten % 10 := by
    unfold wadd wmod wdiv
    rw [ite_eq_right (by decide), ite_eq_right (by omega)]
    omega
  unfold digit
  rw [a]
  show [(48 + n / ten % 10) % 256] = _
  congr 1
  omega

private theorem decimal_low {n : Nat} (h : n < 10) : decimal n = [48 + n] := by rw [decimal, ite_eq_left h]
private theorem decimal_high {n : Nat} (h : ¬ n < 10) : decimal n = decimal (n / 10) ++ [48 + n % 10] := by
  rw [decimal, ite_eq_right h]

private theorem prefixed_eq (ds : List Nat) (b : CallBytes) (cd : TxCall) (s : Own) (small : b.len < 2^64) :
    prefixed ds b cd s =
      .pure (Word256.ofNat (cd.chain.hash (magic ++ ds ++ bytesAt cd.data b.off b.len) % W)) s := by
  have m : bytesOf 26 PREFIX = magic := by decide +kernel
  unfold prefixed
  rw [m]
  show Run.bind (View.toTx (View.need (decide (b.len < 2^64)) >>= _) cd s) _ = _
  rw [decide_eq_true small]
  rfl

/-- `toEthSignedMessageHash` of a message that is shorter than a million bytes. A
    longer one reverts. -/
theorem ethHashOf_exact (b : CallBytes) (cd : TxCall) (s : Own) :
    ethHashOf b cd s = if b.len < 1000000 then
      .pure (Word256.ofNat (cd.chain.hash (magic ++ decimal b.len ++ bytesAt cd.data b.off b.len) % W)) s
      else .reverts [] := by
  unfold ethHashOf
  have p (ds : List Nat) (small : b.len < 1000000) (e : ds = decimal b.len) : prefixed ds b cd s = if b.len < 1000000 then
      .pure (Word256.ofNat (cd.chain.hash (magic ++ decimal b.len ++ bytesAt cd.data b.off b.len) % W)) s else .reverts [] := by
    rw [ite_eq_left small, prefixed_eq _ _ _ _ (by omega), e]
  have d1 := digit_eq b.len 1 (by decide)
  have d2 := digit_eq b.len 10 (by decide)
  have d3 := digit_eq b.len 100 (by decide)
  have d4 := digit_eq b.len 1000 (by decide)
  have d5 := digit_eq b.len 10000 (by decide)
  have d6 := digit_eq b.len 100000 (by decide)
  rw [Nat.div_one] at d1
  by_cases h1 : b.len < 10
  · rw [ite_eq_left h1]
    exact p _ (by omega) (by rw [d1, decimal_low h1, Nat.mod_eq_of_lt h1])
  rw [ite_eq_right h1]
  by_cases h2 : b.len < 100
  · rw [ite_eq_left h2]
    exact p _ (by omega) (by rw [d1, d2, decimal_high h1, decimal_low (by omega), Nat.mod_eq_of_lt (a := b.len / 10) (by omega)])
  rw [ite_eq_right h2]
  by_cases h3 : b.len < 1000
  · rw [ite_eq_left h3]
    exact p _ (by omega) (by
      rw [d1, d2, d3, decimal_high h1, decimal_high (by omega), Nat.div_div_eq_div_mul, decimal_low (by omega),
        Nat.mod_eq_of_lt (a := b.len / 100) (by omega)])
  rw [ite_eq_right h3]
  by_cases h4 : b.len < 10000
  · rw [ite_eq_left h4]
    exact p _ (by omega) (by
      rw [d1, d2, d3, d4, decimal_high h1, decimal_high (by omega), Nat.div_div_eq_div_mul, decimal_high (by omega),
        Nat.div_div_eq_div_mul, decimal_low (by omega), Nat.mod_eq_of_lt (a := b.len / 1000) (by omega)])
  rw [ite_eq_right h4]
  by_cases h5 : b.len < 100000
  · rw [ite_eq_left h5]
    exact p _ (by omega) (by
      rw [d1, d2, d3, d4, d5, decimal_high h1, decimal_high (by omega), Nat.div_div_eq_div_mul, decimal_high (by omega),
        Nat.div_div_eq_div_mul, decimal_high (by omega), Nat.div_div_eq_div_mul, decimal_low (by omega),
        Nat.mod_eq_of_lt (a := b.len / 10000) (by omega)])
  rw [ite_eq_right h5]
  by_cases h6 : b.len < 1000000
  · show (Core.req (decide (b.len < 1000000)) [] >>= fun _ => prefixed _ b : Tx Bytes32) cd s = _
    unfold Core.req
    rw [decide_eq_true h6]
    exact p _ h6 (by
      rw [d1, d2, d3, d4, d5, d6, decimal_high h1, decimal_high (by omega), Nat.div_div_eq_div_mul, decimal_high (by omega),
        Nat.div_div_eq_div_mul, decimal_high (by omega), Nat.div_div_eq_div_mul, decimal_high (by omega),
        Nat.div_div_eq_div_mul, decimal_low (by omega), Nat.mod_eq_of_lt (a := b.len / 100000) (by omega)])
  · show (Core.req (decide (b.len < 1000000)) [] >>= fun _ => prefixed _ b : Tx Bytes32) cd s = _
    unfold Core.req
    rw [decide_eq_false h6, ite_eq_right h6]
    rfl

/-! ### One hash for all forms -/

private theorem low_exact (v r s : Nat) (cd : TxCall) (own : Own) :
    low v r s cd own = .pure (Word256.ofNat (cd.chain.hash (canonicalBytes (v,r,s)) % W)) own := by
  unfold low canonicalBytes lower
  by_cases h : s < HALF_N_PLUS_1
  · simp only [h, ite_true]
    rfl
  · simp only [h, ite_false]
    rfl

/-- What `canonicalHash` returns for some bytes. Those that are no signature it
    hashes as they are, and changes the hash. -/
def canonicalWord (cd : TxCall) (bs : List Nat) : Nat := match signature bs with
  | some sig => cd.chain.hash (canonicalBytes sig) % W
  | none => wxor (cd.chain.hash bs % W) 0xd62f1ab2

theorem canonicalOf_exact (sig : CallBytes) (cd : TxCall) (own : Own) (small : sig.len < 2^64) (room : sig.off + 65 < 2^256) :
    canonicalOf sig cd own = .pure (Word256.ofNat (canonicalWord cd (bytesAt cd.data sig.off sig.len))) own := by
  unfold canonicalOf canonicalWord
  by_cases h : sig.len = 64 ∨ sig.len = 65
  · obtain ⟨p,e,run⟩ := parts_exact sig cd own room h
    rw [ite_eq_left h, e]
    show Run.bind (parts sig cd own) _ = _
    rw [run]
    exact low_exact p.1 p.2.1 p.2.2 cd own
  · rw [ite_eq_right h, known_length h]
    show Run.bind (View.toTx (View.need (decide (sig.len < 2^64)) >>= _) cd own) _ = _
    rw [decide_eq_true small]
    rfl

/-! ### The runtime -/

/-- `cast sig` prints the same. -/
theorem selectors : dispatch.methods.map (·.selector) =
    [0x19045a25,0xee630744,0xbf2fe7fd,0xc2bf17b0,0xc6edd8a7,0x88df5e2b,0x628f98cc,0x4d78da76,0x918a15cf,0x92bd87b5,
     0x0d7da72d,0xfe288153,0xb6505816,0x62fc0480] := rfl

/-- The runtime on a call that Solidity encodes. -/
private theorem runs {m : External.Method} {vs : List AbiValue} {r : Run} (mem : m ∈ dispatch.methods) (canonical : ABI.Canonical m vs)
    (cd : TxCall) (s : Own) (free : cd.value = 0) (h : External.invoked m vs cd (External.input m vs cd) s = r) :
    EVM.Runs (External.input m vs cd) s Verified.code r :=
  h ▸ Verified.encodedCall mem canonical cd s (.inr free)

private theorem word_answer {x : Tx Bytes32} {cd : TxCall} {s : Own} {n : Nat} (lt : n < W) (h : x cd s = .pure (Word256.ofNat n) s) :
    (x >>= fun a => pure [a.val] : Tx (List Nat)) cd s = Run.returns [n] s := by
  show Run.bind (x cd s) _ = _
  rw [h]
  exact congrArg (fun r => RunWith.pure [r] s) (Nat.mod_eq_of_lt lt)

/-- Where the decoder finds a signature behind a hash, and one that is alone. -/
private theorem second_bytes {m : External.Method} (params : m.params = [.bytes32,.tail none false]) {x : AbiValue} {b : ByteArray}
    (canonical : ABI.Canonical m [x,.bytes b]) (cd : TxCall) :
    bytesAt (External.input m [x,.bytes b] cd).data 100 b.size = Given.bytes b := by
  obtain ⟨sel,ps,handler,pay⟩ := m
  cases params
  exact Given.bytes_at (off := 64) canonical.valid.2.1.range.2.1 (canonical.layout cd.chain cd.value).2.2.2.1.2.1

private theorem only_bytes {m : External.Method} (params : m.params = [.tail none false]) {b : ByteArray}
    (canonical : ABI.Canonical m [.bytes b]) (cd : TxCall) :
    bytesAt (External.input m [.bytes b] cd).data 68 b.size = Given.bytes b := by
  obtain ⟨sel,ps,handler,pay⟩ := m
  cases params
  exact Given.bytes_at (off := 32) canonical.valid.1.range.2.1 (canonical.layout cd.chain cd.value).2.2.2.1.1

/-- `recover` and `recoverCalldata` of a hash and the bytes of a signature. -/
theorem recover_bytes (m : External.Method) (h : m = dispatch.methods[0] ∨ m = dispatch.methods[1]) (hash : Bytes32) (sig : ByteArray)
    (small : sig.size < 2^64) (canonical : ABI.Canonical m [Given.digest hash.val,.bytes sig]) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input m [Given.digest hash.val,.bytes sig] cd) s Verified.code
      (signed cd s hash.val (signature (Given.bytes sig))) := by
  have mem : m ∈ dispatch.methods := by rcases h with rfl | rfl <;> exact List.getElem_mem _
  have lies := second_bytes (by rcases h with rfl | rfl <;> rfl) canonical cd
  refine runs mem canonical cd s free ?_
  have e : External.invoked m [Given.digest hash.val,.bytes sig] cd (External.input m [Given.digest hash.val,.bytes sig] cd) s =
      (signerOf hash ⟨100,sig.size⟩ >>= fun a => pure [a.val] : Tx (List Nat)) (External.input m [Given.digest hash.val,.bytes sig] cd) s := by
    rcases h with rfl | rfl <;>
      exact (Given.taken (100,sig.size) (fun b => signerOf _ b >>= fun a => pure [a.val]) small _ _).trans (congrFun (congrFun
        (congrArg (fun x => (signerOf x ⟨100,sig.size⟩ >>= fun a => pure [a.val] : Tx (List Nat))) (Given.digest_value 0 64 hash)) _) _)
  refine e.trans ?_
  rw [signerOf_exact _ _ _ _ (by show 100 + 65 < 2^256; decide)]
  exact congrArg (fun bs => signed cd s hash.val (signature bs)) lies

/-- `tryRecover` and `tryRecoverCalldata`. -/
theorem tryRecover_bytes (m : External.Method) (h : m = dispatch.methods[4] ∨ m = dispatch.methods[5]) (hash : Bytes32) (sig : ByteArray)
    (small : sig.size < 2^64) (canonical : ABI.Canonical m [Given.digest hash.val,.bytes sig]) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input m [Given.digest hash.val,.bytes sig] cd) s Verified.code
      (trySigned cd s hash.val (signature (Given.bytes sig))) := by
  have mem : m ∈ dispatch.methods := by rcases h with rfl | rfl <;> exact List.getElem_mem _
  have lies := second_bytes (by rcases h with rfl | rfl <;> rfl) canonical cd
  refine runs mem canonical cd s free ?_
  have e : External.invoked m [Given.digest hash.val,.bytes sig] cd (External.input m [Given.digest hash.val,.bytes sig] cd) s =
      (trySignerOf hash ⟨100,sig.size⟩ >>= fun a => pure [a.val] : Tx (List Nat)) (External.input m [Given.digest hash.val,.bytes sig] cd) s := by
    rcases h with rfl | rfl <;>
      exact (Given.taken (100,sig.size) (fun b => trySignerOf _ b >>= fun a => pure [a.val]) small _ _).trans (congrFun (congrFun
        (congrArg (fun x => (trySignerOf x ⟨100,sig.size⟩ >>= fun a => pure [a.val] : Tx (List Nat))) (Given.digest_value 0 64 hash)) _) _)
  refine e.trans ?_
  rw [trySignerOf_exact _ _ _ _ (by show 100 + 65 < 2^256; decide)]
  exact congrArg (fun bs => trySigned cd s hash.val (signature bs)) lies

private theorem short_bytes (r vs : Bytes32) : signature (bytesOf 32 r.val ++ bytesOf 32 vs.val) = some (vOf vs.val,r.val,sOf vs.val) := by
  have nums (x : Bytes32) : num (bytesOf 32 x.val) = x.val := (Kernel.beNat_bytesOf 32 x.val).trans (Nat.mod_eq_of_lt x.bound)
  have l (n : Nat) : (bytesOf 32 n).length = 32 := Kernel.bytesOf_length 32 n
  unfold signature
  rw [ite_eq_left (by rw [List.length_append, l, l]), List.drop_left' (l _), List.take_left' (l _), nums, nums, short_v _ vs.bound, short_s]

private theorem long_bytes (v : Nat) (hv : v < 256) (r s : Bytes32) :
    signature (bytesOf 32 r.val ++ bytesOf 32 s.val ++ bytesOf 1 v) = some (v,r.val,s.val) := by
  have nums (x : Bytes32) : num (bytesOf 32 x.val) = x.val := (Kernel.beNat_bytesOf 32 x.val).trans (Nat.mod_eq_of_lt x.bound)
  have one : num (bytesOf 1 v) = v := (Kernel.beNat_bytesOf 1 v).trans (Nat.mod_eq_of_lt hv)
  have l (n : Nat) : (bytesOf 32 n).length = 32 := Kernel.bytesOf_length 32 n
  have both : (bytesOf 32 r.val ++ bytesOf 32 s.val).length = 64 := by rw [List.length_append, l, l]
  unfold signature
  rw [ite_eq_right (by rw [List.length_append, both, Kernel.bytesOf_length]; decide),
    ite_eq_left (by rw [List.length_append, both, Kernel.bytesOf_length]),
    List.drop_left' both, one, List.append_assoc, List.take_left' (l _), List.drop_left' (l _), List.take_left' (l _), nums, nums]

/-- `recover` and `tryRecover` of the short form in two words: the answer is that
    for its 64 bytes. -/
theorem recover_short (hash r vs : Bytes32)
    (canonical : ABI.Canonical dispatch.methods[2] [Given.digest hash.val,Given.digest r.val,Given.digest vs.val])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[2] [Given.digest hash.val,Given.digest r.val,Given.digest vs.val] cd) s Verified.code
      (signed cd s hash.val (signature (bytesOf 32 r.val ++ bytesOf 32 vs.val))) := by
  let c := External.input dispatch.methods[2] [Given.digest hash.val,Given.digest r.val,Given.digest vs.val] cd
  refine runs (List.getElem_mem _) canonical cd s free ?_
  rw [short_bytes]
  refine Eq.trans ?_ (signer_exact hash.val (vOf vs.val) r.val (sOf vs.val) c s)
  exact congrArg (fun a : ABI.ParamsType [.bytes32,.bytes32,.bytes32] =>
    (recoverShort a.1 a.2.1 a.2.2.1 >>= fun a => pure [a.val] : Tx (List Nat)) c s) (Given.decode [hash,r,vs] 0 96)

theorem tryRecover_short (hash r vs : Bytes32)
    (canonical : ABI.Canonical dispatch.methods[6] [Given.digest hash.val,Given.digest r.val,Given.digest vs.val])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[6] [Given.digest hash.val,Given.digest r.val,Given.digest vs.val] cd) s Verified.code
      (trySigned cd s hash.val (signature (bytesOf 32 r.val ++ bytesOf 32 vs.val))) := by
  let c := External.input dispatch.methods[6] [Given.digest hash.val,Given.digest r.val,Given.digest vs.val] cd
  refine runs (List.getElem_mem _) canonical cd s free ?_
  rw [short_bytes]
  refine Eq.trans ?_ (trySigner_exact hash.val (vOf vs.val) r.val (sOf vs.val) c s)
  exact congrArg (fun a : ABI.ParamsType [.bytes32,.bytes32,.bytes32] =>
    (tryRecoverShort a.1 a.2.1 a.2.2.1 >>= fun a => pure [a.val] : Tx (List Nat)) c s) (Given.decode [hash,r,vs] 0 96)

private theorem word_eq {x y : U256} (h : x.val = y.val) : x = y := by cases x; cases y; cases h; rfl

/-- The decoder reads a `uint8` that was given. -/
private theorem byte_value (i off : Nat) (v : U256) (hv : v.val < 256) :
    External.small (ABI.AbiParam.value i off (.num v.val) (External.param .byte)) = v := by
  have body : ABI.AbiParam.body (External.param .byte) (.num v.val) = be 32 v.val :=
    congrArg (Option.getD · []) (ite_eq_left (show v.val < 2^256 ∧ decide (v.val < 2^256) = true from ⟨v.bound,decide_eq_true v.bound⟩))
  have e : (External.small (ABI.AbiParam.value i off (.num v.val) (External.param .byte))).val = v.val := by
    show wmod (number (ABI.AbiParam.body (External.param .byte) (.num v.val))) 256 = v.val
    rw [body, number_be 32 v.val v.bound]
    exact Nat.mod_eq_of_lt hv
  exact word_eq e

/-- `recover` and `tryRecover` of `v`, `r` and `s`: the answer is that for their
    65 bytes. -/
theorem recover_parts (hash r s : Bytes32) (v : U256) (hv : v.val < 256)
    (canonical : ABI.Canonical dispatch.methods[3] [Given.digest hash.val,.num v.val,Given.digest r.val,Given.digest s.val])
    (cd : TxCall) (own : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[3] [Given.digest hash.val,.num v.val,Given.digest r.val,Given.digest s.val] cd) own
      Verified.code (signed cd own hash.val (signature (bytesOf 32 r.val ++ bytesOf 32 s.val ++ bytesOf 1 v.val))) := by
  let c := External.input dispatch.methods[3] [Given.digest hash.val,.num v.val,Given.digest r.val,Given.digest s.val] cd
  refine runs (List.getElem_mem _) canonical cd own free ?_
  rw [long_bytes v.val hv]
  refine Eq.trans ?_ (signer_exact hash.val v.val r.val s.val c own)
  have e := congr (congr (congr (congrArg (fun h v r s => (recoverParts h v r s >>= fun a => pure [a.val] : Tx (List Nat)) c own)
    (Given.digest_value 0 128 hash)) (byte_value 1 128 v hv)) (Given.digest_value 2 128 r)) (Given.digest_value 3 128 s)
  exact e

theorem tryRecover_parts (hash r s : Bytes32) (v : U256) (hv : v.val < 256)
    (canonical : ABI.Canonical dispatch.methods[7] [Given.digest hash.val,.num v.val,Given.digest r.val,Given.digest s.val])
    (cd : TxCall) (own : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[7] [Given.digest hash.val,.num v.val,Given.digest r.val,Given.digest s.val] cd) own
      Verified.code (trySigned cd own hash.val (signature (bytesOf 32 r.val ++ bytesOf 32 s.val ++ bytesOf 1 v.val))) := by
  let c := External.input dispatch.methods[7] [Given.digest hash.val,.num v.val,Given.digest r.val,Given.digest s.val] cd
  refine runs (List.getElem_mem _) canonical cd own free ?_
  rw [long_bytes v.val hv]
  refine Eq.trans ?_ (trySigner_exact hash.val v.val r.val s.val c own)
  have e := congr (congr (congr (congrArg (fun h v r s => (tryRecoverParts h v r s >>= fun a => pure [a.val] : Tx (List Nat)) c own)
    (Given.digest_value 0 128 hash)) (byte_value 1 128 v hv)) (Given.digest_value 2 128 r)) (Given.digest_value 3 128 s)
  exact e

/-- `toEthSignedMessageHash` of a hash, as of a message of 32 bytes. -/
theorem message_hash (hash : Bytes32) (canonical : ABI.Canonical dispatch.methods[8] [Given.digest hash.val])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[8] [Given.digest hash.val] cd) s Verified.code
      (.returns [cd.chain.hash (magic ++ decimal 32 ++ bytesOf 32 hash.val) % W] s) := by
  refine runs (List.getElem_mem _) canonical cd s free ?_
  have m : bytesOf 26 PREFIX ++ bytesOf 2 0x3332 = magic ++ decimal 32 := by
    rw [decimal_high (by decide), decimal_low (by decide)]
    decide +kernel
  rw [← m]
  refine Eq.trans ?_ (word_answer (x := ethHash hash) (Nat.mod_lt _ (by decide)) rfl)
  exact congrArg (fun a => (ethHash a >>= fun a => pure [a.val] : Tx (List Nat)) _ s) (Given.digest_value 0 32 hash)

/-- `toEthSignedMessageHash` of a message: the prefix of EIP-191, the length in
    decimal digits and the message. -/
theorem message (b : ByteArray) (canonical : ABI.Canonical dispatch.methods[9] [.bytes b])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[9] [.bytes b] cd) s Verified.code
      (if b.size < 1000000 then .returns [cd.chain.hash (magic ++ decimal b.size ++ Given.bytes b) % W] s else .reverts []) := by
  have lies := only_bytes rfl canonical cd
  refine runs (List.getElem_mem _) canonical cd s free ?_
  by_cases short : b.size < 2^64
  case neg =>
    rw [ite_eq_right (by omega)]
    exact Given.refused (68,b.size) (fun b => ethHashOf b >>= fun a => pure [a.val]) short _ s
  refine (Given.taken (68,b.size) (fun b => ethHashOf b >>= fun a => pure [a.val]) short _ s).trans ?_
  show (ethHashOf ⟨68,b.size⟩ >>= fun a => pure [a.val] : Tx (List Nat)) _ s = _
  by_cases h : b.size < 1000000
  · rw [ite_eq_left h]
    refine word_answer (Nat.mod_lt _ (by decide)) ((ethHashOf_exact _ _ _).trans ((ite_eq_left h).trans ?_))
    exact congrArg (fun bs => RunWith.pure (Word256.ofNat (cd.chain.hash (magic ++ decimal b.size ++ bs) % W)) s) lies
  · rw [ite_eq_right h]
    show Run.bind (ethHashOf ⟨68,b.size⟩ _ s) _ = _
    rw [ethHashOf_exact, ite_eq_right h]
    rfl

private theorem packed_exact (v r s : Nat) (cd : TxCall) (own : Own) :
    packed v r s cd own = .pure (Word256.ofNat (cd.chain.hash (bytesOf 32 r ++ bytesOf 32 s ++ bytesOf 1 v) % W)) own := rfl

private theorem canonicalWord_lt (cd : TxCall) (bs : List Nat) : canonicalWord cd bs < W := by
  unfold canonicalWord
  split
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (by decide)

/-- `canonicalHash` and `canonicalHashCalldata` of some bytes. -/
theorem canonical_bytes (m : External.Method) (h : m = dispatch.methods[10] ∨ m = dispatch.methods[11]) (sig : ByteArray)
    (small : sig.size < 2^64) (canonical : ABI.Canonical m [.bytes sig]) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input m [.bytes sig] cd) s Verified.code (.returns [canonicalWord cd (Given.bytes sig)] s) := by
  have mem : m ∈ dispatch.methods := by rcases h with rfl | rfl <;> exact List.getElem_mem _
  have lies := only_bytes (by rcases h with rfl | rfl <;> rfl) canonical cd
  refine runs mem canonical cd s free ?_
  have e : External.invoked m [.bytes sig] cd (External.input m [.bytes sig] cd) s =
      (canonicalOf ⟨68,sig.size⟩ >>= fun a => pure [a.val] : Tx (List Nat)) (External.input m [.bytes sig] cd) s := by
    rcases h with rfl | rfl <;> exact Given.taken (68,sig.size) (fun b => canonicalOf b >>= fun a => pure [a.val]) small _ _
  refine e.trans ?_
  refine word_answer (canonicalWord_lt _ _) ((canonicalOf_exact _ _ _ small (by show 68 + 65 < 2^256; decide)).trans ?_)
  exact congrArg (fun bs => RunWith.pure (Word256.ofNat (canonicalWord cd bs)) s) lies

/-- `canonicalHash` of the short form in two words. An `s` with its highest bit
    cut off can still be in the upper half, and then this hash is not that of
    the 64 bytes. It is so in the original too. -/
theorem canonical_short (r vs : Bytes32) (canonical : ABI.Canonical dispatch.methods[12] [Given.digest r.val,Given.digest vs.val])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[12] [Given.digest r.val,Given.digest vs.val] cd) s Verified.code
      (.returns [cd.chain.hash (bytesOf 32 r.val ++ bytesOf 32 (vs.val % 2^255) ++ bytesOf 1 (vs.val / 2^255 + 27)) % W] s) := by
  let c := External.input dispatch.methods[12] [Given.digest r.val,Given.digest vs.val] cd
  refine runs (List.getElem_mem _) canonical cd s free ?_
  rw [← short_v _ vs.bound, ← short_s]
  have e := congrArg (fun a : ABI.ParamsType [.bytes32,.bytes32] =>
    (canonicalHashShort a.1 a.2.1 >>= fun a => pure [a.val] : Tx (List Nat)) c s) (Given.decode [r,vs] 0 64)
  exact Eq.trans e (word_answer (x := packed (vOf vs.val) r.val (sOf vs.val)) (cd := c) (Nat.mod_lt _ (by decide)) (packed_exact _ _ _ c s))

/-- `canonicalHash` of `v`, `r` and `s`: that of their 65 bytes. -/
theorem canonical_parts (r s : Bytes32) (v : U256) (hv : v.val < 256)
    (canonical : ABI.Canonical dispatch.methods[13] [.num v.val,Given.digest r.val,Given.digest s.val])
    (cd : TxCall) (own : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[13] [.num v.val,Given.digest r.val,Given.digest s.val] cd) own Verified.code
      (.returns [canonicalWord cd (bytesOf 32 r.val ++ bytesOf 32 s.val ++ bytesOf 1 v.val)] own) := by
  let c := External.input dispatch.methods[13] [.num v.val,Given.digest r.val,Given.digest s.val] cd
  refine runs (List.getElem_mem _) canonical cd own free ?_
  refine Eq.trans ?_ (word_answer (x := low v.val r.val s.val) (cd := c) (canonicalWord_lt _ _) ?_)
  · have e := congr (congr (congrArg (fun v r s => (canonicalHashParts v r s >>= fun a => pure [a.val] : Tx (List Nat)) c own)
      (byte_value 0 96 v hv)) (Given.digest_value 1 96 r)) (Given.digest_value 2 96 s)
    exact e
  · rw [low_exact, canonicalWord, long_bytes v.val hv]
    rfl

/-- info: 'Ecdsa.recover_bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms recover_bytes

/-- info: 'Ecdsa.recover_short' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms recover_short

/-- info: 'Ecdsa.recover_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms recover_parts

/-- info: 'Ecdsa.tryRecover_bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tryRecover_bytes

/-- info: 'Ecdsa.tryRecover_short' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tryRecover_short

/-- info: 'Ecdsa.tryRecover_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tryRecover_parts

/-- info: 'Ecdsa.message' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms message

/-- info: 'Ecdsa.message_hash' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms message_hash

/-- info: 'Ecdsa.canonical_bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms canonical_bytes

/-- info: 'Ecdsa.canonical_short' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms canonical_short

/-- info: 'Ecdsa.canonical_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms canonical_parts

/-- info: 'Ecdsa.short_is_long' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms short_is_long

/-- info: 'Ecdsa.canonical_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms canonical_same

/-- info: 'Ecdsa.lower_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lower_low

end Ecdsa
