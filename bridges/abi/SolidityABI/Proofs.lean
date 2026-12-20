import SolidityABI
namespace SolidityABI

@[simp] theorem unpack (xs : Bytes) : (pack xs).data.toList = xs := by simp [pack]
@[simp] theorem repack (a : ByteArray) : pack a.data.toList = a := by cases a; simp [pack]
@[simp] theorem len (n x : Nat) : (be n x).length = n := by simp [be]

theorem number_be (n x : Nat) (h : x < 256^n) : number (be n x) = x := by
  induction n generalizing x with
  | zero => simp at h; subst x; rfl
  | succ n ih =>
    have s : be (n+1) x = be n (x/256) ++ [x.toUInt8] := by
      unfold be
      rw [List.range_succ_eq_map, List.reverse_cons, List.map_append,
        ← List.map_reverse, List.map_map]
      simp [Function.comp_def, Nat.div_div_eq_div_mul, Nat.pow_succ', Nat.succ_eq_add_one]
    rw [s,number,List.foldl_append]
    change 256 * number (be n (x/256)) + x % 256 = x
    rw [ih _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [← Nat.pow_succ]))]
    omega

private theorem word (x : Nat) (h : x < 2^256) : number (be 32 x) = x := number_be _ _ h

private def Good (c : Codec) : Prop :=
  (c.dynamic = true → c.width = 32) ∧
  ∀ v b, c.put v = some b →
    (c.dynamic = false → b.length = c.width) ∧ ∀ r, c.read (b ++ r) = (v,r)

private theorem scalar_good (p) : Good (scalar p) := by
  refine ⟨by simp [scalar], ?_⟩
  intro v b h
  cases v <;> simp [scalar] at h
  obtain ⟨⟨lt,_⟩,rfl⟩ := h
  simp [scalar,  word _ lt]

private theorem flag_good : Good flag := by
  refine ⟨by simp [flag], ?_⟩
  intro v b h
  cases v <;> simp [flag] at h
  subst b
  rename_i v
  refine ⟨fun _ => len .., fun r => ?_⟩
  change (AbiValue.flag (number ((be 32 v.toNat ++ r).take 32) == 1),
    (be 32 v.toNat ++ r).drop 32) = _
  rw [List.take_append_of_le_length (by simp),List.drop_append_of_le_length (by simp)]
  cases v <;> rfl

private theorem cut (b r : Bytes) {n : Nat} (e : b.length = n) :
    (b ++ r).take n = b ∧ (b ++ r).drop n = r := by subst n; simp

private theorem blob_good (f) (ok : ∀ n, f = some n → 1 ≤ n ∧ n ≤ 32) : Good (blob f) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro v b h
  cases v <;> simp [blob] at h
  rename_i a
  obtain ⟨⟨lt,eq⟩,rfl⟩ := h
  have lenA : a.data.toList.length = a.size := by simp
  cases f with
  | none =>
    simp only [blob,Option.isNone_none,ite_true,Option.getD_none,List.append_assoc]
    constructor
    · intro e; contradiction
    · intro r
      rw [(cut _ _ (len 32 a.size)).1,(cut _ _ (len 32 a.size)).2,word _ lt,
        (cut _ _ lenA).1,(cut _ _ lenA).2,repack]
      simp
  | some n =>
    obtain ⟨lo,hi⟩ := ok n rfl
    change n = a.size at eq
    subst n
    simp only [blob,Option.isNone_some,reduceCtorEq,Bool.false_eq_true,ite_false,Option.getD_some,
      List.nil_append,List.append_assoc]
    constructor
    · simp only [List.length_append,lenA,pad,List.length_replicate]; omega
    · intro r
      rw [(cut _ _ lenA).1,(cut _ _ lenA).2,repack]
      simp

private theorem fields {cs : List Codec} (ok : ∀ c ∈ cs, Good c)
    (vs off h t) (eq : write cs vs off = some (h,t)) :
    h.length = headSize cs ∧ (cs.any Codec.dynamic = false → t = []) ∧
    ∀ x y, readFields cs (h ++ x) (t ++ y) = (vs,y) := by
  induction cs generalizing vs off h t with
  | nil => cases vs <;> simp [write] at eq; obtain ⟨rfl,rfl⟩ := eq; simp [headSize,readFields]
  | cons c cs ih =>
    cases vs with
    | nil => simp [write] at eq
    | cons v vs =>
      have gc := ok c (by simp)
      specialize ih (fun d hd => ok d (by simp [hd])) vs
      cases dyn : c.dynamic <;>
        simp only [write,dyn,ite_true,Bool.false_eq_true,ite_false,bind,pure,
          Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq,Prod.exists] at eq
      · obtain ⟨a,ha,h',t',hw,rfl,rfl⟩ := eq
        obtain ⟨size,zero,read⟩ := ih _ _ _ hw
        obtain ⟨width,rv⟩ := gc.2 _ _ ha
        refine ⟨by simp [width dyn,size,headSize], by simpa [dyn] using zero, ?_⟩
        intro x y
        simp only [readFields,dyn,Bool.false_eq_true,ite_false,List.append_assoc,rv,
          (cut a _ (width dyn)).2,read]
      · obtain ⟨a,ha,_,_,h',t',hw,rfl,rfl⟩ := eq
        obtain ⟨size,_,read⟩ := ih _ _ _ hw
        have rv := (gc.2 _ _ ha).2
        refine ⟨by simp [gc.1 dyn,size,headSize], by simp [dyn], ?_⟩
        intro x y
        simp only [readFields,dyn,ite_true,List.append_assoc,rv,gc.1 dyn,
          (cut _ _ (len 32 off)).2,read]

private theorem group_read {cs : List Codec} (ok : ∀ c ∈ cs, Good c)
    (vs b) (eq : putFields cs vs = some b) :
    (cs.any Codec.dynamic = false → b.length = headSize cs) ∧
    ∀ r, getFields cs (b ++ r) = (vs,r) := by
  simp only [putFields,Option.map_eq_some_iff,Prod.exists] at eq
  obtain ⟨h,t,hw,rfl⟩ := eq
  obtain ⟨size,zero,read⟩ := fields ok _ _ _ _ hw
  refine ⟨fun h => by simp [zero h,size], ?_⟩
  intro r
  rw [getFields,List.append_assoc,(cut _ _ size).2,read]

private theorem group_good {cs : List Codec} (ok : ∀ c ∈ cs, Good c) : Good (group cs) := by
  refine ⟨by intro d; simp [group,show cs.any Codec.dynamic = true from d], ?_⟩
  intro v b h
  cases v <;> simp only [group,reduceCtorEq] at h
  obtain ⟨size,read⟩ := group_read ok _ _ h
  exact ⟨fun d => by simp [group,show cs.any Codec.dynamic = false from d,size d],
    fun r => by simp [group,read]⟩

private theorem repeated {c : Codec} (ok : Good c) (n : Nat) :
    ∀ d ∈ List.replicate n c, Good d := by
  intro d h
  rw [(List.mem_replicate.mp h).2]
  exact ok

private theorem array_good {c : Codec} (ok : Good c) : Good (arrayOf c) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro v b h
  cases v <;> simp [arrayOf,guard] at h
  rename_i vs
  simp only [Option.bind_eq_some_iff,Option.some.injEq,failure] at h
  obtain ⟨_,ha,a,hw,_,hb,rfl⟩ := h
  split at ha <;> try contradiction
  split at hb <;> try contradiction
  rename_i lt le
  refine ⟨by intro e; contradiction, ?_⟩
  intro r
  have rd := (group_read (repeated ok _) _ _ hw).2
  have enough : vs.length ≤ (a ++ r).length := by rw [List.length_append]; exact Nat.le_trans le (Nat.le_add_right ..)
  simp only [arrayOf,List.append_assoc,(cut _ _ (len 32 vs.length)).1,
    (cut _ _ (len 32 vs.length)).2,word _ lt,Nat.min_eq_left enough,rd]

mutual
private theorem codec_good (t : AbiType) (c) (h : codec t = some c) : Good c := by
  cases t with
  | uint n | int n | fixedBytes n =>
    rw [codec] at h
    split at h <;> cases h
    first | apply scalar_good | apply blob_good; intro k e; cases e; assumption
  | bool => cases h; exact flag_good
  | address => cases h; exact scalar_good _
  | bytes | string => cases h; exact blob_good _ (by simp)
  | fixedArray t n =>
    rw [codec] at h
    split at h <;> try contradiction
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
    exact group_good (repeated (codec_good t _ ha) n)
  | dynArray t =>
    rw [codec] at h
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
    exact array_good (codec_good t _ ha)
  | tuple ts =>
    rw [codec] at h
    split at h <;> try contradiction
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
    exact group_good (codecs_good ts _ ha)

private theorem codecs_good (ts : List AbiType) (cs) (h : codecs ts = some cs) :
    ∀ c ∈ cs, Good c := by
  cases ts with
  | nil => cases h; simp
  | cons t ts =>
    simp only [codecs,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨c,hc,cs,hcs,rfl⟩ := h
    exact List.forall_mem_cons.mpr ⟨codec_good t _ hc,codecs_good ts _ hcs⟩
end

theorem decodeTuple_encodeTuple {ts vs} (wf : WellFormed ts vs) :
    decodeTuple ts (encodeTuple ts vs) = some vs := by
  unfold WellFormed encode? at wf
  cases h : codecs ts with
  | none => simp [h] at wf
  | some cs =>
    cases eq : putFields cs vs with
    | none => simp [h,eq] at wf
    | some b =>
      have rd := (group_read (codecs_good ts cs h) _ _ eq).2 []
      rw [List.append_nil] at rd
      simp [decodeTuple,encodeTuple,encode?,h,eq,rd,guard]

theorem decodeCall_encodeCall (sel) {ts vs} (wf : WellFormed ts vs) :
    decodeCall sel ts (encodeCall sel ts vs) = some vs := by
  simp [decodeCall,encodeCall,guard,decodeTuple_encodeTuple wf]

theorem decodeTuple_eq_some_iff {ts b vs} :
    decodeTuple ts b = some vs ↔ WellFormed ts vs ∧ b = encodeTuple ts vs := by
  constructor
  · intro h
    simp only [decodeTuple,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,guard,failure] at h
    obtain ⟨cs,hc,a,ha,_,eq,rfl⟩ := h
    split at eq <;> try contradiction
    rename_i he
    simp [WellFormed,encodeTuple,encode?,hc,ha,he]
  · rintro ⟨wf,rfl⟩; exact decodeTuple_encodeTuple wf

theorem decodeCall_eq_some_iff {sel ts b vs} :
    decodeCall sel ts b = some vs ↔ WellFormed ts vs ∧ b = encodeCall sel ts vs := by
  constructor
  · intro h
    simp only [decodeCall,bind,Option.bind_eq_some_iff,guard,failure] at h
    obtain ⟨_,eq,rest⟩ := h
    split at eq <;> try contradiction
    rename_i he
    obtain ⟨wf,body⟩ := decodeTuple_eq_some_iff.mp rest
    exact ⟨wf,by rw [encodeCall,← body,unpack,← he,List.take_append_drop,repack]⟩
  · rintro ⟨wf,rfl⟩; exact decodeCall_encodeCall sel wf

-- Independent layout for (bytes) with one payload byte.
private def sample (offset last : Nat) :=
  be 32 offset ++ be 32 1 ++ [42] ++ List.replicate 30 0 ++ [last.toUInt8]

/-- info: true -/
#guard_msgs in
#eval (decodeTuple [.bytes] (pack (sample 32 0))).isSome &&
  (decodeTuple [.bytes] (pack (sample 32 1))).isNone &&
  (decodeTuple [.bytes] (pack (sample 64 0))).isNone &&
  (decodeTuple [.bytes] (pack (sample 32 0 ++ [0]))).isNone

/-- info: true -/
#guard_msgs in
#eval (decodeTuple [.bool] (encodeWord 2)).isNone &&
  (decodeTuple [.address] (encodeWord (2^160))).isNone &&
  (decodeTuple [.int 8] (encodeWord 255)).isNone &&
  (decodeTuple [.int 8] (encodeWord (2^256-1))).isSome &&
  (decodeTuple [.uint 8] (encodeWord 256)).isNone &&
  (decodeTuple [.fixedBytes 1] (encodeWord 1)).isNone &&
  (decodeTuple [.dynArray .bool] (pack (be 32 32 ++ be 32 (2^256-1)))).isNone

-- Foundry cast 1.7.1 golden vectors. Render each byte as two hex digits
-- so leading zeros and exact lengths are part of the comparison.
private def hex (b : ByteArray) : String :=
  "0x" ++ String.ofList (b.data.toList.flatMap fun x =>
    [Nat.digitChar (x.toNat / 16), Nat.digitChar (x.toNat % 16)])

-- cast abi-encode 'f((string[],bool[2]),bytes32)' '(["abc",""],[true,false])' "0x$(printf '%064d' 1)"
/-- info: true -/
#guard_msgs in
#eval
  let ts : List AbiType := [.tuple [.dynArray .string, .fixedArray .bool 2], .bytes32]
  let vs : List AbiValue := [.seq [.seq [.bytes "abc".toUTF8, .bytes .empty],
    .seq [.flag true, .flag false]], .bytes ⟨(List.replicate 31 (0 : UInt8) ++ [1]).toArray⟩]
  let expected := "0x" ++
    "0000000000000000000000000000000000000000000000000000000000000040" ++
    "0000000000000000000000000000000000000000000000000000000000000001" ++
    "0000000000000000000000000000000000000000000000000000000000000060" ++
    "0000000000000000000000000000000000000000000000000000000000000001" ++
    "0000000000000000000000000000000000000000000000000000000000000000" ++
    "0000000000000000000000000000000000000000000000000000000000000002" ++
    "0000000000000000000000000000000000000000000000000000000000000040" ++
    "0000000000000000000000000000000000000000000000000000000000000080" ++
    "0000000000000000000000000000000000000000000000000000000000000003" ++
    "6162630000000000000000000000000000000000000000000000000000000000" ++
    "0000000000000000000000000000000000000000000000000000000000000000"
  let b := encodeCall 42 ts vs
  hex (encodeTuple ts vs) == expected &&
    (decodeCall 42 ts b).isSome && (decodeCall 43 ts b).isNone

-- cast abi-encode 'f(int8)' -- -1
/-- info: true -/
#guard_msgs in
#eval hex (encodeTuple [.int 8] [.num (2^256-1)]) ==
  "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"

-- cast abi-encode 'f(bytes3)' 0x123456
/-- info: true -/
#guard_msgs in
#eval hex (encodeTuple [.fixedBytes 3] [.bytes ⟨#[0x12,0x34,0x56]⟩]) ==
  "0x1234560000000000000000000000000000000000000000000000000000000000"

/-- info: 'SolidityABI.decodeTuple_encodeTuple' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms decodeTuple_encodeTuple

/-- info: 'SolidityABI.decodeCall_encodeCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms decodeCall_encodeCall

/-- info: 'SolidityABI.decodeTuple_eq_some_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms decodeTuple_eq_some_iff

/-- info: 'SolidityABI.decodeCall_eq_some_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms decodeCall_eq_some_iff

end SolidityABI
