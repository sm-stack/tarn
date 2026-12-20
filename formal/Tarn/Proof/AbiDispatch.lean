/- Canonical encoding, dispatch and composition with the bytecode theorem. -/
import Tarn.Proof.AbiRouting
import Tarn.Proof.AbiReads

namespace Tarn.ABI
open Prelude SolidityABI

def AbiParam.body (p : AbiParam) (v : AbiValue) : Bytes :=
  ((codec p.toAbiType).bind (·.put v)).getD []

def count : AbiValue → Nat
  | .bytes b => b.size
  | .seq vs => vs.length
  | _ => 0

def AbiParam.value (i off : Nat) (v : AbiValue) : (p : AbiParam) → p.Value
  | .tail .. => (36+off, count v)
  | .tuple _ _ d => if d then 4+off else 4+32*i
  | p@(.uint256) => Word256.ofNat (number (p.body v))
  | p@(.bytes32) => Word256.ofNat (number (p.body v))
  | p@(.nat _) => number (p.body v)
  | p@(.bool) => decide (number (p.body v) = 1)
  | p@(.address) => Address.ofWord (number (p.body v))
  | p@(.int _) => ⟨number (p.body v) % W, Nat.mod_lt _ (by decide)⟩
  | p@(@AbiParam.field _ _) => Fp.ofWord (number (p.body v))

def AbiParam.tailSize (p : AbiParam) (v : AbiValue) :=
  if p.dynamic then (p.body v).length else 0

def argsAt : (ps : List AbiParam) → List AbiValue → Nat → Nat → ParamsType ps
  | [], _, _, _ => ()
  | p :: ps, vs, i, off =>
    let v := vs.headD (.num 0)
    (p.value i off v, argsAt ps vs.tail (i+p.width) (off+p.tailSize v))

def decodeArgs (ps : List AbiParam) (vs : List AbiValue) :=
  argsAt ps vs 0 (32 * width ps)

-- Conditions on the encoded value alone. A field has a narrower range
-- than its uint256 wire type. Arrays need one complete head per element.
def AbiParam.range (v : AbiValue) (b : Bytes) : AbiParam → Prop
  | .tail e _ => b = be 32 (count v) ++ b.drop 32 ∧ count v < W ∧
      count v ≤ (b.drop 32).length / 32 * (if e.isNone then 32 else 1)
  | .bool => number b < 2
  | .address => number b < 1 <<< 160
  | @AbiParam.field p _ => number b < p
  | .int bits => bits < 256 → signedFits (number b) bits ≠ 0
  | _ => True

structure Fits (p : AbiParam) (v : AbiValue) : Prop where
  codec_ok : ∃ c, codec p.toAbiType = some c ∧ c.put v = some (p.body v) ∧
    c.width = 32*p.width ∧ c.dynamic = p.dynamic
  positive : 0 < p.width
  aligned : (p.body v).length % 32 = 0
  size : (if p.dynamic then 32 else (p.body v).length) = 32*p.width
  range : p.range v (p.body v)

def Valid : List AbiParam → List AbiValue → Prop
  | [], [] => True
  | p :: ps, v :: vs => Fits p v ∧ Valid ps vs
  | _, _ => False

private theorem scalar_ok {cd : Call} {w i : Nat} {p : AbiParam} {v : AbiValue}
    (fit : Fits p v) (static : p.dynamic = false)
    (hi : i < w) (size : 4+32*w ≤ dataSize cd) (h : At cd (4+32*i) (p.body v)) (off : Nat) :
    ∀ k, readParam cd w i p k = k (p.value i off v) := by
  obtain ⟨a,b⟩ := offset_eq hi size
  have read (one : p.width = 1) : cd (4+32*i) = number (p.body v) := by
    have len := fit.size
    simp [static,one] at len
    unfold At at h
    rw [len] at h
    rw [Call.word,loadWord,h,number_eq]
  have range := fit.range
  intro k
  cases p
  case tail => contradiction
  case tuple ts n d =>
    cases d
    · simp [readParam,AbiParam.value,a]; rfl
    contradiction
  all_goals
    specialize read rfl
    have lt := cd.word_lt (4+32*i)
    rw [read] at lt
    simp only [AbiParam.range] at range
    simp only [readParam,AbiParam.value,a,argWord,b,Nat.mul_comm i,read]
  case bool => simp [checkedBool,wlt,range]; rfl
  case address => simp only [checkedAddress,checkedWord,wlt,ite_eq_left range]; rfl
  case field => simp [checkedWord,wlt,range]; rfl
  case int bits =>
    have e : (IntN.read cd (4+32*i) : IntN bits) =
        ⟨number ((AbiParam.int bits).body v) % W,Nat.mod_lt _ (by decide)⟩ := by
      simp only [IntN.read,Nat.mod_eq_of_lt lt,read]
    rw [e]
    split
    · rename_i lt'
      simp [checkedSigned,show bits ≠ 256 by omega,range lt']; rfl
    rfl
  all_goals
    first | rfl | congr 1; change _ < 2^256 at lt; simp only [Word256.read,Word256.ofNat,read,Nat.mod_eq_of_lt lt]; rfl

private theorem dynamic_ok {cd : Call} {w i off : Nat} {p : AbiParam} {v : AbiValue}
    (fit : Fits p v) (dyn : p.dynamic = true)
    (hi : i < w) (head : 32*w ≤ off) (align : off % 32 = 0)
    (size : 4+off+(p.body v).length ≤ dataSize cd)
    (h : cd (4+32*i) = off) (t : At cd (4+off) (p.body v)) :
    ∀ k, readParam cd w i p k = k (p.value i off v) := by
  intro k
  cases p <;> try contradiction
  case tuple ts n d =>
    cases d
    · contradiction
    rw [readParam,pointer_ok hi head align (by omega) h]
    rfl
  case tail e legacy =>
    obtain ⟨eq,lt,room⟩ := fit.range
    rw [eq] at t size
    rw [List.length_append,len] at size
    rw [readParam,tail_ok _ _ hi head align (by omega) h (t.split.1.word lt) (by
      split at room <;> split <;> first | contradiction | omega)]
    rfl

def abiTypes (ps : List AbiParam) := ps.map AbiParam.toAbiType

private theorem codecWidth {ps vs cs} (valid : Valid ps vs) (hc : codecs (abiTypes ps) = some cs) :
    headSize cs = 32 * width ps := by
  induction ps generalizing vs cs with
  | nil => cases hc; rfl
  | cons p ps ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨fit,rest⟩ := valid
      obtain ⟨c,eq,_,sz,_⟩ := fit.codec_ok
      change codecs (p.toAbiType :: abiTypes ps) = _ at hc
      simp only [codecs,eq,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at hc
      obtain ⟨_,rfl,cs,h,rfl⟩ := hc
      specialize ih rest h
      simp [headSize,width,sz,Nat.mul_add] at ih ⊢
      exact ih

/-- Each static body starts at its head slot. Each dynamic body starts
    at the tail cursor, including the length word for bytes and arrays. -/
def Bodies (cd : Call) : List AbiParam → List AbiValue → Nat → Nat → Prop
  | [], [], _, _ => True
  | p :: ps, v :: vs, i, off =>
    At cd (if p.dynamic then 4+off else 4+32*i) (p.body v) ∧
    Bodies cd ps vs (i+p.width) (off+p.tailSize v)
  | _, _, _, _ => False

private theorem fields_ok {ps vs cs off h t}
    (valid : Valid ps vs) (hc : codecs (abiTypes ps) = some cs)
    (hw : write cs vs off = some (h,t)) :
    h.length = 32 * width ps ∧
    ∀ (cd : Call) (i w : Nat), i + width ps = w → 32*w ≤ off → off % 32 = 0 →
      4+off+t.length ≤ dataSize cd → At cd (4+32*i) h → At cd (4+off) t →
      Decodes cd w ps i (argsAt ps vs i off) ∧
      Bodies cd ps vs i off ∧
      ∀ b ∈ overlaps cd w ps i, b = 0 := by
  induction ps generalizing vs cs off h t with
  | nil =>
    cases hc
    cases vs <;> simp [write] at hw
    obtain ⟨rfl,rfl⟩ := hw
    exact ⟨rfl,fun _ _ _ _ _ _ _ _ _ => ⟨.nil _,trivial,by simp [overlaps]⟩⟩
  | cons p ps ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨fit,rest⟩ := valid
      obtain ⟨c,eq,put,_,dyn⟩ := fit.codec_ok
      change codecs (p.toAbiType :: abiTypes ps) = _ at hc
      simp only [codecs,eq,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at hc
      obtain ⟨_,rfl,cs,hc,rfl⟩ := hc
      have pos := fit.positive
      have sz := fit.size
      have step : width (p :: ps) = p.width + width ps := by simp [width]
      cases d : p.dynamic <;>
        simp only [write,dyn,d,put,ite_true,Bool.false_eq_true,ite_false,bind,pure,
          Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq,Prod.exists] at hw <;>
        simp only [d,ite_true,Bool.false_eq_true,ite_false] at sz
      · obtain ⟨_,rfl,h,t,recEq,rfl,rfl⟩ := hw
        obtain ⟨len,go⟩ := ih rest hc recEq
        refine ⟨by rw [List.length_append,step]; omega,?_⟩
        intro cd i w slots head align size hh ht
        obtain ⟨first,more⟩ := hh.split
        rw [show 4+32*i+(p.body v).length = 4+32*(i+p.width) by omega] at more
        obtain ⟨args,bodies,good⟩ := go cd (i+p.width) w (by omega) head align size more ht
        simp only [argsAt,List.headD_cons,List.tail_cons,AbiParam.tailSize,d,
          Bool.false_eq_true,ite_false,Nat.add_zero,overlaps,Bool.false_and,Bodies]
        exact ⟨.cons (scalar_ok fit d (by omega) (by omega) first off) args,⟨first,bodies⟩,good⟩
      · obtain ⟨_,rfl,_,_,h,t,recEq,rfl,rfl⟩ := hw
        obtain ⟨len,go⟩ := ih rest hc recEq
        refine ⟨by rw [List.length_append,SolidityABI.len,step]; omega,?_⟩
        intro cd i w slots head align size hh ht
        rw [List.length_append] at size
        obtain ⟨first,more⟩ := hh.split
        obtain ⟨body,tail⟩ := ht.split
        rw [SolidityABI.len,show 4+32*i+32 = 4+32*(i+p.width) by omega] at more
        rw [Nat.add_assoc] at tail
        have al := fit.aligned
        obtain ⟨args,bodies,good⟩ := go cd (i+p.width) w (by omega) (by omega) (by omega) (by omega) more tail
        have lt : dataSize cd < W := Nat.mod_lt _ (by decide)
        have read := first.word (by omega)
        refine ⟨?_,?_,?_⟩
        · simp only [argsAt,List.headD_cons,List.tail_cons,AbiParam.tailSize,d,ite_true]
          exact .cons (dynamic_ok fit d (by omega) head align (by omega) read body) args
        · simp only [Bodies,AbiParam.tailSize,d,ite_true]
          exact ⟨body,bodies⟩
        · have atSlot := (offset_eq (by omega : i < w) (by omega : 4+32*w ≤ dataSize cd)).2
          rw [overlaps]
          split
          · simp only [List.forall_mem_cons,argWord,atSlot,read,wlt,ite_eq_right (Nat.not_lt.mpr head)]
            exact ⟨trivial,good⟩
          exact good

theorem Decodes.apply {cd w ps i xs} (h : Decodes cd w ps i xs) (k) :
    readParams cd w ps i k = k xs := by
  induction h with
  | nil => rfl
  | cons head _ ih => rw [readParams,head,ih]

def Method.input (m : Method) (chain : Chain) (vs : List AbiValue) :=
  callOf chain (encodeCall m.selector (abiTypes m.params) vs)

structure Canonical (m : Method) (vs : List AbiValue) : Prop where
  valid : Valid m.params vs
  encoded : WellFormed (abiTypes m.params) vs
  size : (encodeCall m.selector (abiTypes m.params) vs).size < W

-- Concrete calls can discharge the full input condition by kernel reduction.
instance (p : AbiParam) (v : AbiValue) (b : Bytes) : Decidable (p.range v b) := by
  cases p <;> simp only [AbiParam.range] <;> infer_instance

instance (p : AbiParam) (v : AbiValue) : Decidable (Fits p v) := by
  apply decidable_of_iff
    ((∃ c, codec p.toAbiType = some c ∧ c.put v = some (p.body v) ∧
      c.width = 32*p.width ∧ c.dynamic = p.dynamic) ∧
      0 < p.width ∧ (p.body v).length % 32 = 0 ∧
      (if p.dynamic then 32 else (p.body v).length) = 32*p.width ∧ p.range v (p.body v))
    ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩⟩

instance decidableValid : (ps : List AbiParam) → (vs : List AbiValue) → Decidable (Valid ps vs)
  | [], [] => isTrue trivial
  | [], _ :: _ | _ :: _, [] => isFalse id
  | p :: ps, v :: vs =>
    letI := decidableValid ps vs
    inferInstanceAs (Decidable (Fits p v ∧ Valid ps vs))

instance (m : Method) (vs : List AbiValue) : Decidable (Canonical m vs) :=
  decidable_of_iff (Valid m.params vs ∧ (encode? (abiTypes m.params) vs).isSome = true ∧
    (encodeCall m.selector (abiTypes m.params) vs).size < W)
    ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

theorem Canonical.layout {m : Method} {vs : List AbiValue} (ok : Canonical m vs)
    (chain : Chain) :
    let cd := m.input chain vs
    let w := width m.params
    selector cd = m.selector.toNat ∧ 4 + 32*w ≤ dataSize cd ∧
    Decodes cd w m.params 0 (decodeArgs m.params vs) ∧
    Bodies cd m.params vs 0 (32*w) ∧
    ∀ b ∈ overlaps cd w m.params 0, b = 0 := by
  let cd := m.input chain vs
  have wf := ok.encoded
  simp only [WellFormed,Option.isSome_iff_exists,encode?,Option.bind_eq_some_iff,
    putFields,Option.map_eq_some_iff,Prod.exists] at wf
  obtain ⟨_,cs,hc,h,t,hw,rfl⟩ := wf
  rw [codecWidth ok.valid hc] at hw
  obtain ⟨len,go⟩ := fields_ok ok.valid hc hw
  have eq : (encodeCall m.selector (abiTypes m.params) vs).data.toList =
      be 4 m.selector.toNat ++ (h ++ t) := by
    simp [encodeCall,encodeTuple,encode?,hc,putFields,codecWidth ok.valid hc,hw]
  have size : dataSize cd = 4 + 32*width m.params + t.length := by
    have n := congrArg List.length eq
    simp [len] at n
    change (encodeCall ..).size % W = _
    rw [Nat.mod_eq_of_lt ok.size,n,Nat.add_assoc]
  have raw := atCall chain (encodeCall m.selector (abiTypes m.params) vs)
  rw [eq] at raw
  obtain ⟨sel,data⟩ := raw.split
  rw [SolidityABI.len,Nat.zero_add] at data
  obtain ⟨hh,ht⟩ := data.split
  rw [len] at ht
  obtain ⟨args,bodies,good⟩ := go cd 0 (width m.params) (Nat.zero_add _) (Nat.le_refl _)
    (by omega) (by omega) hh ht
  exact ⟨sel.selector,by change _ ≤ dataSize cd; omega,args,bodies,good⟩

theorem dispatch_encodeCall {ms : List Method} {m : Method} {vs : List AbiValue}
    (distinct : Distinct ms) (mem : m ∈ ms) (ok : Canonical m vs) (chain : Chain) :
    dispatch ms (m.input chain vs) =
      m.handler (m.input chain vs) (decodeArgs m.params vs) := by
  obtain ⟨sel,size,args,_,good⟩ := ok.layout chain
  rw [dispatch_hit (cd := m.input chain vs) distinct mem sel rfl size good]
  exact args.apply _

theorem runs_encodeCall {ms : List Method} {m : Method} {vs : List AbiValue}
    {code : List Nat} {enc : ReturnEncoding}
    (distinct : Distinct ms) (mem : m ∈ ms) (ok : Canonical m vs) (chain : Chain)
    (model : Runs (m.input chain vs) code (enc.apply (m.input chain vs)
      (dispatch ms (m.input chain vs)))) :
    Runs (m.input chain vs) code (enc.apply (m.input chain vs)
      (m.handler (m.input chain vs) (decodeArgs m.params vs))) := by
  rw [← dispatch_encodeCall distinct mem ok]
  exact model

end Tarn.ABI
