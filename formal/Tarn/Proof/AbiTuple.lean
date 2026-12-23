/- A static tuple among the arguments of a call is encoded as its members are.
   So a table that has a scalar for each member of a struct, as `tx_dispatch`
   writes it, reads what Solidity sends for the struct. A tuple with a dynamic
   member has an offset of its own and is not covered. -/
import Tarn.SolidityABI

namespace SolidityABI

private def Static (cs : List Codec) : Prop := ∀ c ∈ cs, c.dynamic = false

private theorem Static.tail {c cs} (h : Static (c::cs)) : Static cs := fun c m => h c (List.mem_cons_of_mem _ m)

private theorem write_append {ds ws off} : ∀ {cs vs} off', Static cs → vs.length = cs.length →
    write (cs ++ ds) (vs ++ ws) off = (write cs vs off').bind fun a => (write ds ws off).map fun b => (a.1 ++ b.1,b.2)
  | [],[],_,_,_ => by simp [write]
  | [],_::_,_,_,h | _::_,[],_,_,h => by cases h
  | c::cs,v::vs,off',h,n => by
    have hc := h c List.mem_cons_self
    simp only [List.cons_append,write,hc,Bool.false_eq_true,ite_false]
    rw [write_append off' h.tail (Nat.succ.inj n)]
    cases c.put v <;> cases write cs vs off' <;> cases write ds ws off <;> simp

private theorem write_static : ∀ {cs vs} off, Static cs → ∀ a, write cs vs off = some a → a.2 = []
  | [],[],_,_,_,e => by cases e; rfl
  | [],_::_,_,_,_,e | _::_,[],_,_,_,e => by cases e
  | c::cs,v::vs,off,h,a,e => by
    have hc := h c List.mem_cons_self
    simp only [write,hc,Bool.false_eq_true,ite_false] at e
    cases put : c.put v with
    | none => simp [put] at e
    | some b =>
      cases w : write cs vs off with
      | none => simp [put,w] at e
      | some p => simp [put,w] at e; rw [← e]; exact write_static off h.tail p w

private theorem write_group {cs ds vs ws off} (h : Static cs) (n : vs.length = cs.length) :
    write (group cs :: ds) (.seq vs :: ws) off = write (cs ++ ds) (vs ++ ws) off := by
  have any : cs.any Codec.dynamic = false := by
    simp only [List.any_eq_false,Bool.not_eq_true]; exact h
  rw [write_append (headSize cs) h n]
  simp only [write,group,any,Bool.false_eq_true,ite_false,putFields]
  cases w : write cs vs (headSize cs) with
  | none => simp
  | some a => cases write ds ws off <;> simp [write_static _ h _ w]

private theorem write_after {xs ys us ws} (same : ∀ off, write xs us off = write ys ws off) : ∀ {ps qs} off, qs.length = ps.length →
    write (ps ++ xs) (qs ++ us) off = write (ps ++ ys) (qs ++ ws) off
  | [],[],off,_ => same off
  | [],_::_,_,h | _::_,[],_,h => by cases h
  | p::ps,q::qs,off,h => by
    have ih := fun off => write_after same (ps := ps) (qs := qs) off (Nat.succ.inj h)
    simp only [List.cons_append,write,ih]

private theorem codecs_append : ∀ (as bs : List AbiType),
    codecs (as ++ bs) = (codecs as).bind fun a => (codecs bs).map fun b => a ++ b
  | [],bs => by simp [codecs]
  | a::as,bs => by
    simp only [List.cons_append,codecs,codecs_append as bs]
    cases codec a <;> cases codecs as <;> cases codecs bs <;> simp

private theorem codecs_length : ∀ {ts cs}, codecs ts = some cs → cs.length = ts.length
  | [],_,h => by cases h; rfl
  | t::ts,cs,h => by
    simp only [codecs] at h
    cases a : codec t with
    | none => simp [a] at h
    | some c =>
      cases b : codecs ts with
      | none => simp [a,b] at h
      | some ds => simp [a,b] at h; rw [← h,List.length_cons,List.length_cons,codecs_length b]

/-- Types with a codec whose encoding has no offset. -/
def allStatic (ts : List AbiType) : Bool := (codecs ts).any fun cs => cs.all fun c => !c.dynamic

/-- A static tuple is encoded as its members in its place, wherever it stands
    among the arguments and whatever offsets the others have. -/
theorem encode_flat {ps ts rest : List AbiType} {us vs ws : List AbiValue} (some : ts ≠ [])
    (static : allStatic ts = true) (before : us.length = ps.length) (size : vs.length = ts.length) :
    encode? (ps ++ .tuple ts :: rest) (us ++ .seq vs :: ws) = encode? (ps ++ (ts ++ rest)) (us ++ (vs ++ ws)) := by
  obtain ⟨cs,ok,h⟩ := Option.any_eq_true _ _ |>.mp static
  have h : Static cs := fun c m => by simpa using List.all_eq_true.mp h c m
  have any : cs.any Codec.dynamic = false := by
    simp only [List.any_eq_false,Bool.not_eq_true]; exact h
  have one : codec (.tuple ts) = Option.some (group cs) := by
    cases ts with
    | nil => exact absurd rfl some
    | cons => simp [codec,ok]
  unfold encode?
  rw [codecs_append,codecs_append,codecs_append,codecs,one,ok]
  cases p : codecs ps with
  | none => rfl
  | some ps' =>
    cases r : codecs rest with
    | none => rfl
    | some rest' =>
      show putFields (ps' ++ group cs :: rest') _ = putFields (ps' ++ (cs ++ rest')) _
      have width : headSize (ps' ++ group cs :: rest') = headSize (ps' ++ (cs ++ rest')) := by
        simp [headSize,group,any]
      unfold putFields
      rw [width,write_after (fun off => write_group h (size.trans (codecs_length ok).symm)) _ (before.trans (codecs_length p).symm)]

/-- So a call with a struct is the call with the struct's members. -/
theorem encodeCall_flat {sel : BitVec 32} {ps ts rest : List AbiType} {us vs ws : List AbiValue} (some : ts ≠ [])
    (static : allStatic ts = true) (before : us.length = ps.length) (size : vs.length = ts.length) :
    encodeCall sel (ps ++ .tuple ts :: rest) (us ++ .seq vs :: ws) = encodeCall sel (ps ++ (ts ++ rest)) (us ++ (vs ++ ws)) := by
  unfold encodeCall encodeTuple
  rw [encode_flat some static before size]

end SolidityABI
