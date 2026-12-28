/- What a place reads of a call that Solidity encodes: for `v` the value of an
   argument, `member k` of its place is the place of member `k` of `v`,
   `item i` that of element `i`, and a word is the one that was encoded. For a
   Spec, and in no statement.

   Nothing is said of other calldata, where a place can overlap another or be
   followed by bytes of its own, nor of a `string` or a fixed array inside
   another type, which `Place` does not read. -/
import Tarn.Tx.PlaceProof
import Tarn.Proof.AbiDispatch

namespace SolidityABI

/-! ### Lengths of encodings -/

/-- What a codec of the ABI writes is whole words, as many as its width says
    unless it stands behind the head. -/
private structure Good (c : Codec) : Prop where
  whole : c.width % 32 = 0
  positive : 0 < c.width
  apart : c.dynamic = true → c.width = 32
  put : ∀ {v b}, c.put v = some b → b.length % 32 = 0 ∧ (c.dynamic = false → b.length = c.width)

private theorem headSize_cons (c : Codec) (cs : List Codec) : headSize (c::cs) = c.width + headSize cs := by simp [headSize]

private theorem headSize_whole : ∀ {cs : List Codec}, (∀ c ∈ cs, Good c) → headSize cs % 32 = 0
  | [], _ => rfl
  | c::cs, h => by
    have a := (h c List.mem_cons_self).whole
    have b := headSize_whole fun c m => h c (List.mem_cons_of_mem _ m)
    rw [headSize_cons]; omega

private theorem write_good : ∀ {cs vs off h t}, (∀ c ∈ cs, Good c) → write cs vs off = some (h,t) →
    h.length = headSize cs ∧ t.length % 32 = 0 ∧ (cs.any Codec.dynamic = false → t = [])
  | [],[],_,_,_,_,e => by cases e; exact ⟨rfl,rfl,fun _ => rfl⟩
  | [],_::_,_,_,_,_,e | _::_,[],_,_,_,_,e => by cases e
  | c::cs,v::vs,off,h,t,g,e => by
    have good := g c List.mem_cons_self
    have rest := fun c m => g c (List.mem_cons_of_mem _ m)
    cases d : c.dynamic <;>
      simp only [write,d,ite_true,Bool.false_eq_true,ite_false,bind,pure,
        Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq,Prod.exists] at e
    · obtain ⟨b,put,h,t,w,rfl,rfl⟩ := e
      obtain ⟨a,b',c'⟩ := write_good rest w
      refine ⟨by rw [List.length_append,headSize_cons,a,(good.put put).2 d],b',fun all => c' ?_⟩
      simpa [d] using all
    · obtain ⟨b,put,_,_,h,t,w,rfl,rfl⟩ := e
      obtain ⟨a,b',_⟩ := write_good rest w
      have := (good.put put).1
      refine ⟨by rw [List.length_append,headSize_cons,a,len,good.apart d],by rw [List.length_append]; omega,fun all => ?_⟩
      simp [d] at all

private theorem group_good {cs : List Codec} (some : cs ≠ []) (g : ∀ c ∈ cs, Good c) : Good (group cs) := by
  have whole := headSize_whole g
  have positive : 0 < headSize cs := by
    cases cs with
    | nil => contradiction
    | cons c cs => have := (g c List.mem_cons_self).positive; rw [headSize_cons]; omega
  unfold group
  refine ⟨?_,?_,?_,?_⟩
  · dsimp only; split <;> first | rfl | exact whole
  · dsimp only; split <;> first | decide | exact positive
  · intro d; dsimp only at d ⊢; rw [d]; rfl
  · intro v b e
    cases v <;> simp only [putFields,Option.map_eq_some_iff,Prod.exists,reduceCtorEq] at e
    obtain ⟨h,t,w,rfl⟩ := e
    obtain ⟨a,b,c⟩ := write_good g w
    refine ⟨by rw [List.length_append]; omega,fun d => ?_⟩
    dsimp only at d ⊢
    rw [c d,d,List.append_nil,a]; rfl

private theorem replicate_good {n : Nat} {c : Codec} (g : Good c) : ∀ d ∈ List.replicate n c, Good d :=
  fun _ m => (List.eq_of_mem_replicate m) ▸ g

private theorem array_good {c : Codec} (g : Good c) : Good (arrayOf c) := by
  refine ⟨(rfl : 32 % 32 = 0),(by decide : 0 < 32),fun _ => rfl,?_⟩
  intro v b e
  cases v with
  | num | flag | bytes => cases e
  | seq vs =>
  simp only [arrayOf,putFields,bind,pure,Option.bind_eq_some_iff,Option.map_eq_some_iff,Prod.exists,Option.some.injEq] at e
  obtain ⟨_,_,_,⟨h,t,w,rfl⟩,_,_,rfl⟩ := e
  obtain ⟨a,b,_⟩ := write_good (replicate_good g) w
  have := headSize_whole (replicate_good g (n := vs.length))
  exact ⟨by simp only [List.length_append,len]; omega,fun d => by cases d⟩

private theorem scalar_good (ok) : Good (scalar ok) := by
  refine ⟨(rfl : 32 % 32 = 0),(by decide : 0 < 32),fun d => (by cases d),?_⟩
  intro v b e
  cases v <;> simp only [scalar,Option.ite_none_right_eq_some,Option.some.injEq,reduceCtorEq] at e
  rw [← e.2,len]; exact ⟨rfl,fun _ => rfl⟩

private theorem flag_good : Good flag := by
  refine ⟨(rfl : 32 % 32 = 0),(by decide : 0 < 32),fun d => (by cases d),?_⟩
  intro v b e
  cases v <;> simp only [flag,Option.some.injEq,reduceCtorEq] at e
  rw [← e,len]; exact ⟨rfl,fun _ => rfl⟩

private theorem blob_good {n : Option Nat} (small : ∀ k, n = some k → 1 ≤ k ∧ k ≤ 32) : Good (blob n) := by
  refine ⟨(rfl : 32 % 32 = 0),(by decide : 0 < 32),fun _ => rfl,?_⟩
  intro v b e
  cases v <;> simp only [blob,Option.ite_none_right_eq_some,Option.some.injEq,reduceCtorEq] at e
  rename_i a
  obtain ⟨⟨_,size⟩,rfl⟩ := e
  change _ ∧ (_ → _ = 32)
  have long : a.data.toList.length = a.size := rfl
  cases n with
  | none =>
    refine ⟨?_,fun d => by cases d⟩
    simp only [Option.isNone_none,ite_true,List.length_append,len,pad,List.length_replicate,long]; omega
  | some k =>
    have := small k rfl
    simp only [Option.getD_some] at size
    simp only [Option.isNone_some,Bool.false_eq_true,ite_false,List.nil_append,List.length_append,pad,List.length_replicate,long]
    exact ⟨by omega,fun _ => by omega⟩

mutual
private theorem codec_good : ∀ {t c}, codec t = some c → Good c
  | .uint n,c,e | .int n,c,e => by
    simp only [codec,Option.ite_none_right_eq_some,Option.some.injEq] at e
    rw [← e.2]; exact scalar_good _
  | .address,c,e => by simp only [codec,Option.some.injEq] at e; rw [← e]; exact scalar_good _
  | .bool,c,e => by simp only [codec,Option.some.injEq] at e; rw [← e]; exact flag_good
  | .fixedBytes n,c,e => by
    simp only [codec,Option.ite_none_right_eq_some,Option.some.injEq] at e
    rw [← e.2]; exact blob_good fun k h => by cases h; exact e.1
  | .bytes,c,e | .string,c,e => by simp only [codec,Option.some.injEq] at e; rw [← e]; exact blob_good fun k h => by cases h
  | .fixedArray t n,c,e => by
    simp only [codec,Option.ite_none_right_eq_some,Option.map_eq_some_iff] at e
    obtain ⟨pos,c',h,rfl⟩ := e
    refine group_good (by cases n <;> simp at pos ⊢) fun x m => ?_
    rw [List.eq_of_mem_replicate m]; exact codec_good h
  | .dynArray t,c,e => by
    simp only [codec,Option.map_eq_some_iff] at e
    obtain ⟨c',h,rfl⟩ := e
    exact array_good (codec_good h)
  | .tuple ts,c,e => by
    simp only [codec,Option.ite_none_left_eq_some,Option.map_eq_some_iff] at e
    obtain ⟨some,cs,h,rfl⟩ := e
    refine group_good ?_ (codecs_good h)
    cases ts with
    | nil => simp at some
    | cons t ts =>
      simp only [codecs,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
      obtain ⟨_,_,_,_,rfl⟩ := h; simp

private theorem codecs_good : ∀ {ts cs}, codecs ts = some cs → ∀ c ∈ cs, Good c
  | [],cs,e,c,m => by cases e; cases m
  | t::ts,cs,e,c,m => by
    simp only [codecs,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at e
    obtain ⟨d,h,ds,hs,rfl⟩ := e
    rcases List.mem_cons.mp m with rfl | m
    · exact codec_good h
    · exact codecs_good hs c m
end

/-- Where member `k` of a row of values is. One behind the head has its offset
    there. -/
private theorem write_at : ∀ {cs vs off h t}, (∀ c ∈ cs, Good c) → write cs vs off = some (h,t) → off % 32 = 0 →
    ∀ {cd : Tarn.Call} {base i k : Nat} {c : Codec}, Tarn.ABI.At cd (base+i) h → Tarn.ABI.At cd (base+off) t → cs[k]? = some c →
    ∃ v b, vs[k]? = some v ∧ c.put v = some b ∧
      if c.dynamic then ∃ rel, off ≤ rel ∧ rel % 32 = 0 ∧ rel < 2^256 ∧ rel + b.length ≤ off + t.length ∧
        Tarn.ABI.At cd (base+i+headSize (cs.take k)) (be 32 rel) ∧ Tarn.ABI.At cd (base+rel) b
      else Tarn.ABI.At cd (base+i+headSize (cs.take k)) b
  | [],_,_,_,_,_,_,_,_,_,_,_,_,_,_,e => by simp at e
  | _::_,[],_,_,_,_,e,_,_,_,_,_,_,_,_,_ => by cases e
  | c::cs,v::vs,off,h,t,g,e,al,cd,base,i,k,c',hh,ht,at_ => by
    have good := g c List.mem_cons_self
    have rest := fun c m => g c (List.mem_cons_of_mem _ m)
    cases d : c.dynamic <;>
      simp only [write,d,ite_true,Bool.false_eq_true,ite_false,bind,pure,
        Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq,Prod.exists] at e
    · obtain ⟨b,put,h,t,w,rfl,rfl⟩ := e
      obtain ⟨first,more⟩ := hh.split
      rw [(good.put put).2 d,Nat.add_assoc] at more
      cases k with
      | zero =>
        cases at_
        exact ⟨v,b,rfl,put,by rw [d]; simpa [headSize] using first⟩
      | succ k =>
        obtain ⟨v,b,a,p,l⟩ := write_at rest w al more ht (show cs[k]? = some c' from at_)
        refine ⟨v,b,a,p,?_⟩
        rw [List.take_succ_cons,headSize_cons,← Nat.add_assoc (base+i),Nat.add_assoc base]
        exact l
    · obtain ⟨b,put,_,small,h,t,w,rfl,rfl⟩ := e
      obtain ⟨first,more⟩ := hh.split
      obtain ⟨body,tail⟩ := ht.split
      rw [len,Nat.add_assoc] at more
      rw [Nat.add_assoc] at tail
      have even := (good.put put).1
      have small : off < 2^256 := by
        by_cases h : off < 2^256
        · exact h
        · simp [guard,h] at small
      cases k with
      | zero =>
        cases at_
        refine ⟨v,b,rfl,put,?_⟩
        rw [d]
        exact ⟨off,Nat.le_refl _,al,small,by rw [List.length_append]; omega,by simpa [headSize] using first,body⟩
      | succ k =>
        obtain ⟨v,b',a,p,l⟩ := write_at rest w (by omega) more tail (show cs[k]? = some c' from at_)
        refine ⟨v,b',a,p,?_⟩
        rw [List.take_succ_cons,headSize_cons,good.apart d,← Nat.add_assoc (base+i),Nat.add_assoc base]
        split at l
        · rename_i dyn
          obtain ⟨rel,a,b,c,e,f⟩ := l
          rw [ite_eq_left dyn]
          exact ⟨rel,by omega,b,c,by rw [List.length_append]; omega,f⟩
        · rename_i dyn
          rw [ite_eq_right dyn]; exact l

/-! ### What `Place` knows of a type -/

mutual
private theorem dynamic_eq : ∀ {t c}, codec t = some c → Tarn.Tx.dynamic t = c.dynamic
  | .uint n,c,e | .int n,c,e | .fixedBytes n,c,e => by
    simp only [codec,Option.ite_none_right_eq_some,Option.some.injEq] at e
    rw [← e.2]; rfl
  | .address,c,e | .bool,c,e | .bytes,c,e | .string,c,e => by
    simp only [codec,Option.some.injEq] at e; rw [← e]; rfl
  | .fixedArray t n,c,e => by
    simp only [codec,Option.ite_none_right_eq_some,Option.map_eq_some_iff] at e
    obtain ⟨pos,c',h,rfl⟩ := e
    rw [Tarn.Tx.dynamic,dynamic_eq h]
    cases n with
    | zero => cases pos
    | succ n => cases d : c'.dynamic <;> simp [group,List.replicate_succ,d]
  | .dynArray t,c,e => by
    simp only [codec,Option.map_eq_some_iff] at e
    obtain ⟨_,_,rfl⟩ := e; rfl
  | .tuple ts,c,e => by
    simp only [codec,Option.ite_none_left_eq_some,Option.map_eq_some_iff] at e
    obtain ⟨_,cs,h,rfl⟩ := e
    rw [Tarn.Tx.dynamic,any_eq h]; rfl

private theorem any_eq : ∀ {ts cs}, codecs ts = some cs → Tarn.Tx.dynamic.any ts = cs.any Codec.dynamic
  | [],cs,e => by cases e; rfl
  | t::ts,cs,e => by
    simp only [codecs,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at e
    obtain ⟨c,h,ds,hs,rfl⟩ := e
    rw [Tarn.Tx.dynamic.any,dynamic_eq h,any_eq hs,List.any_cons]
    cases c.dynamic <;> simp
end

private theorem headWords_eq {t c} (h : codec t = some c) : 32 * Tarn.Tx.headWords t = c.width := by
  have := (codec_good h).whole
  simp only [Tarn.Tx.headWords,h,Option.elim_some]
  omega

private theorem codecs_cons {t ts cs} (h : codecs (t::ts) = some cs) :
    ∃ c ds, codec t = some c ∧ codecs ts = some ds ∧ cs = c::ds := by
  simp only [codecs,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨c,h,ds,hs,rfl⟩ := h
  exact ⟨c,ds,h,hs,rfl⟩

private theorem headsWords_take : ∀ {ts cs} k, codecs ts = some cs →
    32 * Tarn.Tx.headsWords (ts.take k) = headSize (cs.take k)
  | [],_,_,h => by cases h; simp [Tarn.Tx.headsWords,headSize]
  | _::_,_,0,_ => rfl
  | t::ts,cs,k+1,h => by
    obtain ⟨c,ds,ht,hs,rfl⟩ := codecs_cons h
    have := headsWords_take k hs
    have := headWords_eq ht
    rw [List.take_succ_cons,List.take_succ_cons,headSize_cons]
    simp only [Tarn.Tx.headsWords,List.map_cons,List.sum_cons] at *
    omega

private theorem headsWords_eq {ts cs} (h : codecs ts = some cs) : 32 * Tarn.Tx.headsWords ts = headSize cs := by
  have := headsWords_take (ts.length + cs.length) h
  rwa [List.take_of_length_le (by omega),List.take_of_length_le (by omega)] at this

private theorem codecs_at : ∀ {ts cs k}, codecs ts = some cs → k < ts.length →
    ∃ c, cs[k]? = some c ∧ codec (Tarn.Tx.memberType ts k) = some c
  | [],_,_,_,h => by cases h
  | t::ts,cs,k,h,lt => by
    obtain ⟨c,ds,ht,hs,rfl⟩ := codecs_cons h
    cases k with
    | zero => exact ⟨c,rfl,ht⟩
    | succ k => exact codecs_at (k := k) hs (Nat.lt_of_succ_lt_succ lt)

private theorem slot_lt : ∀ {cs k c}, (∀ c ∈ cs, Good c) → cs[k]? = some c → headSize (cs.take k) + c.width ≤ headSize cs
  | [],_,_,_,h => by simp at h
  | d::cs,0,c,_,h => by cases h; rw [headSize_cons]; simp [headSize]
  | d::cs,k+1,c,g,h => by
    have := slot_lt (fun c m => g c (List.mem_cons_of_mem _ m)) (show cs[k]? = some c from h)
    rw [List.take_succ_cons,headSize_cons,headSize_cons]; omega

end SolidityABI

namespace Tarn.Tx.Place
open SolidityABI ABI

/-! ### The value at a place -/

/-- The place of `v` where its encoding starts at byte `start`. That of an
    array or of bytes has the length first. -/
def of (start : Nat) (v : AbiValue) : (t : AbiType) → Place t
  | .bytes | .dynArray _ => ⟨start+32,ABI.count v⟩
  | _ => ⟨start,0⟩

/-- `p` is the place of `v`: the encoding of `v` lies there, and all of it in
    the calldata. -/
def Holds (cd : TxCall) (t : AbiType) (v : AbiValue) (p : Place t) : Prop :=
  ∃ c b start, codec t = some c ∧ c.put v = some b ∧ ABI.At cd.toCall start b ∧ start + b.length ≤ dataSize cd.toCall ∧ p = of start v t

/-- The types that `part` reads. -/
def readable : AbiType → Bool
  | .string | .fixedArray _ _ => false
  | _ => true

/-- What follows a read that gives `a` goes on with `a`. -/
theorem bind_ok {α β : Type} {x : View α} {k : α → View β} {cd s a} (h : x cd s = .ok a) : (x >>= k) cd s = k a cd s := by
  show (x cd s).bind _ = _
  rw [h]; rfl

private theorem need_ok {p : Prop} [Decidable p] {cd s} (h : p) : View.need (decide p) cd s = .ok () := by
  unfold View.need; rw [decide_eq_true h]; rfl

private theorem size_lt (cd : Call) : dataSize cd < 2^256 := Nat.mod_lt _ (by decide)

private theorem sub {a b : Nat} (lt : a < 2^256) (le : b ≤ a) : wsub a b = a - b := by
  rw [wsub,Nat.add_sub_assoc le,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

private theorem add {a b : Nat} (lt : a + b < 2^256) : wadd a b = a + b := Nat.mod_eq_of_lt lt

private theorem mul {a b : Nat} (lt : a * b < 2^256) : wmul a b = a * b := Nat.mod_eq_of_lt lt

private theorem astray_ok {n rel base slot words : Nat} (small : n < 2^256) (a : base ≤ n) (b : slot < words)
    (c : rel % 32 = 0) (d : 32*words ≤ rel) (e : base + rel ≤ n) : astray n rel base slot words = 0 := by
  have s := sub small a
  have e1 : wlt n base = 0 := ite_eq_right (by omega)
  have e2 : wlt slot words = 1 := ite_eq_left b
  have e3 : wmod rel 32 = 0 := c
  have e4 : wlt (wdiv rel 32) words = 0 := ite_eq_right (by change ¬ rel/32 < words; omega)
  have e5 : wlt (wsub n base) rel = 0 := ite_eq_right (by rw [s]; omega)
  rw [astray,e1,e2,e3,e4,e5]; rfl

/-- What the head at `base` says of the value in `slot`. -/
private def Leads (cd : Call) (c : SolidityABI.Codec) (b : Bytes) (base slot words : Nat) : Prop :=
  if c.dynamic then ∃ rel, 32*words ≤ rel ∧ rel % 32 = 0 ∧ base + rel + b.length ≤ dataSize cd ∧
    ABI.At cd (base + 32*slot) (be 32 rel) ∧ ABI.At cd (base+rel) b
  else ABI.At cd (base + 32*slot) b ∧ base + 32*slot + b.length ≤ dataSize cd

private theorem tail_ok {cd : TxCall} {own : Own} {base slot words rel n : Nat} {cap : Nat → Nat} (small : dataSize cd.toCall < 2^256)
    (ptr : wadd base rel = base + rel) (slot_ : wadd base (wmul 32 slot) = base + 32*slot)
    (read : cd.toCall.word (base + 32*slot) = rel) (ok : astray (dataSize cd.toCall) rel base slot words = 0)
    (fits : base + rel + 32 ≤ dataSize cd.toCall) (count : cd.toCall.word (base + rel) = n)
    (room : n ≤ cap (wdiv (dataSize cd.toCall - (base+rel+32)) 32)) :
    (show View (Nat × Nat) from fun cd _ => Prelude.abiTailAt cd.toCall base slot cap words) cd own = .ok (base + rel + 32,n) := by
  have next : wadd (base+rel) 32 = base+rel+32 := add (by omega)
  have a : wlt (wsub (dataSize cd.toCall) (base+rel)) 32 = 0 := ite_eq_right (by rw [sub small (by omega)]; omega)
  have b : wlt (cap (wdiv (dataSize cd.toCall - (base+rel+32)) 32)) n = 0 := ite_eq_right (by omega)
  dsimp only
  simp only [tail_with,slot_,read,ptr,count,ok,next,short,sub small fits,a,b]
  rfl

private theorem headSize_replicate (n : Nat) (c : SolidityABI.Codec) : headSize (List.replicate n c) = n * c.width := by
  simp [headSize]

private theorem part_ok {cd : TxCall} {own : Own} {base slot words : Nat} {t c v b}
    (hc : codec t = some c) (hp : c.put v = some b) (reads : readable t = true)
    (inside : c.dynamic = true → slot < words ∧ base + 32*words ≤ dataSize cd.toCall)
    (short : dataSize cd.toCall < 2^64) (l : Leads cd.toCall c b base slot words) :
    ∃ p, part base slot words t cd own = .ok p ∧ Holds cd t v p := by
  have small := size_lt cd.toCall
  unfold Leads at l
  cases d : c.dynamic with
  | false =>
    rw [d] at l
    obtain ⟨here,fits⟩ := l
    have slot_ : wadd base (wmul 32 slot) = base + 32*slot := by rw [mul (by omega),add (by omega)]
    have dyn := dynamic_eq hc
    rw [d] at dyn
    refine ⟨of (base + 32*slot) v t,?_,c,b,_,hc,hp,here,fits,rfl⟩
    cases t <;> first
      | contradiction
      | rfl
      | (simp only [part,slot_]; rfl)
      | (simp only [Tarn.Tx.dynamic] at dyn
         simp only [part,dyn,slot_,Bool.false_eq_true,ite_false]; rfl)
  | true =>
    rw [d] at l
    obtain ⟨rel,far,even,fits,off,here⟩ := l
    obtain ⟨inside,room⟩ := inside d
    have slot_ : wadd base (wmul 32 slot) = base + 32*slot := by rw [mul (by omega),add (by omega)]
    have dyn := dynamic_eq hc
    rw [d] at dyn
    have read := off.word (show rel < W by change rel < 2^256; omega)
    have ptr : wadd base rel = base + rel := add (by omega)
    have ok := astray_ok small (by omega : base ≤ _) inside even far (by omega : base + rel ≤ _)
    refine ⟨of (base + rel) v t,?_,c,b,_,hc,hp,here,fits,rfl⟩
    cases t with
    | string | fixedArray => cases reads
    | uint | int | address | bool | fixedBytes => cases dyn
    | bytes =>
      simp only [codec,Option.some.injEq] at hc
      subst hc
      cases v <;> simp only [SolidityABI.blob,Option.ite_none_right_eq_some,Option.some.injEq,reduceCtorEq] at hp
      rename_i a
      obtain ⟨⟨size,_⟩,rfl⟩ := hp
      simp only [Option.isNone_none,ite_true] at here fits
      have even' := (blob_good (n := none) (fun k h => by cases h)).put (v := .bytes a) (b := be 32 a.size ++ (a.data.toList ++ SolidityABI.pad a.size))
        (by simp only [SolidityABI.blob,Option.getD_none,Option.isNone_none]; rw [ite_eq_left ⟨size,trivial⟩]; rfl)
      have even' := even'.1
      simp only [List.length_append,len] at fits even'
      have count := here.split.1.word size
      have long : a.size ≤ a.data.toList.length := Nat.le_of_eq (by cases a; simp [ByteArray.size])
      have tail := tail_ok (own := own) (cap := fun n => wmul n 32) small ptr slot_ read ok (by omega) count (by
        have e : wdiv (dataSize cd.toCall - (base+rel+32)) 32 = (dataSize cd.toCall - (base+rel+32))/32 := rfl
        rw [e,mul (by omega)]; omega)
      exact (bind_ok (x := blob base slot words) tail).trans (bind_ok (need_ok (by omega)))
    | dynArray t =>
      simp only [codec,Option.map_eq_some_iff] at hc
      obtain ⟨c,hc,rfl⟩ := hc
      cases v with
      | num | flag | bytes => cases hp
      | seq vs =>
      simp only [arrayOf,putFields,bind,pure,Option.bind_eq_some_iff,Option.map_eq_some_iff,Prod.exists,Option.some.injEq] at hp
      obtain ⟨_,many,_,⟨h,t',w,rfl⟩,_,_,rfl⟩ := hp
      have many : vs.length < 2^256 := by
        by_cases h : vs.length < 2^256
        · exact h
        · simp [_root_.guard,h] at many
      have g := codec_good hc
      have heads := (write_good (replicate_good g) w).1
      rw [headSize_replicate] at heads
      have each := headWords_eq hc
      have pos := g.positive
      simp only [List.length_append,len,heads] at fits
      have count := here.split.1.word many
      have tail := tail_ok (own := own) (cap := fun n => wdiv n (headWords t)) small ptr slot_ read ok (by omega) count (by
        have e : wdiv (dataSize cd.toCall - (base+rel+32)) 32 = (dataSize cd.toCall - (base+rel+32))/32 := rfl
        rw [e]
        unfold wdiv
        rw [ite_eq_right (by omega : ¬ headWords t = 0),Nat.div_div_eq_div_mul,each]
        exact (Nat.le_div_iff_mul_le pos).mpr (by omega))
      have few : vs.length ≤ vs.length * c.width := Nat.le_mul_of_pos_right _ pos
      exact (bind_ok (x := elements (headWords t) base slot words) tail).trans (bind_ok (need_ok (by omega)))
    | tuple ts =>
      simp only [codec,Option.ite_none_left_eq_some,Option.map_eq_some_iff] at hc
      obtain ⟨_,cs,hc,rfl⟩ := hc
      cases v with
      | num | flag | bytes => cases hp
      | seq vs =>
      simp only [group,putFields,Option.map_eq_some_iff,Prod.exists] at hp
      obtain ⟨h,t',w,rfl⟩ := hp
      have heads := (write_good (codecs_good hc) w).1
      have each := headsWords_eq hc
      rw [List.length_append,heads] at fits
      simp only [Tarn.Tx.dynamic] at dyn
      simp only [part,dyn,ite_true]
      have point : pointer base slot words cd own = .ok (base + rel) := by
        unfold pointer Prelude.abiPointer
        simp only [pointer_with,slot_,read,ok,ptr,ite_true]
      rw [bind_ok point]
      unfold struct
      have size : (liftM (Core.callSize : Surface.Pure Nat) : View Nat) cd own = .ok (dataSize cd.toCall) := by
        unfold Core.callSize; rfl
      rw [bind_ok size,bind_ok (need_ok (by rw [each,sub small (by omega)]; omega))]
      rfl

/-- The heads of a row of values and what they lead to. -/
private theorem leads {cd : TxCall} {cs vs h t base k c} (g : ∀ c ∈ cs, Good c) (w : SolidityABI.write cs vs (headSize cs) = some (h,t))
    (here : ABI.At cd.toCall base (h ++ t)) (room : base + (h ++ t).length ≤ dataSize cd.toCall) (at_ : cs[k]? = some c)
    {slot words : Nat} (hs : 32*slot = headSize (cs.take k)) (hw : c.dynamic = true → 32*words = headSize cs) :
    ∃ v b, vs[k]? = some v ∧ c.put v = some b ∧ Leads cd.toCall c b base slot words := by
  obtain ⟨hh,ht⟩ := here.split
  have len := (write_good g w).1
  rw [len] at ht
  rw [List.length_append,len] at room
  obtain ⟨v,b,a,p,l⟩ := write_at (i := 0) g w (headSize_whole g) hh ht at_
  refine ⟨v,b,a,p,?_⟩
  have good := g c (List.mem_of_getElem? at_)
  have last := slot_lt g at_
  unfold Leads
  rw [Nat.add_zero,← hs] at l
  split at l
  · rename_i d
    obtain ⟨rel,far,even,_,fits,x,y⟩ := l
    rw [ite_eq_left d]
    exact ⟨rel,by have := hw d; omega,even,by omega,x,y⟩
  · rename_i d
    rw [ite_eq_right d]
    have := (good.put p).2 (by simpa using d)
    exact ⟨l,by omega⟩

/-- Member `k` of the place of a struct is the place of its member `k`. Of
    2^64 bytes of calldata or more, which no transaction can pay for, this and
    the next say nothing: a length may be too large there. -/
theorem member_ok {cd : TxCall} {own : Own} {ts : List AbiType} {vs : List AbiValue} {p : Place (.tuple ts)} {k : Nat}
    (h : Holds cd (.tuple ts) (.seq vs) p) (lt : k < ts.length) (short : dataSize cd.toCall < 2^64)
    (reads : readable (memberType ts k) = true) :
    ∃ v q, vs[k]? = some v ∧ p.member k cd own = .ok q ∧ Holds cd (memberType ts k) v q := by
  obtain ⟨_,b,start,hc,hp,here,room,rfl⟩ := h
  simp only [codec,Option.ite_none_left_eq_some,Option.map_eq_some_iff] at hc
  obtain ⟨_,cs,hc,rfl⟩ := hc
  simp only [group,putFields,Option.map_eq_some_iff,Prod.exists] at hp
  obtain ⟨h,t,w,rfl⟩ := hp
  obtain ⟨c,at_,ht⟩ := codecs_at hc lt
  have good := codecs_good hc
  have all := headsWords_eq hc
  have slot := headsWords_take k hc
  obtain ⟨v,b,a,put,l⟩ := leads good w here room at_ slot fun _ => all
  have last := slot_lt good at_
  have pos := (codec_good ht).positive
  rw [List.length_append,(write_good good w).1] at room
  obtain ⟨q,e,holds⟩ := part_ok (own := own) ht put reads (fun _ => ⟨by omega,by omega⟩) short l
  exact ⟨v,q,a,e,holds⟩

/-- Element `i` of the place of an array is the place of its element `i`. -/
theorem item_ok {cd : TxCall} {own : Own} {t : AbiType} {vs : List AbiValue} {p : Place (.dynArray t)} {i : Nat}
    (h : Holds cd (.dynArray t) (.seq vs) p) (lt : i < vs.length) (short : dataSize cd.toCall < 2^64)
    (reads : readable t = true) :
    ∃ v q, vs[i]? = some v ∧ p.item i cd own = .ok q ∧ Holds cd t v q := by
  obtain ⟨_,b,start,hc,hp,here,room,rfl⟩ := h
  simp only [codec,Option.map_eq_some_iff] at hc
  obtain ⟨c,hc,rfl⟩ := hc
  simp only [arrayOf,putFields,bind,pure,Option.bind_eq_some_iff,Option.map_eq_some_iff,Prod.exists,Option.some.injEq] at hp
  obtain ⟨_,_,_,⟨h,t',w,rfl⟩,_,_,rfl⟩ := hp
  have g := codec_good hc
  have good := replicate_good (n := vs.length) g
  have each := headWords_eq hc
  have pos := g.positive
  have small := size_lt cd.toCall
  have body := here.split.2
  rw [len] at body
  rw [List.length_append,len,← Nat.add_assoc] at room
  have at_ : (List.replicate vs.length c)[i]? = some c := by simp [lt]
  have slot : 32*(i * headWords t) = headSize ((List.replicate vs.length c).take i) := by
    rw [List.take_replicate,Nat.min_eq_left (Nat.le_of_lt lt),headSize_replicate,← each,Nat.mul_left_comm]
  obtain ⟨v,b,a,put,l⟩ := leads good w body room at_ slot (words := vs.length) fun d => by
    rw [headSize_replicate,g.apart d,Nat.mul_comm]
  have last := slot_lt good at_
  rw [List.length_append,(write_good good w).1] at room
  have total := headSize_replicate vs.length c
  have one : c.dynamic = true → headWords t = 1 := fun d => by have := g.apart d; omega
  have index : wmul i (headWords t) = i * headWords t := mul (by omega)
  obtain ⟨q,e,holds⟩ := part_ok (own := own) hc put reads
    (fun d => ⟨by rw [one d,Nat.mul_one]; exact lt,by rw [g.apart d] at total; omega⟩) short l
  refine ⟨v,q,a,?_,holds⟩
  rw [← index] at e
  exact (bind_ok (need_ok lt)).trans e

/-! ### What a word and bytes read -/

private theorem scalar_put {ok v b} (h : (scalar ok).put v = some b) : ∃ x, v = .num x ∧ x < 2^256 ∧ ok x = true ∧ b = be 32 x := by
  cases v <;> simp only [scalar,Option.ite_none_right_eq_some,Option.some.injEq,reduceCtorEq] at h
  exact ⟨_,rfl,h.1.1,h.1.2,h.2.symm⟩

private theorem argument_ok {cd : TxCall} {own : Own} {i x : Nat} (h : ABI.At cd.toCall i (be 32 x)) (lt : x < 2^256) :
    View.argument i cd own = .ok ⟨x,lt⟩ := by
  unfold View.argument
  congr 1
  simp only [h.word lt]

theorem uint_ok {cd : TxCall} {own : Own} {bits : Nat} {v : AbiValue} {p : Place (.uint bits)} (h : Holds cd (.uint bits) v p) :
    ∃ x, ∃ lt : x < 2^256, v = .num x ∧ x < 2^bits ∧ p.uint cd own = .ok ⟨x,lt⟩ := by
  obtain ⟨_,b,start,hc,hp,here,_,rfl⟩ := h
  simp only [codec,Option.ite_none_right_eq_some,Option.some.injEq] at hc
  obtain ⟨_,rfl⟩ := hc
  obtain ⟨x,rfl,lt,fit,rfl⟩ := scalar_put hp
  have fit : x < 2^bits := by simpa using fit
  exact ⟨x,lt,rfl,fit,(bind_ok (argument_ok here lt)).trans (bind_ok (need_ok (by change x ≤ _; omega)))⟩

theorem uint256_ok {cd : TxCall} {own : Own} {v : AbiValue} {p : Place (.uint 256)} (h : Holds cd (.uint 256) v p) :
    ∃ x, ∃ lt : x < 2^256, v = .num x ∧ p.uint256 cd own = .ok ⟨x,lt⟩ := by
  obtain ⟨_,b,start,hc,hp,here,_,rfl⟩ := h
  simp only [codec,Option.ite_none_right_eq_some,Option.some.injEq] at hc
  obtain ⟨_,rfl⟩ := hc
  obtain ⟨x,rfl,lt,_,rfl⟩ := scalar_put hp
  exact ⟨x,lt,rfl,argument_ok here lt⟩

theorem address_ok {cd : TxCall} {own : Own} {v : AbiValue} {p : Place .address} (h : Holds cd .address v p) :
    ∃ x, v = .num x ∧ x < 2^160 ∧ p.address cd own = .ok (Address.ofWord x) := by
  obtain ⟨_,b,start,hc,hp,here,_,rfl⟩ := h
  simp only [codec,Option.some.injEq] at hc
  subst hc
  obtain ⟨x,rfl,lt,fit,rfl⟩ := scalar_put hp
  have fit : x < 2^160 := by simpa using fit
  exact ⟨x,rfl,fit,(bind_ok (argument_ok here lt)).trans (bind_ok (need_ok (by change x ≤ _; omega)))⟩

theorem bool_ok {cd : TxCall} {own : Own} {v : AbiValue} {p : Place .bool} (h : Holds cd .bool v p) :
    ∃ b, v = .flag b ∧ p.bool cd own = .ok b := by
  obtain ⟨_,b,start,hc,hp,here,_,rfl⟩ := h
  simp only [codec,Option.some.injEq] at hc
  subst hc
  cases v with
  | num | bytes | seq => cases hp
  | flag b =>
  cases hp
  refine ⟨b,rfl,(bind_ok (argument_ok here (by cases b <;> decide))).trans ((bind_ok (need_ok ?_)).trans ?_)⟩
  · change b.toNat ≤ 1; cases b <;> decide
  · cases b <;> rfl

/-- An integer with a sign is its word of 256 bits, as in the encoding. -/
theorem int_ok {cd : TxCall} {own : Own} {bits : Nat} {v : AbiValue} {p : Place (.int bits)} (h : Holds cd (.int bits) v p) :
    ∃ x, ∃ lt : x < 2^256, v = .num x ∧ p.int cd own = .ok ⟨x,lt⟩ := by
  obtain ⟨_,b,start,hc,hp,here,_,rfl⟩ := h
  simp only [codec,Option.ite_none_right_eq_some,Option.some.injEq] at hc
  obtain ⟨ok,rfl⟩ := hc
  obtain ⟨x,rfl,lt,fit,rfl⟩ := scalar_put hp
  refine ⟨x,lt,rfl,(bind_ok (argument_ok here lt)).trans (bind_ok (need_ok ?_))⟩
  simp only [bitsOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  simp only [Bool.or_eq_true,decide_eq_true_eq] at fit
  have two : 2^bits = 2 * 2^(bits-1) := by rw [← Nat.pow_succ']; congr 1; omega
  have big : 2^bits ≤ 2^256 := Nat.pow_le_pow_right (by decide) ok.1.2
  have some : 0 < 2^(bits-1) := Nat.two_pow_pos _
  change (2^(bits-1) + x) % 2^256 ≤ _
  omega

theorem bytes32_ok {cd : TxCall} {own : Own} {v : AbiValue} {p : Place (.fixedBytes 32)} (h : Holds cd (.fixedBytes 32) v p) :
    ∃ a w, v = .bytes a ∧ a.size = 32 ∧ w.val = SolidityABI.number a.data.toList ∧ p.bytes32 cd own = .ok w := by
  obtain ⟨_,b,start,hc,hp,here,_,rfl⟩ := h
  simp only [codec,Option.ite_none_right_eq_some,Option.some.injEq] at hc
  obtain ⟨_,rfl⟩ := hc
  cases v with
  | num | flag | seq => cases hp
  | bytes a =>
  simp only [SolidityABI.blob,Option.ite_none_right_eq_some,Option.some.injEq] at hp
  obtain ⟨⟨_,size⟩,rfl⟩ := hp
  have size : a.size = 32 := size.symm
  have e : pad a.size = [] := by rw [size]; rfl
  simp only [Option.isNone_some,Bool.false_eq_true,ite_false,List.nil_append,e,List.append_nil] at here
  have long : a.data.toList.length = 32 := size
  refine ⟨a,_,rfl,size,?_,rfl⟩
  unfold ABI.At at here
  rw [long] at here
  change loadWord cd.toCall.data start = _
  rw [loadWord,here,ABI.number_eq]

/-- `bytes` have their length, and lie where the place says. -/
theorem bytes_ok {cd : TxCall} {own : Own} {v : AbiValue} {p : Place .bytes} (h : Holds cd .bytes v p) :
    ∃ a, v = .bytes a ∧ p.bytes cd own = .ok ⟨p.at_,a.size⟩ ∧ ABI.At cd.toCall p.at_ a.data.toList := by
  obtain ⟨_,b,start,hc,hp,here,_,rfl⟩ := h
  simp only [codec,Option.some.injEq] at hc
  subst hc
  cases v <;> simp only [SolidityABI.blob,Option.ite_none_right_eq_some,Option.some.injEq,reduceCtorEq] at hp
  obtain ⟨_,rfl⟩ := hp
  have body := here.split.2.split.1
  rw [show (if (none : Option Nat).isNone = true then be 32 _ else []).length = 32 from len _ _] at body
  exact ⟨_,rfl,rfl,body⟩

/-! ### The arguments of a call -/

/-- The place of a struct is what `struct` makes of its first byte. -/
theorem struct_ok {cd : TxCall} {own : Own} {ts : List AbiType} {v : AbiValue} {start : Nat} (h : Holds cd (.tuple ts) v ⟨start,0⟩) :
    struct start cd own = .ok (⟨start,0⟩ : Place (.tuple ts)) := by
  obtain ⟨_,b,start,hc,hp,here,room,e⟩ := h
  cases e
  simp only [codec,Option.ite_none_left_eq_some,Option.map_eq_some_iff] at hc
  obtain ⟨_,cs,hc,rfl⟩ := hc
  cases v with
  | num | flag | bytes => cases hp
  | seq vs =>
  simp only [group,putFields,Option.map_eq_some_iff,Prod.exists] at hp
  obtain ⟨h,t,w,rfl⟩ := hp
  rw [List.length_append,(write_good (codecs_good hc) w).1] at room
  have size : (liftM (Core.callSize : Surface.Pure Nat) : View Nat) cd own = .ok (dataSize cd.toCall) := by
    unfold Core.callSize; rfl
  unfold struct
  rw [bind_ok size,bind_ok (need_ok (by rw [headsWords_eq hc,sub (size_lt _) (by omega)]; omega))]
  rfl

/-- The place of an array is what `array` makes of its first element and its
    length. -/
theorem array_ok {cd : TxCall} {own : Own} {t : AbiType} {v : AbiValue} {start n : Nat} (h : Holds cd (.dynArray t) v ⟨start,n⟩)
    (short : dataSize cd.toCall < 2^64) : array (start,n) cd own = .ok (⟨start,n⟩ : Place (.dynArray t)) := by
  obtain ⟨_,b,start,hc,hp,here,room,e⟩ := h
  cases e
  simp only [codec,Option.map_eq_some_iff] at hc
  obtain ⟨c,hc,rfl⟩ := hc
  cases v with
  | num | flag | bytes => cases hp
  | seq vs =>
  simp only [arrayOf,putFields,bind,pure,Option.bind_eq_some_iff,Option.map_eq_some_iff,Prod.exists,Option.some.injEq] at hp
  obtain ⟨_,_,_,⟨h,t',w,rfl⟩,_,_,rfl⟩ := hp
  have g := codec_good hc
  rw [List.length_append,len,List.length_append,(write_good (replicate_good g) w).1,headSize_replicate] at room
  have each := headWords_eq hc
  have pos := g.positive
  have size : (liftM (Core.callSize : Surface.Pure Nat) : View Nat) cd own = .ok (dataSize cd.toCall) := by
    unfold Core.callSize; rfl
  have few : vs.length ≤ vs.length * c.width := Nat.le_mul_of_pos_right _ pos
  have sized : sized (start+32,vs.length) cd own = .ok (⟨start+32,vs.length⟩ : Place (.dynArray t)) := bind_ok (need_ok (by omega))
  unfold array
  split
  · exact sized
  unfold fits
  refine (bind_ok ((bind_ok size).trans (need_ok ?_))).trans sized
  change vs.length ≤ wdiv (wsub _ (start+32)) (32 * headWords t)
  rw [each,sub (size_lt _) (by omega),wdiv,ite_eq_right (by omega)]
  exact (Nat.le_div_iff_mul_le pos).mpr (by omega)

private theorem codecs_width : ∀ {ps vs cs}, Valid ps vs → codecs (abiTypes ps) = some cs → headSize cs = 32 * width ps
  | [],_,_,_,h => by cases h; rfl
  | _::_,[],_,v,_ => v.elim
  | p::ps,_::_,_,⟨fit,rest⟩,h => by
    obtain ⟨c,eq,_,size,_⟩ := fit.codec_ok
    obtain ⟨_,ds,e,hs,rfl⟩ := codecs_cons (show codecs (p.toAbiType :: abiTypes ps) = _ from h)
    cases eq.symm.trans e
    have := codecs_width rest hs
    rw [headSize_cons,this,size]
    simp only [width,List.map_cons,List.sum_cons]
    omega

/-- What a method gets for its parameters: for a struct with a dynamic member
    and for an array the place of the value that was encoded. -/
def Given (cd : TxCall) : List AbiParam → List AbiValue → Nat → Nat → Prop
  | p :: ps, v :: vs, i, off =>
    (match p with
      | .tuple ts _ true => Holds cd (.tuple ts) v ⟨4+off,0⟩
      | .tail (some t) _ => Holds cd (.dynArray t) v ⟨36+off,ABI.count v⟩
      | _ => True) ∧ Given cd ps vs (i+p.width) (off+p.tailSize v)
  | _, _, _, _ => True

private theorem given_ok {cd : TxCall} : ∀ {ps vs cs off h t i}, Valid ps vs → codecs (abiTypes ps) = some cs →
    SolidityABI.write cs vs off = some (h,t) → Bodies cd.toCall ps vs i off → 4+off+t.length ≤ dataSize cd.toCall → Given cd ps vs i off
  | [],_,_,_,_,_,_,_,_,_,_,_ => trivial
  | _::_,[],_,_,_,_,_,v,_,_,_,_ => v.elim
  | p::ps,v::vs,cs,off,h,t,i,⟨fit,rest⟩,hc,hw,⟨body,bodies⟩,room => by
    obtain ⟨c,eq,put,_,dyn⟩ := fit.codec_ok
    obtain ⟨_,cs,e,hs,rfl⟩ := codecs_cons (show codecs (p.toAbiType :: abiTypes ps) = _ from hc)
    cases eq.symm.trans e
    have both : (p.dynamic = true → 4+off+(p.body v).length ≤ dataSize cd.toCall) ∧
        Given cd ps vs (i+p.width) (off+p.tailSize v) := by
      cases d : p.dynamic <;>
        simp only [SolidityABI.write,dyn,d,put,ite_true,Bool.false_eq_true,ite_false,bind,pure,
          Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq,Prod.exists] at hw
      · obtain ⟨_,rfl,h,t,w,rfl,rfl⟩ := hw
        refine ⟨fun d => (by cases d),?_⟩
        have e : p.tailSize v = 0 := by rw [AbiParam.tailSize,d]; rfl
        rw [e] at bodies ⊢
        exact given_ok rest hs w bodies room
      · obtain ⟨_,rfl,_,_,h,t,w,rfl,rfl⟩ := hw
        rw [List.length_append] at room
        refine ⟨fun _ => by omega,?_⟩
        have e : p.tailSize v = (p.body v).length := by rw [AbiParam.tailSize,d]; rfl
        rw [e] at bodies ⊢
        exact given_ok rest hs w bodies (by omega)
    refine ⟨?_,both.2⟩
    have fits := both.1
    split
    · exact ⟨c,_,4+off,eq,put,body,fits rfl,rfl⟩
    · exact ⟨c,_,4+off,eq,put,body,fits rfl,by rw [of]; congr 1; omega⟩
    · trivial

/-- The places that `Main` gets from a call as Solidity encodes it. The bytes
    of `Given` are those of `decodeArgs`. -/
theorem given {α : Type} {m : MethodOf α} {vs : List AbiValue} (ok : Canonical m vs) (chain : Chain) (amount : Nat := 0)
    {cd : TxCall} (e : cd.toCall = m.input chain vs amount) : Given cd m.params vs 0 (32 * width m.params) := by
  obtain ⟨_,_,_,bodies,_⟩ := ok.layout chain amount
  have wf := ok.encoded
  simp only [WellFormed,Option.isSome_iff_exists,encode?,Option.bind_eq_some_iff,
    putFields,Option.map_eq_some_iff,Prod.exists] at wf
  obtain ⟨_,cs,hc,h,t,hw,rfl⟩ := wf
  have heads : headSize cs = 32 * width m.params := codecs_width ok.valid hc
  have long := (write_good (codecs_good hc) hw).1
  rw [heads] at hw long
  have eq : (encodeCall m.selector (abiTypes m.params) vs).data.toList = be 4 m.selector.toNat ++ (h ++ t) := by
    simp [encodeCall,encodeTuple,encode?,hc,putFields,heads,hw,pack]
  have size : dataSize cd.toCall = 4 + 32*width m.params + t.length := by
    have n := congrArg List.length eq
    simp [len] at n
    rw [e]
    change (encodeCall ..).size % W = _
    rw [Nat.mod_eq_of_lt ok.size,n]; omega
  exact given_ok ok.valid hc hw (e ▸ bodies) (by omega)

end Tarn.Tx.Place
