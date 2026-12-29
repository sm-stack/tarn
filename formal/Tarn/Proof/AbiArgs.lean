/- `encoded` of `Tx/Calls` is the encoding of Solidity: for values of any types
   of the ABI, `Arg.of` says which arguments they are, a struct inside a struct
   and an array of arrays included, and `encoded_eq` that their bytes are those
   of `SolidityABI.encode?`. For a Spec and for a reader of `Calls`, and in no
   statement. -/
import Tarn.Tx.DynamicProof
import Tarn.Proof.AbiPlace
import Tarn.Proof.AbiWords

namespace Tarn.Tx
open SolidityABI

/-- The numbers of some bytes. -/
def nats (b : Bytes) : List Nat := b.map UInt8.toNat

mutual
/-- A value as arguments: a word for each one of its words, or one tail. A value
    that is none of its type has no words. -/
def Arg.of : AbiType → AbiValue → List Arg
  | .bool, .flag b => [.word b.toNat]
  | .fixedBytes _, .bytes b => [.word (SolidityABI.number (b.data.toList ++ pad b.size))]
  | .bytes, .bytes b | .string, .bytes b => [.ofBytes (nats b.data.toList)]
  | .dynArray t, .seq vs => [.ofArray vs.length (ofEach t vs)]
  | .fixedArray t _, .seq vs => if dynamic t then [.ofStruct (ofEach t vs)] else ofEach t vs
  | .tuple ts, .seq vs => if dynamic.any ts then [.ofStruct (ofAll ts vs)] else ofAll ts vs
  | _, .num x => [.word x]
  | _, _ => []

/-- The members of a struct, or the arguments of a call. -/
def Arg.ofAll : List AbiType → List AbiValue → List Arg
  | t :: ts, v :: vs => Arg.of t v ++ ofAll ts vs
  | _, _ => []

def Arg.ofEach (t : AbiType) : List AbiValue → List Arg
  | v :: vs => Arg.of t v ++ ofEach t vs
  | [] => []
end

private theorem nats_append (a b : Bytes) : nats (a ++ b) = nats a ++ nats b := List.map_append

private theorem nats_number (b : Bytes) : bytesOf b.length (SolidityABI.number b) = nats b := by
  suffices h : ∀ (r : Bytes), bytesOf r.reverse.length (SolidityABI.number r.reverse) = nats r.reverse by
    simpa using h b.reverse
  intro r
  induction r with
  | nil => rfl
  | cons x r ih =>
    have lt := x.toNat_lt
    have step : SolidityABI.number (r.reverse ++ [x]) = 256 * SolidityABI.number r.reverse + x.toNat := by
      simp [SolidityABI.number,List.foldl_append]
    rw [List.reverse_cons,step,nats_append,← ih,List.length_append]
    show (_ % 256 :: bytesRev _ (_ / 256)).reverse = _
    rw [List.reverse_cons,show (256 * SolidityABI.number r.reverse + x.toNat) / 256 = SolidityABI.number r.reverse by omega,
      show (256 * SolidityABI.number r.reverse + x.toNat) % 256 = x.toNat by omega]
    rfl

/-- The arguments `as` are what a codec writes: its words, or its bytes as one
    tail. -/
private def Lays (c : SolidityABI.Codec) (b : Bytes) (as : List Arg) : Prop :=
  if c.dynamic then c.width = 32 ∧ as = [.tail (nats b)]
  else ∃ ws : List Nat, as = ws.map .word ∧ wordsBytes ws = nats b ∧ 32 * ws.length = c.width

private theorem encoded_words (ws : List Nat) : encoded (ws.map .word) = wordsBytes ws := by
  have head := head_words ws [] (32 * (ws.map Arg.word).length)
  have tail := tails_words ws []
  rw [List.append_nil] at head tail
  rw [encoded,head,tail]
  show wordsBytes (ws ++ []) ++ [] = _
  rw [List.append_nil,List.append_nil]

/-- The heads and the tails of values one after another. -/
private inductive Rows : List SolidityABI.Codec → List AbiValue → List Arg → Prop
  | nil : Rows [] [] []
  | cons {c cs v vs a as} : (∀ b, c.put v = some b → Lays c b a) → Rows cs vs as → Rows (c::cs) (v::vs) (a ++ as)

private theorem rows_eq {cs vs as} (r : Rows cs vs as) : ∀ {off h t}, SolidityABI.write cs vs off = some (h,t) →
    wordsBytes (Arg.head as off) = nats h ∧ Arg.tails as = nats t ∧ 32 * as.length = headSize cs ∧ (cs.any (·.dynamic) = false → ∃ ws : List Nat, as = ws.map .word) := by
  induction r with
  | nil => intro _ _ _ e; cases e; exact ⟨rfl,rfl,rfl,fun _ => ⟨[],rfl⟩⟩
  | @cons c cs v vs a as one _ ih =>
    intro off h t e
    have size : headSize (c::cs) = c.width + headSize cs := by simp [headSize]
    cases d : c.dynamic <;>
      simp only [SolidityABI.write,d,ite_true,Bool.false_eq_true,ite_false,bind,pure,
        Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq,Prod.exists] at e
    · obtain ⟨b,put,h,t,w,rfl,rfl⟩ := e
      obtain ⟨x,y,z,all⟩ := ih w
      have l := one b put
      rw [Lays,d] at l
      obtain ⟨ws,rfl,is,len⟩ := l
      refine ⟨?_,?_,?_,fun s => ?_⟩
      · rw [head_words,bytes_append,is,x,nats_append]
      · rw [tails_words,y]
      · rw [List.length_append,List.length_map,size]; omega
      · obtain ⟨vs,rfl⟩ := all (by simpa [d] using s)
        exact ⟨ws ++ vs,List.map_append.symm⟩
    · obtain ⟨b,put,_,_,h,t,w,rfl,rfl⟩ := e
      have l := one b put
      rw [Lays,d] at l
      obtain ⟨width,rfl⟩ := l
      have len : (nats b).length = b.length := List.length_map _
      rw [← len] at w
      obtain ⟨x,y,z,_⟩ := ih w
      refine ⟨?_,?_,?_,fun s => by simp [d] at s⟩
      · show bytesOf 32 off ++ wordsBytes (Arg.head as (off + (nats b).length)) = _
        rw [x,nats_append]; exact congrArg (· ++ nats h) (SolidityABI.bytes_eq 32 off).symm
      · show nats b ++ Arg.tails as = _
        rw [y,nats_append]
      · rw [List.length_append,size,width]; show 32 * (1 + as.length) = _; omega

private theorem put_rows {cs vs as b} (r : Rows cs vs as) (e : putFields cs vs = some b) : encoded as = nats b := by
  simp only [putFields,Option.map_eq_some_iff,Prod.exists] at e
  obtain ⟨h,t,w,rfl⟩ := e
  have size := (rows_eq r w).2.2.1
  rw [← size] at w
  obtain ⟨x,y,_⟩ := rows_eq r w
  rw [encoded,x,y,nats_append]

private theorem word_lays {c : SolidityABI.Codec} {b : Bytes} {x : Nat} (still : c.dynamic = false) (one : c.width = 32)
    (is : bytesOf 32 x = nats b) : Lays c b [.word x] := by
  rw [Lays,still]
  exact ⟨[x],rfl,by rw [← is]; exact List.append_nil _,one.symm⟩

private theorem group_lays {cs : List SolidityABI.Codec} {vs : List AbiValue} {as : List Arg} {b : Bytes} (r : Rows cs vs as)
    (e : putFields cs vs = some b) : Lays (group cs) b (if cs.any (·.dynamic) then [.ofStruct as] else as) := by
  have whole := put_rows r e
  simp only [putFields,Option.map_eq_some_iff,Prod.exists] at e
  obtain ⟨_,_,w,_⟩ := e
  obtain ⟨_,_,size,words⟩ := rows_eq r w
  cases d : cs.any (·.dynamic) with
  | true =>
    simp only [Lays,group,d,ite_true]
    exact ⟨trivial,by rw [Arg.ofStruct,whole]⟩
  | false =>
    obtain ⟨ws,rfl⟩ := words d
    simp only [Lays,group,d,Bool.false_eq_true,ite_false]
    exact ⟨ws,rfl,by rw [← whole,encoded_words],by rw [← size,List.length_map]⟩

private theorem written_length : ∀ {cs vs off r}, SolidityABI.write cs vs off = some r → vs.length = cs.length
  | [],[],_,_,_ => rfl
  | [],_::_,_,_,e | _::_,[],_,_,e => by cases e
  | c::cs,v::vs,off,r,e => by
    cases d : c.dynamic <;>
      simp only [SolidityABI.write,d,ite_true,Bool.false_eq_true,ite_false,bind,pure,Option.bind_eq_some_iff,Prod.exists] at e
    · obtain ⟨_,_,_,_,w,_⟩ := e; simp [written_length w]
    · obtain ⟨_,_,_,_,_,_,w,_⟩ := e; simp [written_length w]

private theorem put_length {cs vs b} (e : putFields cs vs = some b) : vs.length = cs.length := by
  simp only [putFields,Option.map_eq_some_iff,Prod.exists] at e
  obtain ⟨_,_,w,_⟩ := e
  exact written_length w

private theorem scalar_lays {ok : Nat → Bool} {v : AbiValue} {b : Bytes} (e : (scalar ok).put v = some b) :
    ∃ x, v = .num x ∧ Lays (scalar ok) b [.word x] := by
  cases v <;> simp only [scalar,Option.ite_none_right_eq_some,Option.some.injEq,reduceCtorEq] at e
  exact ⟨_,rfl,word_lays rfl rfl (by rw [← e.2]; exact (SolidityABI.bytes_eq 32 _).symm)⟩

private theorem bytes_lays {a : ByteArray} {b : Bytes} (e : (blob none).put (.bytes a) = some b) :
    Lays (blob none) b [.ofBytes (nats a.data.toList)] := by
  simp only [blob,Option.isNone_none,ite_true,Option.ite_none_right_eq_some,Option.some.injEq] at e
  obtain ⟨_,rfl⟩ := e
  have long : (nats a.data.toList).length = a.size := List.length_map _
  refine ⟨rfl,?_⟩
  rw [Arg.ofBytes,long,nats_append,nats_append]
  show [Arg.tail ((bytesOf 32 a.size ++ []) ++ _ ++ _)] = [Arg.tail (nats (be 32 a.size) ++ (_ ++ nats (List.replicate _ 0)))]
  rw [List.append_nil,List.append_assoc,nats,nats,nats,SolidityABI.bytes_eq,List.map_replicate]; rfl

private theorem fixed_lays {n : Nat} {a : ByteArray} {b : Bytes} (small : 1 ≤ n ∧ n ≤ 32) (e : (blob (some n)).put (.bytes a) = some b) :
    Lays (blob (some n)) b [.word (SolidityABI.number (a.data.toList ++ pad a.size))] := by
  simp only [blob,Option.isNone_some,Bool.false_eq_true,ite_false,Option.getD_some,List.nil_append,Option.ite_none_right_eq_some,
    Option.some.injEq] at e
  obtain ⟨⟨_,size⟩,rfl⟩ := e
  have long : (a.data.toList ++ pad a.size).length = 32 := by
    have : a.data.toList.length = a.size := rfl
    rw [List.length_append,pad,List.length_replicate]; omega
  exact word_lays rfl rfl (by rw [← long]; exact nats_number _)

private theorem any_replicate {c : SolidityABI.Codec} : ∀ {n}, 0 < n → (List.replicate n c).any (·.dynamic) = c.dynamic
  | n+1,_ => by cases d : c.dynamic <;> simp [List.replicate_succ,d]

mutual
private theorem of_lays : ∀ {t c v b}, codec t = some c → c.put v = some b → Lays c b (Arg.of t v)
  | .uint n,c,v,b,h,e | .int n,c,v,b,h,e => by
    simp only [codec,Option.ite_none_right_eq_some,Option.some.injEq] at h
    obtain ⟨_,rfl⟩ := h
    obtain ⟨x,rfl,l⟩ := scalar_lays e
    exact l
  | .address,c,v,b,h,e => by
    simp only [codec,Option.some.injEq] at h; subst h
    obtain ⟨x,rfl,l⟩ := scalar_lays e
    exact l
  | .bool,c,v,b,h,e => by
    simp only [codec,Option.some.injEq] at h; subst h
    cases v <;> simp only [flag,Option.some.injEq,reduceCtorEq] at e
    exact word_lays rfl rfl (by rw [← e]; exact (SolidityABI.bytes_eq 32 _).symm)
  | .fixedBytes n,c,v,b,h,e => by
    simp only [codec,Option.ite_none_right_eq_some,Option.some.injEq] at h
    obtain ⟨small,rfl⟩ := h
    cases v <;> first | exact fixed_lays small e | (simp only [blob,reduceCtorEq] at e)
  | .bytes,c,v,b,h,e | .string,c,v,b,h,e => by
    simp only [codec,Option.some.injEq] at h; subst h
    cases v <;> first | exact bytes_lays e | (simp only [blob,reduceCtorEq] at e)
  | .fixedArray t n,c,v,b,h,e => by
    simp only [codec,Option.ite_none_right_eq_some,Option.map_eq_some_iff] at h
    obtain ⟨pos,c',h,rfl⟩ := h
    cases v <;> simp only [group,reduceCtorEq] at e
    rename_i vs
    have n_eq := put_length e
    rw [List.length_replicate] at n_eq
    subst n_eq
    have l := group_lays (each_rows h vs) e
    rw [any_replicate pos,← dynamic_eq h] at l
    exact l
  | .dynArray t,c,v,b,h,e => by
    simp only [codec,Option.map_eq_some_iff] at h
    obtain ⟨c',h,rfl⟩ := h
    cases v <;> simp only [arrayOf,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq] at e
    rename_i vs
    obtain ⟨_,_,d,put,_,_,rfl⟩ := e
    refine ⟨rfl,?_⟩
    rw [Arg.of,Arg.ofArray,put_rows (each_rows h vs) put,nats_append]
    show [Arg.tail ((bytesOf 32 _ ++ []) ++ _)] = _
    rw [List.append_nil,nats,nats,SolidityABI.bytes_eq]
  | .tuple ts,c,v,b,h,e => by
    simp only [codec,Option.ite_none_left_eq_some,Option.map_eq_some_iff] at h
    obtain ⟨_,cs,h,rfl⟩ := h
    cases v <;> simp only [group,reduceCtorEq] at e
    have l := group_lays (all_rows h (put_length e)) e
    rw [← any_eq h] at l
    exact l

private theorem all_rows : ∀ {ts cs vs}, codecs ts = some cs → vs.length = cs.length → Rows cs vs (Arg.ofAll ts vs)
  | [],cs,vs,h,n => by
    cases h
    cases vs with
    | nil => exact .nil
    | cons => cases n
  | t::ts,cs,vs,h,n => by
    simp only [codecs,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨c,h,ds,hs,rfl⟩ := h
    cases vs with
    | nil => cases n
    | cons v vs => exact .cons (fun b e => of_lays h e) (all_rows hs (by simpa using n))

private theorem each_rows : ∀ {t c}, codec t = some c → ∀ vs, Rows (List.replicate vs.length c) vs (Arg.ofEach t vs)
  | _,_,_,[] => .nil
  | _,_,h,_::vs => .cons (fun _ e => of_lays h e) (each_rows h vs)
end

/-- Values that Solidity can encode as these types are laid out by `encoded` as
    Solidity does. -/
theorem encoded_eq {ts : List AbiType} {vs : List AbiValue} {b : Bytes} (e : encode? ts vs = some b) :
    encoded (Arg.ofAll ts vs) = b.map UInt8.toNat := by
  simp only [encode?,Option.bind_eq_some_iff] at e
  obtain ⟨cs,h,e⟩ := e
  exact put_rows (all_rows h (put_length e)) e

/-- An array of words, copied or written one by one, whatever its length says. -/
theorem Arg.ofItems_eq (n : Nat) (ws : List Nat) : Arg.ofItems n (wordsBytes ws) = .ofArray n (ws.map .word) := by
  rw [Arg.ofItems,Arg.ofArray,encoded_words]

/-- info: 'Tarn.Tx.encoded_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms encoded_eq
end Tarn.Tx
