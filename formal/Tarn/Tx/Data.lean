/- One entry of a table of constants. The table is the last thing in the
   checked code, below no instruction, with entries of one width: a power of
   two of bytes, big end first. The rule fixes the whole instruction sequence,
   as those of `Copy` do, and asks for the bytes of every entry at once. An
   index past the end would read what follows, so a test on the way here or
   the index itself has to say that it is inside. -/
import Tarn.Tx.Assertion
import Tarn.Tx.Bounds
import Tarn.Tx.Copy
import Tarn.Tx.Open

namespace Tarn.Tx.DAG
open Kernel
open EVM (ofStock From frame)

/-! ### The bytes of a table -/

/-- The line of a read of a table has every entry. -/
def dataName (xs : List Nat) : String := s!"Data({",".intercalate (xs.map toString)})"

/-- The number that the first `n` bytes make after `acc`, and the rest. -/
def front : Nat → Nat → List Nat → Option (Nat × List Nat)
  | 0,acc,bs => some (acc,bs)
  | n+1,acc,b::bs => front n (acc * 256 + b % 256) bs
  | _+1,_,[] => none

/-- Each payload has a fixed width. In a closed account the following
    byte can be the PUSH opcode protecting the next payload. -/
def tableEntries (w gap : Nat) : List Nat → List Nat → Bool
  | [],_ => true
  | x::xs,bs => match front w 0 bs with
    | some (y,rest) => Nat.beq y x && match front gap 0 rest with
      | some (_,more) => tableEntries w gap xs more
      | none => false
    | none => false

abbrev lies (w : Nat) := tableEntries w 0

private theorem front_ok : ∀ {n acc bs y rest}, front n acc bs = some (y,rest) →
    ∃ a, bs = a ++ rest ∧ a.length = n ∧ beNat (a.map (· % 256)) acc = y
  | 0,_,_,_,_,h => by cases h; exact ⟨[],rfl,rfl,rfl⟩
  | n+1,acc,b::bs,y,rest,h => by
    obtain ⟨a,rfl,len,eq⟩ := front_ok (n := n) (bs := bs) h
    exact ⟨b::a,rfl,congrArg Nat.succ len,eq⟩
  | _+1,_,[],_,_,h => by cases h

private theorem getD_right (a b : List Nat) (k : Nat) : (a ++ b).getD (a.length + k) 0 = b.getD k 0 := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_right]

private theorem getD_left {a : List Nat} (b : List Nat) {k : Nat} (h : k < a.length) :
    (a ++ b).getD k 0 = a.getD k 0 := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]

private theorem entries_ok {w gap} : ∀ {xs bs}, tableEntries w gap xs bs = true → ∀ (t : List Nat) {i}, i < xs.length →
    beNat (bytesAt (fun k => (bs ++ t).getD k 0) ((w+gap)*i) w) 0 = xs.getD i 0
  | x::xs,bs,h,t,i,lt => by
    unfold tableEntries at h
    split at h <;> try contradiction
    rename_i y rest eq
    obtain ⟨is,more⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨a,rfl,len,val⟩ := front_ok eq
    cases Nat.eq_of_beq_eq_true is
    cases i with
    | zero =>
      show _ = x
      rw [← val,Nat.mul_zero,← bytesAt_list (fun k => (a ++ rest ++ t).getD k 0) a 0 fun k hk => by
        rw [Nat.zero_add,List.append_assoc,getD_left _ hk],len]
    | succ i =>
      show _ = xs.getD i 0
      split at more <;> try contradiction
      rename_i _ tail read
      obtain ⟨pad,rfl,size,_⟩ := front_ok read
      rw [← entries_ok more t (Nat.lt_of_succ_lt_succ lt)]
      congr 1
      refine bytesAt_congr _ _ _ fun k _ => ?_
      show (a ++ (pad ++ tail) ++ t).getD _ 0 % 256 = _
      rw [← List.append_assoc a pad tail,List.append_assoc (a ++ pad),
        show (w+gap)*(i+1) + k = (a ++ pad).length + ((w+gap)*i + k) by
          rw [List.length_append,len,size,Nat.mul_succ]; omega,getD_right]

/-- The first of 32 bytes are the high ones of the word. -/
private theorem high (f : Nat → Nat) (o : Nat) {w} (h : w ≤ 32) :
    loadWord f o / 2^(256 - 8*w) = beNat (bytesAt f o w) 0 := by
  have go : ∀ (l : List Nat) (acc : Nat), (∀ b ∈ l, b < 256) → beNat l acc / 256^l.length = acc := by
    intro l
    induction l with
    | nil => intro acc _; exact Nat.div_one _
    | cons b l ih =>
      intro acc small
      rw [beNat,List.length_cons,Nat.pow_succ,← Nat.div_div_eq_div_mul,ih _ fun c m => small c (List.mem_cons_of_mem _ m)]
      have := small b List.mem_cons_self
      omega
  have cat : ∀ (a b : List Nat) acc, beNat (a ++ b) acc = beNat b (beNat a acc) := by
    intro a
    induction a with
    | nil => intros; rfl
    | cons x a ih => intro b acc; exact ih b _
  have pow : (2:Nat)^(256 - 8*w) = 256^(32-w) := by
    rw [show 256 - 8*w = 8*(32-w) by omega,Nat.pow_mul]
  have cut : bytesAt f o 32 = bytesAt f o w ++ bytesAt f (o+w) (32-w) := by
    rw [← bytesAt_add,show w + (32-w) = 32 by omega]
  have := go (bytesAt f (o+w) (32-w)) (beNat (bytesAt f o w) 0) fun b m => bytesAt_lt _ _ _ _ m
  rw [bytesAt_length] at this
  rw [loadWord,cut,cat,pow,this]

/-! ### The index -/

/-- Node `x` is a number of at most `n`. -/
private def upTo (c : Ctx) (n x : Nat) : Bool :=
  match c.node x with
  | some (.num m) => Nat.ble m n
  | _ => false

/-- Node `i` is below `n`. `fs` are the facts of `Narrow`. -/
def indexed (c : Ctx) (fs : List Nat) (i n : Nat) : Bool :=
  (match c.node i with
    | some (.num m) => Nat.blt m n
    | some (.op .and [p,q]) => Nat.blt p i && Nat.blt q i && (upTo c (n-1) p || upTo c (n-1) q) && Nat.blt 0 n
    | _ => false) ||
  fs.any fun t => match c.node t with
    | some (.op .lt [p,q]) => Nat.beq p i && Nat.blt p t && Nat.blt q t && upTo c n q
    | _ => false

variable {g : Nodes} {cd : TxCall} {e : Kernel.Env}

private theorem upTo_ok (hc : CtxOk g (bare g)) {n x} (h : upTo (bare g) n x = true) : value g cd e x ≤ n := by
  unfold upTo at h
  split at h <;> try contradiction
  rename_i m nd
  rw [show value g cd e x = m from Kernel.den_num _ _ _ _ _ (ctx_node hc nd)]
  exact Nat.le_of_ble_eq_true h

theorem indexed_ok (hc : CtxOk g (bare g)) {fs i n} (h : indexed (bare g) fs i n = true) (l : Low g cd e fs) :
    value g cd e i < n := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · split at h <;> try contradiction
    · rename_i m nd
      rw [show value g cd e i = m from Kernel.den_num _ _ _ _ _ (ctx_node hc nd)]
      exact Nat.blt_eq.mp h
    · rename_i p q nd
      simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.blt_eq] at h
      obtain ⟨⟨⟨lp,lq⟩,few⟩,pos⟩ := h
      have den : value g cd e i = value g cd e p &&& value g cd e q :=
        Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨lp,lq,trivial⟩ : allBelow _ [_,_])
      have : value g cd e i ≤ n-1 := by
        rw [den]
        exact few.elim (fun h => Nat.le_trans Nat.and_le_left (upTo_ok hc h)) fun h => Nat.le_trans Nat.and_le_right (upTo_ok hc h)
      omega
  · obtain ⟨t,mem,h⟩ := List.any_eq_true.mp h
    split at h <;> try contradiction
    rename_i p q nd
    simp only [Bool.and_eq_true,Nat.blt_eq] at h
    obtain ⟨⟨⟨is,lp⟩,lq⟩,few⟩ := h
    cases Nat.eq_of_beq_eq_true is
    have den : value g cd e t = if value g cd e i < value g cd e q then 1 else 0 :=
      Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨lp,lq,trivial⟩ : allBelow _ [_,_])
    have yes := l.tests t mem (by unfold isTest; rw [nd])
    rw [den] at yes
    split at yes <;> try contradiction
    rename_i lt
    exact Nat.lt_of_lt_of_le lt (upTo_ok hc few)

/-- A guarded index can be bounded independently of the loop test.
    Copying the table once or on every read uses the same bound. -/
private def tableIndex (g : Nodes) (fs : List Nat) (i n : Nat) : Bool :=
  indexed (bare g) fs i n || (g.all wordy && Nat.blt (bounds (bare g) fs 8 i).hi n)

private theorem tableIndex_ok (hc : CtxOk g (bare g)) {fs i n}
    (h : tableIndex g fs i n = true) (lo : Low g cd e fs) (he : Bounded e) :
    value g cd e i < n := by
  rcases Bool.or_eq_true_iff.mp h with direct | inferred
  · exact indexed_ok hc direct lo
  obtain ⟨gw,b⟩ := Bool.and_eq_true_iff.mp inferred
  exact Nat.lt_of_le_of_lt (bounds_ok lo (value_lt gw he cd) 8 i).2 (Nat.blt_eq.mp b)

/-! ### The read -/

/-- The index times the width of an entry: a shift, or nothing for bytes. -/
def scales (code : List Nat) (pc : Nat) : Nat × Nat :=
  match opcode code pc with
  | some (.push n,q) => cond (decide (opcode code q = some (ofStock .shl,q+1))) (n,q+1) (0,pc)
  | _ => (0,pc)

/-- The bytes behind an entry, shifted out where it is no whole word. -/
def trims (code : List Nat) (n pc : Nat) : Option Nat :=
  cond (Nat.beq n 5) (some pc) <| match opcode code pc with
    | some (.push k,q) => cond (decide (k = 256 - 8*2^n ∧ opcode code q = some (ofStock .shr,q+1))) (some (q+1)) none
    | _ => none

/-- The flat witness of a packed table checks both stack operands at
    the read. An ordinary in-account table has neither assertion. -/
def tableChecks (code : List Nat) (pc bytes : Nat) : Nat :=
  match opcode code pc with
  | some (.dup 1,p) =>
    match opcode code p with
    | some (.push upper,_) =>
      if bytes ≤ upper+1 then
        ((PackedCall.path code pc (PackedCall.Test.ceiling.ops 1 upper)).bind fun m =>
          PackedCall.path code m (PackedCall.Test.equal.ops 2 32)).getD pc
      else pc
    | _ => pc
  | _ => pc

theorem tableChecks_ok {code pc bytes offset cd own ret mem out st} (ex : Extra)
    (small : offset < bytes)
    (k : From cd (ex.full code) (frame ⟨tableChecks code pc bytes,offset::32::st,mem⟩ own ret) out) :
    From cd (ex.full code) (frame ⟨pc,offset::32::st,mem⟩ own ret) out := by
  unfold tableChecks at k
  split at k <;> try exact k
  split at k <;> try exact k
  rename_i upper _ _
  split at k <;> try exact k
  cases h : PackedCall.path code pc (PackedCall.Test.ceiling.ops 1 upper) with
  | none => rw [h] at k; exact k
  | some m =>
    rw [h,Option.bind_some] at k
    cases g : PackedCall.path code m (PackedCall.Test.equal.ops 2 32) with
    | none => rw [g] at k; exact k
    | some q =>
      rw [g] at k
      exact PackedCall.Test.insert (x := offset) ex h rfl (by change offset ≤ upper; omega)
        (PackedCall.Test.insert (x := 32) ex g rfl rfl k)

/-- Multiplied indices step over the PUSH opcode as well as the data.
    Contiguous tables retain the shift instruction, or no shift for bytes. -/
def dataScale (code : List Nat) (pc : Nat) : Nat × Nat × Nat :=
  let (n,q) := scales code pc
  let plain := (n,0,q)
  match opcode code pc with
  | some (.push k,t) =>
    let bits := (k-1).log2
    if k = 2^bits + 1 ∧ opcode code t = some (ofStock .mul,t+1) then (bits,1,t+1) else plain
  | _ => plain

/-- Whether the instructions from `pc` on read an entry, for the search. -/
def dataStart (code : List Nat) (pc : Nat) : Bool :=
  match opcode code (tableChecks code (dataScale code pc).2.2 0) with
  | some (.push _,q) => decide (opcode code q = some (ofStock .add,q+1) ∧ opcode code (q+1) = some (ofStock (.push 0),q+2) ∧
      opcode code (q+2) = some (ofStock .codecopy,q+3) ∧ opcode code (q+4) = some (ofStock .mload,q+5))
  | _ => false

/-- Entry `i` of `xs` becomes word `j`. The index lies on the size of the copy,
    which goes to 0 and is all that memory loses. -/
def dataAt (g : Nodes) (w : Witness) (code : List Nat) (s : CState) (fs xs : List Nat) (i j : Nat) : Option CState :=
  match s.tags with
  | x :: .lit 32 :: ts =>
    let r := w.atN j
    let (n,gap,pc) := dataScale code s.pc
    match opcode code (tableChecks code pc ((2^n + gap) * xs.length)) with
    | some (.push base,q) =>
      cond (decide (opcode code q = some (ofStock .add,q+1) ∧ opcode code (q+1) = some (ofStock (.push 0),q+2) ∧
          opcode code (q+2) = some (ofStock .codecopy,q+3) ∧ opcode code (q+3) = some (ofStock (.push 0),q+4) ∧
          opcode code (q+4) = some (ofStock .mload,q+5) ∧ n ≤ 5 ∧ base + (2^n + gap) * xs.length ≤ min code.length (2^32)) &&
          operands g w [x] [i] &&
          tableIndex g fs i xs.length &&
          tableEntries (2^n) gap xs (suffixAt code base) &&
          decide ((bare w.low).node r = some (.wvar j)) && fresh w.low j r ts)
        ((trims code n (q+5)).map fun pc => ⟨pc,.is r :: ts,Seg.word 0 .any :: remember (live r) s.mem⟩) none
    | _ => none
  | _ => none

private theorem of_cond {α : Type} {b : Bool} {x : Option α} {t : α} (h : cond b x none = some t) : b = true ∧ x = some t := by
  cases b
  · cases h
  · exact ⟨rfl,h⟩

private theorem scale_ok {cd code} {ex : Extra} {pc n q x own mem run} {r : List Nat} (h : scales code pc = (n,q)) (small : n ≤ 5)
    (next : From cd (ex.full code) (frame ⟨q,x * 2^n % W :: r,mem⟩ own ex.ret) run) (lt : x < W) :
    From cd (ex.full code) (frame ⟨pc,x::r,mem⟩ own ex.ret) run := by
  have none_ (h : (0,pc) = (n,q)) : From cd (ex.full code) (frame ⟨pc,x::r,mem⟩ own ex.ret) run := by
    cases h
    rwa [Nat.pow_zero,Nat.mul_one,Nat.mod_eq_of_lt lt] at next
  unfold scales at h
  split at h
  · rename_i k q' d0
    cases ok : decide (opcode code q' = some (ofStock .shl,q'+1)) <;> rw [ok] at h
    · exact none_ h
    · cases h
      have d1 := of_decide_eq_true ok
      rw [opcode_eq] at d0 d1
      refine onward (step_next (i := .push _) (ex.fetch d0) rfl) <| onward (step_next (i := .shl) (ex.fetch d1) ?_) next
      simp only [execI]
      rw [ite_eq_left (by omega : n < 256)]
  · exact none_ h

private theorem dataScale_ok {cd code} {ex : Extra} {pc n gap q x own mem run} {r : List Nat}
    (h : dataScale code pc = (n,gap,q)) (small : n ≤ 5)
    (next : From cd (ex.full code) (frame ⟨q,x * (2^n+gap) % W :: r,mem⟩ own ex.ret) run) (lt : x < W) :
    From cd (ex.full code) (frame ⟨pc,x::r,mem⟩ own ex.ret) run := by
  have plain (eq : ((scales code pc).1,0,(scales code pc).2) = (n,gap,q)) :
      From cd (ex.full code) (frame ⟨pc,x::r,mem⟩ own ex.ret) run := by
    cases eq
    exact scale_ok (n := (scales code pc).1) (q := (scales code pc).2) rfl small next lt
  unfold dataScale at h
  dsimp only at h
  split at h <;> try exact plain h
  rename_i k t d
  split at h <;> try exact plain h
  rename_i ok
  cases h
  obtain ⟨width,mul⟩ := ok
  rw [opcode_eq] at d mul
  refine onward (step_next (i := .push _) (ex.fetch d) rfl) <|
    onward (step_next (i := .mul) (ex.fetch mul) ?_) next
  simp only [execI]
  rw [← width,Nat.mul_comm k x]

private theorem trim_ok {cd code} {ex : Extra} {pc n q x own mem run} {r : List Nat} (h : trims code n pc = some q) (small : n ≤ 5)
    (next : From cd (ex.full code) (frame ⟨q,x / 2^(256 - 8*2^n) :: r,mem⟩ own ex.ret) run) :
    From cd (ex.full code) (frame ⟨pc,x::r,mem⟩ own ex.ret) run := by
  unfold trims at h
  cases five : Nat.beq n 5 <;> rw [five] at h
  · simp only [cond] at h
    split at h <;> try contradiction
    rename_i k q' d0
    split at h <;> try contradiction
    rename_i ok
    cases h
    obtain ⟨rfl,d1⟩ := of_decide_eq_true ok
    rw [opcode_eq] at d0 d1
    refine onward (step_next (i := .push _) (ex.fetch d0) rfl) <| onward (step_next (i := .shr) (ex.fetch d1) ?_) next
    have := Nat.pow_pos (n := n) (by decide : 0 < 2)
    simp only [execI]
    rw [ite_eq_left (by omega : 256 - 8*2^n < 256)]
  · cases Nat.eq_of_beq_eq_true five
    cases h
    rwa [show 256 - 8*2^5 = 0 from rfl,Nat.pow_zero,Nat.div_one] at next

/-- What the instructions do, whoever goes on after them. Memory from 32 on is
    as it was. -/
theorem dataAt_run {g w code cd} {ex : Extra} {s fs xs i j t e own m} (v : Valid g w) (h : dataAt g w code s fs xs i j = some t)
    (he : Bounded e) (hm : At w.low cd e s m) (lo : Low g cd e fs) :
    ∃ m' : Machine, At w.low cd (bindWord e j (xs.getD (value g cd e i) 0 % W)) t m' ∧ (∀ k, 32 ≤ k → m'.mem k = m.mem k) ∧
      ∀ run, From cd (ex.full code) (frame m' own ex.ret) run → From cd (ex.full code) (frame m own ex.ret) run := by
  unfold dataAt at h
  split at h <;> try contradiction
  rename_i x ts tags
  dsimp only at h
  generalize sc : dataScale code s.pc = np at h
  obtain ⟨n,gap,pc⟩ := np
  dsimp only at h
  split at h <;> try contradiction
  rename_i base q d0
  obtain ⟨ok,h⟩ := of_cond h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨d1,d2,d3,d4,d5,small,room⟩,args⟩,below⟩,bytes⟩,node⟩,fr⟩ := ok
  obtain ⟨last,tr,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [opcode_eq] at d0 d1 d2 d3 d4 d5
  replace d0 := ex.fetch d0
  replace d1 := ex.fetch d1
  replace d2 := ex.fetch d2
  replace d3 := ex.fetch d3
  replace d4 := ex.fetch d4
  replace d5 := ex.fetch d5
  have lt := tableIndex_ok v.given below lo he
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨a,_,eq,ha,h1⟩ := rel_cons stack
  obtain ⟨_,r,rfl,hb,hs⟩ := rel_cons h1
  cases hb
  obtain ⟨_,vals,_⟩ := pop v args he (st := [a]) ⟨ha,trivial⟩
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.cons.injEq] at vals
  obtain ⟨rfl,_⟩ := vals
  have pos : 0 < 2^n + gap := Nat.add_pos_left (Nat.pow_pos (by decide)) _
  have wide : 2^n ≤ 32 := Nat.pow_le_pow_right (n := 2) (by decide) small
  have ends : value g cd e i * (2^n + gap) + (2^n + gap) ≤ (2^n + gap) * xs.length := by
    rw [← Nat.succ_mul,Nat.mul_comm]; exact Nat.mul_le_mul_left _ lt
  obtain ⟨held,few⟩ := Nat.le_min.mp room
  have big : 2^32 < W := by decide
  have fits : value g cd e i < W :=
    Nat.lt_of_lt_of_le lt (Nat.le_trans (Nat.le_mul_of_pos_left _ pos) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans few (Nat.le_of_lt big))))
  let off := base + value g cd e i * (2^n + gap)
  let mem' := copyCode (ex.full code) off 0 32 m.mem
  have val : loadWord mem' 0 / 2^(256 - 8*2^n) = xs.getD (value g cd e i) 0 := by
    rw [high _ _ wide]
    rw [suffix_eq] at bytes
    rw [← entries_ok bytes (ex.image ++ ex.args) lt]
    congr 1
    refine bytesAt_congr _ _ _ fun k hk => ?_
    show copyCode _ _ _ _ _ (0+k) % 256 = _
    rw [← drop_append base code _ (by omega),getD_drop,Nat.zero_add]
    simp only [copyCode]
    rw [ite_eq_left ⟨Nat.zero_le _,by omega⟩,Nat.mod_mod,Nat.sub_zero,Nat.mul_comm (2^n + gap),← Nat.add_assoc]
    rfl
  have small' : xs.getD (value g cd e i) 0 < W := by
    rw [← val]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (loadWord_lt _ _)
  rw [Nat.mod_eq_of_lt small']
  refine ⟨⟨last,xs.getD (value g cd e i) 0 :: r,mem'⟩,⟨rfl,⟨⟨?_,small'⟩,rebind fr _ hs⟩,fun asm given => ?_⟩,fun k hk => ?_,fun run next => ?_⟩
  · rw [Kernel.den_wvar _ _ _ _ _ (ctx_node v.low node)]
    simp [bindWord_eq,put]
  · refine holds_here (w := Seg.word 0 .any) (a := 0) rfl (loadWord_lt mem' 0) (fun k _ h2 => ?_) (fun k hk => ?_) (fun _ _ => loadWord_lt mem' 0)
      (rebind_mem fr _ hm.2.2 asm given)
    · have h2' : k < 32 := by simpa using h2
      rw [Nat.zero_add,Nat.sub_zero,getD_loadWord _ 0 h2',Nat.zero_add]
    · have hk' : k < 0 ∨ 0 + 32 ≤ k := hk
      show copyCode _ _ _ _ _ k = _
      simp only [copyCode]
      rw [ite_eq_right (by omega)]
  · show copyCode _ _ _ _ _ k = _
    simp only [copyCode]
    rw [ite_eq_right (by omega)]
  · obtain ⟨pc0,st,mem⟩ := m
    cases hm.1
    simp only at eq
    subst eq
    refine dataScale_ok sc small ?_ fits
    refine tableChecks_ok (bytes := (2^n + gap) * xs.length) ex ?_ ?_
    · rw [Nat.mod_eq_of_lt (by omega : value g cd e i * (2^n + gap) < W)]
      omega
    refine onward (step_next (i := .push _) d0 rfl) <| onward (step_next (i := .add) (m' := ⟨q+1,off::32::r,mem⟩) d1 ?_) <|
      onward (step_next (i := .push _) d2 rfl) <| onward (step_next (i := .codecopy) (m' := ⟨q+3,r,mem'⟩) d3 rfl) <|
      onward (step_next (i := .push _) d4 rfl) <| onward (step_next (i := .mload) (m' := ⟨q+5,loadWord mem' 0 :: r,mem'⟩) d5 rfl) <|
      trim_ok tr small (by rw [val]; exact next)
    simp only [execI]
    rw [Nat.mod_eq_of_lt (by omega : value g cd e i * (2^n + gap) < W),Nat.mod_eq_of_lt (by omega : base + value g cd e i * (2^n + gap) < W)]

/-- One fact about the entire packed ROM. The source and destination are
    taken from the actual stack before CODECOPY. No entry is a scratch
    word and the proof never enumerates the possible runtime indices. -/
structure Resident where
  src : Nat
  dst : Nat
  len : Nat
  deriving DecidableEq

def Resident.region (r : Resident) : Place := .region r.src r.dst

def Resident.holds (r : Resident) (code : List Nat) (mem : Nat → Nat) : Prop :=
  match r.region with
  | .region src dst => ∀ k, k < r.len → mem (dst + k) % 256 = code.getD (src + k) 0 % 256
  | _ => False

def residentCopy (code : List Nat) (s : CState) : Option (Resident × CState) :=
  match s.tags with
  | .lit dst :: .lit src :: .lit len :: ts =>
    if opcode code s.pc = some (ofStock .codecopy,s.pc+1) ∧ src + len ≤ code.length ∧
        dst + len ≤ 2^32 ∧ len > 0 then
      some (⟨src,dst,len⟩,⟨s.pc+1,ts,[]⟩)
    else none
  | _ => none

theorem residentCopy_ok {g code cd ex s r t z k} (h : residentCopy code s = some (r,t))
    (next : Framed (r.holds code) g code cd ex t z k) : Resume g code cd ex s z k := by
  intro e own m hz he hm
  unfold residentCopy at h
  split at h <;> try contradiction
  rename_i dst src len ts tags
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨op,room,_,_⟩ := ok
  rw [opcode_eq] at op
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨a,_,eq,ha,hs⟩ := rel_cons stack
  obtain ⟨b,_,rfl,hb,hs⟩ := rel_cons hs
  obtain ⟨c,rest,rfl,hc,last⟩ := rel_cons hs
  cases ha
  cases hb
  cases hc
  obtain ⟨pc,st,mem⟩ := m
  have pos : pc = s.pc := hm.1
  subst pos
  simp only at eq
  subst st
  refine onward (step_next (i := .codecopy) (ex.fetch op) rfl)
    (next e own ⟨s.pc+1,rest,copyCode (ex.full code) src dst len mem⟩ hz he ⟨rfl,last,memOk_nil' _⟩ ?_)
  intro i hi
  change i < len at hi
  simp only [copyCode, Extra.full]
  rw [ite_eq_left ⟨by omega,by omega⟩,Nat.add_sub_cancel_left,Nat.mod_mod]
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega : src + i < code.length)]

def residentStart (code : List Nat) (pc : Nat) : Bool :=
  match opcode code (scales code pc).2 with
  | some (.push _,q) => decide (opcode code q = some (ofStock .add,q+1) ∧ opcode code (q+1) = some (ofStock .mload,q+2))
  | _ => false

def residentAt (g : Nodes) (w : Witness) (code : List Nat) (s : CState) (fs xs : List Nat)
    (i j : Nat) (r : Resident) : Option CState :=
  match s.tags with
  | x :: ts =>
    let id := w.atN j
    let (n,pc) := scales code s.pc
    match opcode code pc with
    | some (.push base,q) =>
      cond (decide (opcode code q = some (ofStock .add,q+1) ∧ opcode code (q+1) = some (ofStock .mload,q+2) ∧
          n ≤ 5 ∧ base = r.dst ∧ 2^n * xs.length ≤ r.len ∧ r.dst + r.len ≤ 2^32) &&
          operands g w [x] [i] && tableIndex g fs i xs.length && lies (2^n) xs (suffixAt code r.src) &&
          decide ((bare w.low).node id = some (.wvar j)) && fresh w.low j id ts)
        ((trims code n (q+2)).map fun pc => ⟨pc,.is id :: ts,remember (live id) s.mem⟩) none
    | _ => none
  | _ => none

theorem residentAt_ok {g w code cd} {ex : Extra} {s fs xs i j t z k} {table : Resident}
    (v : Valid g w) (h : residentAt g w code s fs xs i j table = some t)
    (lo : ∀ e, z e → Low g cd e fs)
    (next : Framed (table.holds code) w.low code cd ex t (Reach [j] z) k) :
    Framed (table.holds code) w.low code cd ex s z fun e =>
      k (bindWord e j (xs.getD (value g cd e i) 0 % W)) := by
  intro e own m hz he hm held
  unfold residentAt at h
  split at h <;> try contradiction
  rename_i x ts tags
  dsimp only at h
  generalize sc : scales code s.pc = np at h
  obtain ⟨n,pc⟩ := np
  dsimp only at h
  split at h <;> try contradiction
  rename_i base q d0
  obtain ⟨ok,result⟩ := of_cond h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨d1,d2,small,rfl,room,few⟩,args⟩,below⟩,bytes⟩,node⟩,fr⟩ := ok
  obtain ⟨last,tr,rfl⟩ := Option.map_eq_some_iff.mp result
  rw [opcode_eq] at d0 d1 d2
  have lt := tableIndex_ok v.given below (lo e hz) he
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨a,r,eq,ha,hs⟩ := rel_cons stack
  obtain ⟨_,vals,_⟩ := pop v args he (st := [a]) ⟨ha,trivial⟩
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.cons.injEq] at vals
  obtain ⟨rfl,_⟩ := vals
  have pos : 0 < 2^n := Nat.pow_pos (by decide)
  have wide : 2^n ≤ 32 := Nat.pow_le_pow_right (n := 2) (by decide) small
  have ends : value g cd e i * 2^n + 2^n ≤ 2^n * xs.length := by
    rw [← Nat.succ_mul,Nat.mul_comm]; exact Nat.mul_le_mul_left _ lt
  have big : 2^32 < W := by decide
  have fits : value g cd e i < W := by
    have := Nat.le_mul_of_pos_left xs.length pos
    omega
  let off := table.dst + value g cd e i * 2^n
  have val : loadWord m.mem off / 2^(256 - 8*2^n) = xs.getD (value g cd e i) 0 := by
    rw [high _ _ wide]
    rw [suffix_eq] at bytes
    rw [← entries_ok bytes [] lt,List.append_nil,Nat.add_zero]
    congr 1
    refine bytesAt_congr _ _ _ fun k hk => ?_
    rw [getD_drop,Nat.mul_comm (2^n)]
    unfold off
    rw [Nat.add_assoc]
    exact held _ (by omega)
  have small' : xs.getD (value g cd e i) 0 < W := by
    rw [← val]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (loadWord_lt _ _)
  dsimp only
  rw [Nat.mod_eq_of_lt small']
  let a := xs.getD (value g cd e i) 0
  have resume := next _ own ⟨last,a::r,m.mem⟩ (reach_bind hz j a) (bounded he small')
    ⟨rfl,⟨⟨by rw [Kernel.den_wvar _ _ _ _ _ (ctx_node v.low node)]; simp [bindWord_eq,put],small'⟩,
      rebind fr _ hs⟩,rebind_mem fr _ hm.2.2⟩ held
  obtain ⟨pc0,st,mem⟩ := m
  cases hm.1
  simp only at eq
  subst eq
  refine scale_ok sc small ?_ fits
  refine onward (step_next (i := .push _) (ex.fetch d0) rfl) <|
    onward (step_next (i := .add) (m' := ⟨q+1,off::r,mem⟩) (ex.fetch d1) ?_) <|
    onward (step_next (i := .mload) (m' := ⟨q+2,loadWord mem off :: r,mem⟩) (ex.fetch d2) rfl) <|
    trim_ok tr small (by rw [val]; exact resume)
  simp only [execI]
  rw [Nat.mod_eq_of_lt (by omega : value g cd e i * 2^n < W),Nat.mod_eq_of_lt (by omega : table.dst + value g cd e i * 2^n < W)]

/-- A read by the rule that its form has. -/
def reads (g : Nodes) (w : Witness) (code : List Nat) (s : CState) (fs : List Nat) (q : Read) (j : Nat) : Option CState :=
  match q with
  | .data xs i => dataAt g w code s fs xs i j
  | q => load g w code s q j

theorem reads_ok {z g w code cd ex s fs q j t k} (v : Valid g w) (h : reads g w code s fs q j = some t)
    (lo : ∀ e, z e → Low g cd e fs)
    (next : Resume w.low code cd ex t (fun e => Reach [j] z e ∧ (q.narrow = true → e j < 2^160)) k) :
    Resume w.low code cd ex s z fun e own => k (bindWord e j (q.get cd own ex (value g cd e))) own := by
  unfold reads at h
  split at h
  · intro e own m hz he hm
    obtain ⟨m',hm',_,run⟩ := dataAt_run (ex := ex) (own := own) v h he hm (lo e hz)
    exact run _ (next _ own m' ⟨reach_bind hz j _,nofun⟩ (bounded he (Nat.mod_lt _ (by decide))) hm')
  · exact load_ok v h next

end Tarn.Tx.DAG
