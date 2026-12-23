/- Calls whose callee is unknown, in generated code: CALL, CALLCODE,
   DELEGATECALL and an open STATICCALL, the questions answered with one
   word, and what is read of the reply. A call leaves no output window. The code
   copies what it reads from the return buffer, and copying past its end
   halts. A closed STATICCALL has the gas operand `W - 1` and no rule here.

   Each rule ends at one point of the code, and what follows is proved for
   every answer. So the optimizer works between two calls and never moves
   an effect or a read across one. -/
import Tarn.Tx.Boundary
import Tarn.Tx.Calls

/-- A reply that a chain can give is all that RETURNDATASIZE counts of it. -/
theorem Tarn.Tx.replyBytes_eq {data : List Nat} (small : data.length < W) (bytes : ∀ b ∈ data, b < 256) :
    replyBytes data = data := by
  unfold replyBytes
  rw [Nat.mod_eq_of_lt small,List.take_length]
  exact (List.map_congr_left fun b h => Nat.mod_eq_of_lt (bytes b h)).trans (List.map_id _)

namespace Tarn.Tx.DAG
open Kernel
open EVM (ofStock From frame segment)

private local instance : Modulus P := ⟨by decide, by decide⟩

/-- A call, with the graph IDs of its operands. -/
inductive Ask where
  | call (addr value gas : Nat)
  | callcode (addr value gas : Nat)
  | delegate (addr gas : Nat)
  | static (addr gas : Nat)
  deriving Repr, DecidableEq

/-- The input bytes. `typed` puts four bytes of a word before the others,
    and `whole` is the calldata, whose size is node `n`. -/
inductive Input where
  | words (xs : List Nat)
  | typed (sel : Nat) (xs : List Nat)
  | whole (n : Nat)
  deriving Repr, DecidableEq

def Input.bytes (cd : Call) (v : Nat → Nat) : Input → List Nat
  | .words xs => wordsBytes (xs.map v)
  | .typed s xs => callData (v s) (xs.map v)
  | .whole n => bytesAt cd.data 0 (v n)

/-- A reply as the code sees it: the return buffer, the status and what is
    left of the account. -/
def heard (s : Own) (k : List Nat → Nat → Own → Run) : Reply → Run
  | .failed d => k d 0 s
  | .ok d st added => k d 1 (s.afterCall st added)

def Ask.eval (cd : TxCall) (v : Nat → Nat) (s : Own) (input : List Nat)
    (k : List Nat → Nat → Own → Run) : Ask → Run
  | .call a x g =>
    if cd.static && v x > 0 then .halts else .ask (.call (v a) (v x) (v g) input) s (heard s k)
  | .callcode a x g => .ask (.callcode (v a) (v x) (v g) input) s (heard s k)
  | .delegate a g => .ask (.delegate (v a) (v g) input) s (heard s k)
  | .static a g => .ask (.static (v a) (v g) input) s fun r => k r.2 (boolWord r.1) s

def Ask.op : Ask → EVM.Instr
  | .call .. => .call
  | .callcode .. => .callcode
  | .delegate .. => .delegatecall
  | .static .. => .staticcall

/-- The operands above the input, the top of the stack first. -/
def Ask.args : Ask → List Nat
  | .call a x g | .callcode a x g => [g,a,x]
  | .delegate a g | .static a g => [g,a]

def Ask.addr : Ask → Nat
  | .call a .. | .callcode a .. | .delegate a _ | .static a _ => a

/-- The machine is stuck at a wider address, so the code has to cut it. -/
def narrow (c : Ctx) (i : Nat) : Bool :=
  match c.node i with
  | some (.num a) => decide (a < 2^160)
  | some (.op .and [x,m]) => decide (x < i ∧ m < i ∧ c.node m = some (.num (2^160-1)))
  | _ => false

/-- An open STATICCALL has a constant gas operand other than `W - 1`. -/
def Ask.gasOk (c : Ctx) (w : Witness) : Ask → Bool
  | .static _ g => match c.node (w.atN g) with
    | some (.num n) => decide (n % W ≠ W - 1)
    | _ => false
  | _ => true

/-- The input lies in memory as the graph says, and is as long. `whole` is
    copied right before the call, so nothing is asked of memory. -/
def Input.lies (g : Nodes) (w : Witness) (s : CState) (off : Nat) (len : Tag) : Input → Bool
  | .words xs => decide (len = .lit (32 * xs.length)) && allBelowB g.length xs &&
      checkOuts P (bare w.low) s.mem off (xs.map w.atN)
  | .typed sel xs => decide (28 ≤ off ∧ len = .lit (4 + 32 * xs.length)) && allBelowB g.length (sel::xs) &&
      checkOuts P (bare w.low) s.mem (off-28) ((sel::xs).map w.atN)
  | .whole n => decide (off = 0 ∧ n < g.length) && exactIs P (bare w.low) len (w.atN n) &&
      decide ((bare w.low).node (w.atN n) = some .size)

/-- CALLDATACOPY of all the calldata to 0. -/
def wholeCode : List (Nat × Instr × Nat) :=
  [(0,.cdsize,1),(1,.push 0,2),(2,.push 0,3),(3,.cdcopy,4)]

def Input.copied (code : List Nat) (pc : Nat) : Input → Option Nat
  | .whole _ => if (wholeCode.all fun (k,i,n) => decide (opcode code (pc+k) = some (ofStock i,pc+n))) = true
      then some (pc+4) else none
  | _ => some pc

/-- The call at `s`. Its status becomes word `j`. The code cuts the address
    unless the way here says that it is `near`. -/
def ask (g : Nodes) (w : Witness) (code : List Nat) (s : CState) (q : Ask) (x : Input) (j : Nat)
    (near : Bool := false) :
    Option CState :=
  match drop q.args.length s.tags with
  | .lit off :: len :: .lit _ :: .lit 0 :: ts =>
    let r := w.atN j
    (x.copied code s.pc).bind fun pc =>
      if (opcode code pc = some (q.op,pc+1) ∧ operands g w s.tags q.args = true ∧
          (narrow (bare w.low) (w.atN q.addr) || near) = true ∧ q.gasOk (bare w.low) w = true) ∧
          x.lies g w s off len = true ∧
          (bare w.low).node r = some (.wvar j) ∧ fresh w.low j r ts = true then
        some ⟨pc+1,.is r :: ts,[]⟩
      else none
  | _ => none

/-- What a bound word leaves on the stack. -/
theorem bound {g w cd e j a ts st} (v : Valid g w) (ha : a < W)
    (node : (bare w.low).node (w.atN j) = some (.wvar j))
    (fr : fresh w.low j (w.atN j) ts = true) (hs : Stack w.low cd e ts st) :
    Stack w.low cd (bindWord e j a) (.is (w.atN j) :: ts) (a :: st) := by
  refine ⟨⟨?_,ha⟩,rebind fr a hs⟩
  rw [Kernel.den_wvar _ _ _ _ _ (ctx_node v.low node)]
  simp [bindWord,put]

theorem bounded {e j a} (he : Bounded e) (ha : a < W) : Bounded (bindWord e j a) := by
  intro k
  simp only [bindWord,put]
  split <;> first | exact ha | exact he k

theorem narrow_ok {g w i cd e} (v : Valid g w) (h : narrow (bare w.low) i = true) :
    value w.low cd e i < 2^160 := by
  unfold narrow at h
  show Kernel.den _ _ _ _ _ _ < _
  split at h
  · rename_i n
    rw [Kernel.den_num _ _ _ _ _ (ctx_node v.low n)]
    exact of_decide_eq_true h
  · rename_i n
    obtain ⟨lx,lm,m⟩ := of_decide_eq_true h
    rw [Kernel.den_op _ _ _ _ _ (ctx_node v.low n) ⟨lx,lm,trivial⟩]
    simp only [Op.eval,List.map_cons,List.map_nil]
    rw [Kernel.den_num _ _ _ _ _ (ctx_node v.low m)]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  · cases h

/-- The selector is the end of a word, and the arguments come after it. -/
theorem typed_bytes (f : Nat → Nat) (o n : Nat) :
    bytesAt f (o+28) (4+32*n) = callData (loadWord f o) (readWords f (o+32) n) := by
  have word := bytesAt_word f o
  rw [show 32 = 28+4 from rfl,bytesAt_add,bytesOf_split] at word
  have len : (bytesAt f o 28).length = (bytesOf 28 (loadWord f o >>> (8*4))).length := by
    rw [bytesAt_length,bytesOf_length]
  rw [bytesAt_add,(List.append_inj word len).2,Nat.add_assoc,bytesAt_words]
  rfl


/-- The input bytes are in memory at the instruction, and the code up to it
    changes nothing else. -/
theorem input_ok {g w code cd} {ex : Extra} {s x pc off len n e m own} (v : Valid g w) (he : Bounded e)
    (hm : At w.low cd e s m) (hn : TagOk P cd.toCall Kernel.noLoops e w.low len n)
    (copied : Input.copied code s.pc x = some pc) (lies : x.lies g w s off len = true) :
    ∃ mem, bytesAt mem off n = x.bytes cd.toCall (value g cd e) ∧ ∀ r,
      From cd (ex.full code) (frame ⟨pc,m.stack,mem⟩ own ex.ret) r → From cd (ex.full code) (frame m own ex.ret) r := by
  cases x with
  | words xs =>
    cases copied
    simp only [Input.lies,Bool.and_eq_true,decide_eq_true_eq] at lies
    obtain ⟨⟨rfl,lt⟩,outs⟩ := lies
    change n = 32 * xs.length at hn
    subst n
    have mem := checkOuts_sound v.low hm.2.2 _ _ outs
    rw [List.length_map,refs v cd e he xs lt] at mem
    refine ⟨m.mem,by rw [bytesAt_words,mem]; rfl,fun r run => ?_⟩
    rwa [← hm.1] at run
  | typed sel xs =>
    cases copied
    simp only [Input.lies,Bool.and_eq_true,decide_eq_true_eq] at lies
    obtain ⟨⟨⟨big,rfl⟩,lt⟩,outs⟩ := lies
    change n = 4 + 32 * xs.length at hn
    subst n
    have mem := checkOuts_sound v.low hm.2.2 _ _ outs
    rw [List.length_map,refs v cd e he _ lt] at mem
    simp only [List.length_cons,readWords,List.map_cons,List.cons.injEq] at mem
    refine ⟨m.mem,?_,fun r run => ?_⟩
    · have b := typed_bytes m.mem (off-28) xs.length
      rw [Nat.sub_add_cancel big,mem.1,mem.2] at b
      exact b
    · rwa [← hm.1] at run
  | whole i =>
    simp only [Input.copied] at copied
    split at copied <;> try contradiction
    rename_i steps
    cases copied
    simp only [Input.lies,Bool.and_eq_true,decide_eq_true_eq] at lies
    obtain ⟨⟨⟨rfl,lt⟩,tag⟩,sized⟩ := lies
    simp only [wholeCode,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq,opcode_eq] at steps
    obtain ⟨p0,p1,p2,p3⟩ := steps
    replace p0 := ex.fetch p0
    rw [Nat.add_zero] at p0
    replace p1 := ex.fetch p1
    replace p2 := ex.fetch p2
    replace p3 := ex.fetch p3
    have hn : n = value w.low cd e (w.atN i) := (exactIs_sound v.low hn tag).1
    have size : value w.low cd e (w.atN i) = cd.size % W := Kernel.den_size _ _ _ _ _ (ctx_node v.low sized)
    have width : n = cd.size % W := hn.trans size
    refine ⟨copyData cd.data 0 0 n m.mem,?_,fun r run => ?_⟩
    · show _ = bytesAt cd.data 0 (value g cd e i)
      rw [← v.refines cd e i he lt,← hn]
      refine bytesAt_congr _ _ _ fun i hi => ?_
      simp only [copyData,Nat.zero_add]
      rw [ite_eq_left ⟨Nat.zero_le _,hi⟩,Nat.sub_zero,Nat.mod_mod]
    obtain ⟨pc,st,mem⟩ := m
    have hpc : pc = s.pc := hm.1
    subst hpc
    refine onward (m' := frame ⟨s.pc+1,n::st,mem⟩ own ex.ret) ?_ <|
      onward (m' := frame ⟨s.pc+2,0::n::st,mem⟩ own ex.ret) ?_ <|
      onward (m' := frame ⟨s.pc+3,0::0::n::st,mem⟩ own ex.ret) ?_ <|
      onward (m' := frame ⟨s.pc+4,st,copyData cd.data 0 0 n mem⟩ own ex.ret) ?_ run
    · rw [width]; exact step_next p0 rfl
    · exact step_next p1 rfl
    · exact step_next p2 rfl
    · exact step_next p3 rfl

/-- REVERT with bytes that hold words. -/
def raises (g : Nodes) (w : Witness) (code : List Nat) (s : CState) (x : Input) : Bool :=
  match s.tags with
  | .lit off :: len :: _ => (x.copied code s.pc).any fun pc =>
      decide (opcode code pc = some (ofStock .revert,pc+1)) && x.lies g w s off len
  | _ => false

theorem raises_ok {z g w code cd} {ex : Extra} {s x} (v : Valid g w) (h : raises g w code s x = true) :
    Resume w.low code cd ex s z fun e _ => .reverts (x.bytes cd.toCall (value g cd e)) := by
  intro e own m _ he hm
  simp only [raises] at h
  split at h <;> try contradiction
  rename_i off len ts tags
  simp only [Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,opcode_eq] at h
  obtain ⟨pc,copied,dec,lies⟩ := h
  replace dec := ex.fetch dec
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨o,_,eq,ho,h1⟩ := rel_cons stack
  obtain ⟨n,_,rfl,hn,_⟩ := rel_cons h1
  change o = off at ho
  subst o
  obtain ⟨mem,bytes,back⟩ := input_ok (own := own) v he hm hn copied lies
  refine back _ ?_
  rw [From]
  exact ⟨1,step_done (out := .reverts _) dec (by simp only [execI,eq,bytes])⟩

/-- The call instruction itself. The stack and the input are given. -/
theorem asks_ok {code cd} {ex : Extra} {pc : Nat} {q : Ask} {v : Nat → Nat} {own : Own}
    {off len o : Nat} {rest : List Nat} {mem : Nat → Nat} {e : Kernel.Env} {j : Nat}
    {k : List Nat → Tail}
    (dec : EVM.fetch (ex.full code) pc = some (q.op,pc+1)) (near : v q.addr < 2^160)
    (far : ∀ a n, q = .static a n → v n ≠ W - 1)
    (next : ∀ d a own, a < 2 → From cd (ex.full code) (frame ⟨pc+1,a::rest,mem⟩ own d) (k d (bindWord e j a) own)) :
    From cd (ex.full code) (frame ⟨pc,q.args.map v ++ off::len::o::0::rest,mem⟩ own ex.ret)
      (q.eval cd v own (bytesAt mem off len) fun d a s => k d (bindWord e j a) s) := by
  have near : ¬ 2^160 ≤ v q.addr := Nat.not_le.mpr near
  -- The output window is empty.
  have quiet : ∀ d, EVM.writeReply mem o 0 d = mem := fun d => by
    funext i; simp only [EVM.writeReply,EVM.write,Nat.zero_min]; exact ite_eq_right (by omega)
  have state (a : Nat) (s : Own) (d : List Nat) :
      (⟨pc+1,a::rest,EVM.writeReply mem o 0 d,s,d⟩ : EVM.State) = frame ⟨pc+1,a::rest,mem⟩ s d :=
    congrArg (fun μ => (⟨pc+1,a::rest,μ,s,d⟩ : EVM.State)) (quiet d)
  have after : ∀ f : Reply → EVM.State,
      (∀ d, f (.failed d) = frame ⟨pc+1,0::rest,mem⟩ own d) →
      (∀ d st l, f (.ok d st l) = frame ⟨pc+1,1::rest,mem⟩ (own.afterCall st l) d) →
      ∀ r, From cd (ex.full code) (f r) (heard own (fun d a s => k d (bindWord e j a) s) r) := by
    intro f no yes r
    cases r with
    | failed d => rw [no]; exact next _ _ _ (by decide)
    | ok d st l => rw [yes]; exact next _ _ _ (by decide)
  cases q with
  | call a x n =>
    have near : ¬ 2^160 ≤ v a := near
    simp only [Ask.eval]
    split
    · rename_i yes
      replace yes : cd.static = true ∧ 0 < v x := by
        simpa only [Bool.and_eq_true,decide_eq_true_eq] using yes
      rw [From]
      exact ⟨1,by simp only [segment,EVM.step,frame,dec,Ask.op,Ask.args,EVM.execute,List.map_cons,List.map_nil,List.cons_append,
        List.nil_append,ite_eq_right near,ite_eq_left yes]⟩
    · rename_i no
      replace no : ¬ (cd.static = true ∧ 0 < v x) := by
        simpa only [Bool.and_eq_true,decide_eq_true_eq] using no
      rw [From]
      refine ⟨1,_,by simp only [segment,EVM.step,frame,dec,Ask.op,Ask.args,EVM.execute,List.map_cons,List.map_nil,List.cons_append,
        List.nil_append,ite_eq_right near,ite_eq_right no]; rfl,?_⟩
      exact after _ (fun d => state 0 own d) fun d st l => state 1 (own.afterCall st l) d
  | callcode a x n =>
    have near : ¬ 2^160 ≤ v a := near
    simp only [Ask.eval]
    rw [From]
    refine ⟨1,_,by simp only [segment,EVM.step,frame,dec,Ask.op,Ask.args,EVM.execute,List.map_cons,List.map_nil,List.cons_append,
      List.nil_append,ite_eq_right near]; rfl,?_⟩
    exact after _ (fun d => state 0 own d) fun d st l => state 1 (own.afterCall st l) d
  | delegate a n =>
    have near : ¬ 2^160 ≤ v a := near
    simp only [Ask.eval]
    rw [From]
    refine ⟨1,_,by simp only [segment,EVM.step,frame,dec,Ask.op,Ask.args,EVM.execute,List.map_cons,List.map_nil,List.cons_append,
      List.nil_append,ite_eq_right near]; rfl,?_⟩
    exact after _ (fun d => state 0 own d) fun d st l => state 1 (own.afterCall st l) d
  | static a n =>
    have far := far a n rfl
    have near : ¬ 2^160 ≤ v a := near
    simp only [Ask.eval]
    rw [From]
    refine ⟨1,_,by simp only [segment,EVM.step,frame,dec,Ask.op,Ask.args,EVM.execute,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,ite_eq_right near,ne_eq,far,not_false_eq_true,ite_true]; rfl,fun r => ?_⟩
    exact (state (boolWord r.1) own r.2).symm ▸ (next r.2 (boolWord r.1) own (by unfold boolWord; split <;> decide))

theorem ask_ok {z g w code cd} {ex : Extra} {s q x j t low} {k : List Nat → Tail} (v : Valid g w)
    (h : ask g w code s q x j low = some t)
    (small : low = true → ∀ e, z e → value g cd e q.addr < 2^160)
    (next : ∀ d, Resume w.low code cd {ex with ret := d} t (Reach [j] z) (k d)) :
    Resume w.low code cd ex s z fun e own =>
      q.eval cd (value g cd e) own (x.bytes cd.toCall (value g cd e)) fun d a s => k d (bindWord e j a) s := by
  intro e own m hz he hm
  simp only [ask] at h
  split at h <;> try contradiction
  rename_i off len o ts tags
  obtain ⟨pc,copied,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨⟨dec,args,near,gas⟩,lies,node,fr⟩ := ok
  rw [opcode_eq] at dec
  replace dec := ex.fetch dec
  obtain ⟨rest,eq,hs⟩ := pop v args he hm.2.1
  rw [tags] at hs
  obtain ⟨o',_,rfl,ho,h1⟩ := rel_cons hs
  obtain ⟨n,_,rfl,hn,h2⟩ := rel_cons h1
  obtain ⟨x',_,rfl,_,h3⟩ := rel_cons h2
  obtain ⟨y,r,rfl,hy,h4⟩ := rel_cons h3
  change o' = off at ho
  change y = 0 at hy
  subst o' y
  have addr : q.addr < g.length := by
    have lt := allBelowB_sound _ (Bool.and_eq_true_iff.mp args).1
    cases q <;> exact lt.2.1
  have gasLt : ∀ a n, q = .static a n → n < g.length := by
    rintro a n rfl
    exact (allBelowB_sound _ (Bool.and_eq_true_iff.mp args).1).1
  have near : value g cd e q.addr < 2^160 := by
    rcases Bool.or_eq_true_iff.mp near with near | near
    · rw [← v.refines cd e _ he addr]
      exact narrow_ok v near
    · exact small near e hz
  have far : ∀ a n, q = .static a n → value g cd e n ≠ W - 1 := by
    rintro a n eq
    have lt := gasLt a n eq
    subst eq
    simp only [Ask.gasOk] at gas
    split at gas <;> try contradiction
    rename_i c nd
    have ne := of_decide_eq_true gas
    rw [← v.refines cd e _ he lt]
    show Kernel.den _ _ _ _ _ _ ≠ _
    rw [Kernel.den_num _ _ _ _ _ (ctx_node v.low nd)]
    rintro rfl
    exact ne (by decide)
  obtain ⟨mem,same,go⟩ := input_ok v (own := own) he hm hn copied lies
  refine go _ ?_
  dsimp only
  rw [eq,← same]
  refine asks_ok dec near far fun d a own lt => ?_
  have lt : a < W := Nat.lt_trans lt (by decide)
  exact next d _ _ _ (reach_bind hz j _) (bounded he lt) ⟨rfl,bound v lt node fr h4,memOk_nil' _⟩

/-- A question about one word: the gas left, or what an account has at this
    point. The machine cuts the address itself. -/
inductive Look where
  | gas
  | balance (addr : Nat)
  | codeSize (addr : Nat)
  | codeHash (addr : Nat)
  deriving Repr, DecidableEq

def Look.eval (v : Nat → Nat) (s : Own) (k : Nat → Run) : Look → Run
  | .gas => .ask .gas s fun n => k (n % W)
  | .balance a => .ask (.balance (v a % 2^160)) s fun n => k (n % W)
  | .codeSize a => .ask (.codeSize (v a % 2^160)) s fun n => k (n % W)
  | .codeHash a => .ask (.codeHash (v a % 2^160)) s fun n => k (n % W)

def Look.op : Look → EVM.Instr
  | .gas => .gas
  | .balance _ => .balance
  | .codeSize _ => .extcodesize
  | .codeHash _ => .extcodehash

def Look.args : Look → List Nat
  | .gas => []
  | .balance a | .codeSize a | .codeHash a => [a]

def look (g : Nodes) (w : Witness) (code : List Nat) (s : CState) (q : Look) (j : Nat) : Option CState :=
  let r := w.atN j
  let ts := drop q.args.length s.tags
  if opcode code s.pc = some (q.op,s.pc+1) ∧ operands g w s.tags q.args = true ∧
      (bare w.low).node r = some (.wvar j) ∧ fresh w.low j r ts = true then
    some ⟨s.pc+1,.is r :: ts,remember (live r) s.mem⟩
  else none

theorem look_ok {z g w code cd} {ex : Extra} {s q j t k} (v : Valid g w)
    (h : look g w code s q j = some t) (next : Resume w.low code cd ex t (Reach [j] z) k) :
    Resume w.low code cd ex s z fun e own => q.eval (value g cd e) own fun n => k (bindWord e j n) own := by
  intro e own m hz he hm
  simp only [look,opcode_eq] at h
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨dec,args,node,fr⟩ := ok
  replace dec := ex.fetch dec
  obtain ⟨rest,eq,hs⟩ := pop v args he hm.2.1
  obtain ⟨pc,st,mem⟩ := m
  have hpc : pc = s.pc := hm.1
  subst hpc
  simp only at eq
  subst eq
  have go (n : Nat) : From cd (ex.full code) (frame ⟨s.pc+1,n % W :: rest,mem⟩ own ex.ret) (k (bindWord e j (n % W)) own) :=
    have lt : n % W < W := Nat.mod_lt _ (by decide)
    next _ _ _ (reach_bind hz j _) (bounded he lt) ⟨rfl,bound v lt node fr hs,rebind_mem fr _ hm.2.2⟩
  cases q <;> simp only [Look.eval] <;> rw [From] <;>
    exact ⟨1,_,by simp only [segment,EVM.step,frame,dec,Look.op,Look.args,EVM.execute,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append],go⟩

/-- SELFDESTRUCT ends the frame. Nothing is asked of what lies below. -/
def destroys (g : Nodes) (w : Witness) (code : List Nat) (s : CState) (to : Nat) : Bool :=
  decide (opcode code s.pc = some (.selfdestruct,s.pc+1)) && operands g w s.tags [to]

theorem destroys_ok {z g w code cd} {ex : Extra} {s to} (v : Valid g w) (h : destroys g w code s to = true) :
    Resume w.low code cd ex s z fun e own =>
      if cd.static then .halts else .destroys (value g cd e to % 2^160) own := by
  intro e own m _ he hm
  simp only [destroys,opcode_eq,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨dec,args⟩ := h
  replace dec := ex.fetch dec
  obtain ⟨rest,eq,_⟩ := pop v args he hm.2.1
  split
  · rename_i yes
    rw [From]
    exact ⟨1,by simp only [segment,EVM.step,frame,hm.1,dec,EVM.execute,eq,List.map_cons,List.cons_append,yes,ite_true]⟩
  · rename_i no
    rw [From]
    exact ⟨1,by simp only [segment,EVM.step,frame,hm.1,dec,EVM.execute,eq,List.map_cons,List.cons_append,ite_eq_right no]⟩

/-- RETURNDATACOPY of the word at offset `at_`. The word becomes word `j`
    and is all that is known of memory afterwards. -/
def copy (g : Nodes) (w : Witness) (code : List Nat) (s : CState) (at_ j : Nat) : Option CState :=
  match s.tags with
  | .lit dst :: o :: .lit len :: ts =>
    let r := w.atN j
    if (opcode code s.pc = some (EVM.Instr.retcopy,s.pc+1) ∧ operands g w [o] [at_] = true ∧ len = 32) ∧
        (bare w.low).node r = some (.wvar j) ∧ fresh w.low j r ts = true then
      some ⟨s.pc+1,ts,[Seg.word dst (.is r)]⟩
    else none
  | _ => none

theorem copy_ok {z g w code cd} {ex : Extra} {s at_ j t k} (v : Valid g w)
    (h : copy g w code s at_ j = some t) (next : Resume w.low code cd ex t (Reach [j] z) k) :
    Resume w.low code cd ex s z fun e own =>
      if value g cd e at_ + 32 ≤ ex.ret.length then
        k (bindWord e j (replyAt ex.ret (value g cd e at_))) own
      else .halts := by
  intro e own m hz he hm
  simp only [copy,opcode_eq] at h
  split at h <;> try contradiction
  rename_i dst o len ts tags
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨⟨dec,args,rfl⟩,node,fr⟩ := ok
  replace dec := ex.fetch dec
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨_,_,eq,ha,h1⟩ := rel_cons stack
  obtain ⟨b,_,rfl,hb,h2⟩ := rel_cons h1
  obtain ⟨_,r,rfl,hc,h3⟩ := rel_cons h2
  cases ha; cases hc
  obtain ⟨_,at_eq,_⟩ := pop v args he (st := [b]) ⟨hb,trivial⟩
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.cons.injEq] at at_eq
  dsimp only
  rw [← at_eq.1]
  split
  · rename_i enough
    have lt := loadWord_lt (fun i => (ex.ret.drop b).getD i 0) 0
    have top := bound (cd := cd) (e := e) v lt node fr h3
    refine onward (m' := frame ⟨s.pc+1,r,copyBytes (ex.ret.drop b) dst 32 m.mem⟩ own ex.ret)
      (by simp only [EVM.step,frame,hm.1,dec,EVM.execute,eq,ite_eq_left enough,EVM.reply_part _ _ _ _ _ enough])
      (next _ _ _ (reach_bind hz j _) (bounded he lt) ⟨rfl,top.2,fun asm _ => ?_⟩)
    have len : min 32 (ex.ret.drop b).length = 32 := by
      rw [List.length_drop]; exact Nat.min_eq_left (by omega)
    refine holds_here (w := Seg.word dst _) (a := dst) rfl top.1 (fun k h1 h2 => ?_)
      (fun k hk => ?_) (fun _ _ => lt) (memOk_nil' m.mem asm ‹_›)
    · have h2' : k < dst + 32 := h2
      rw [Nat.zero_add,getD_loadWord _ 0 (by omega : k - dst < 32)]
      simp only [copyBytes,len]
      rw [ite_eq_left ⟨h1,h2'⟩,Nat.mod_mod,Nat.zero_add]
    · have hk' : k < dst ∨ dst + 32 ≤ k := hk
      simp only [copyBytes,len]
      rw [ite_eq_right (by omega)]
  · rename_i short
    rw [From]
    exact ⟨1,by simp only [segment,EVM.step,frame,hm.1,dec,EVM.execute,eq,short,ite_false]⟩

/-- The whole return buffer to 0, then its size and 0 for the exit. -/
def relayCode : List (Nat × EVM.Instr × Nat) :=
  [(0,.retsize,1),(1,.push 0,2),(2,.push 0,3),(3,.retcopy,4),(4,.retsize,5),(5,.push 0,6)]

/-- RETURN or REVERT with all the bytes of the last reply. -/
def relays (code : List Nat) (s : CState) (ok : Bool) : Bool :=
  (relayCode.all fun (k,i,n) => decide (opcode code (s.pc+k) = some (i,s.pc+n))) &&
    decide (opcode code (s.pc+6) = some (ofStock (if ok then .ret else .revert),s.pc+7))

theorem relays_ok {z low code cd} {ex : Extra} {s ok} (h : relays code s ok = true) :
    Resume low code cd ex s z fun _ own =>
      if ok then output (replyBytes ex.ret) own else .reverts (replyBytes ex.ret) := by
  intro e own m _ _ hm
  simp only [relays,relayCode,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq,opcode_eq] at h
  obtain ⟨⟨p0,p1,p2,p3,p4,p5⟩,p6⟩ := h
  replace p0 := ex.fetch p0
  rw [Nat.add_zero] at p0
  replace p1 := ex.fetch p1
  replace p2 := ex.fetch p2
  replace p3 := ex.fetch p3
  replace p4 := ex.fetch p4
  replace p5 := ex.fetch p5
  replace p6 := ex.fetch p6
  obtain ⟨pc,st,mem⟩ := m
  have hpc : pc = s.pc := hm.1
  subst hpc
  let n := ex.ret.length % W
  let μ := copyBytes (ex.ret.drop 0) 0 n mem
  have fits : 0 + n ≤ ex.ret.length := by rw [Nat.zero_add]; exact Nat.mod_le _ _
  have bytes : bytesAt μ 0 n = replyBytes ex.ret := by
    have len : min n ex.ret.length = n := Nat.min_eq_left (by simpa using fits)
    have cut := bytesAt_cut μ (ex.ret.map (· % 256)) n 0 0 (by simpa using fits) (fun i hi => by
      simp only [μ,copyBytes,List.drop_zero,Nat.zero_add,len,Nat.sub_zero]
      rw [ite_eq_left ⟨Nat.zero_le _,hi⟩,Nat.mod_mod]
      have lt : i < ex.ret.length := by omega
      rw [getD_of_lt _ lt,getD_of_lt _ (show i < (ex.ret.map (· % 256)).length by simpa using lt),List.getElem_map])
    rw [List.drop_zero] at cut
    rw [cut,replyBytes,List.map_take]
  refine onward (m' := frame ⟨s.pc+1,n::st,mem⟩ own ex.ret) ?_ <|
    onward (m' := frame ⟨s.pc+2,0::n::st,mem⟩ own ex.ret) ?_ <|
    onward (m' := frame ⟨s.pc+3,0::0::n::st,mem⟩ own ex.ret) ?_ <|
    onward (m' := frame ⟨s.pc+4,st,μ⟩ own ex.ret) ?_ <|
    onward (m' := frame ⟨s.pc+5,n::st,μ⟩ own ex.ret) ?_ <|
    onward (m' := frame ⟨s.pc+6,0::n::st,μ⟩ own ex.ret) ?_ ?_
  case refine_7 =>
    rw [← bytes]
    cases ok
    · show From _ _ _ (.reverts _)
      rw [From]
      exact ⟨1,step_done (i := .revert) (out := .reverts _) p6 rfl⟩
    · show From _ _ _ (output _ _)
      rw [output_mem]
      split
      · rename_i whole
        rw [From]
        exact ⟨1,step_done (i := .ret) (out := .returns _) p6 (by simp only [execI,ite_eq_left whole])⟩
      · rename_i part
        rw [From]
        exact ⟨1,step_done (i := .ret) (out := .raw _) p6 (by simp only [execI,ite_eq_right part])⟩
  · simp only [EVM.step,frame,p0]; rfl
  · simp only [EVM.step,frame,p1]; rfl
  · simp only [EVM.step,frame,p2]; rfl
  · simp only [EVM.step,frame,p3,EVM.execute,μ,EVM.reply_part _ _ _ _ _ fits]
    exact ite_eq_left fits
  · simp only [EVM.step,frame,p4]; rfl
  · simp only [EVM.step,frame,p5]; rfl

end Tarn.Tx.DAG
