/- A slice of the checker for GAS, for CALL with an empty return window and
   for reading the reply's bytes, one rule each. The rules meet the
   production ones at DAG.Resume: Flow.lean's own checker takes the pieces
   before, between and after them, for a reply of any length. No generator
   emits this form. -/
import Tarn.Tx.Flow
import Tarn.Tx.Normalize

namespace Tarn.Tx.AskSlice
open Kernel DAG
open EVM (From frame segment)

private local instance : Modulus P := ⟨by decide, by decide⟩

/-- The answer of GAS becomes word `j`. Remembered memory is dropped, as
    after a storage read. -/
def gas (w : Witness) (code : List Nat) (s : CState) (j : Nat) : Option CState :=
  let r := w.atN j
  if opcode code s.pc = some (EVM.Instr.gas,s.pc+1) ∧ (bare w.low).node r = some (.wvar j) ∧
      fresh w.low j r s.tags = true then
    some ⟨s.pc+1,.is r :: s.tags,[]⟩
  else none

/-- What a bound word leaves on the stack. -/
theorem bound {g w cd e j a ts st} (v : Valid g w) (ha : a < W)
    (node : (bare w.low).node (w.atN j) = some (.wvar j))
    (fr : fresh w.low j (w.atN j) ts = true) (hs : Stack w.low cd e ts st) :
    Stack w.low cd (bindWord e j a) (.is (w.atN j) :: ts) (a :: st) := by
  refine ⟨⟨?_,ha⟩,rebind fr a hs⟩
  rw [Kernel.den_wvar _ _ _ _ _ (ctx_node v.low node)]
  simp [bindWord_eq,put]

theorem bounded {e j a} (he : Bounded e) (ha : a < W) : Bounded (bindWord e j a) := by
  intro k
  simp only [bindWord_eq,put]
  split <;> first | exact ha | exact he k

theorem gas_ok {z g w code cd} {ex : Extra} {s j t k} (v : Valid g w)
    (h : gas w code s j = some t) (next : Resume w.low code cd ex t (Reach [j] z) k) :
    Resume w.low code cd ex s z fun e own =>
      .ask .gas own fun a => k (bindWord e j (a % W)) own := by
  intro e own m hz he hm
  simp only [gas,opcode_eq] at h
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨dec,node,fr⟩ := ok
  replace dec := ex.fetch dec
  rw [From]
  refine ⟨1,fun a => frame ⟨s.pc+1,a % W :: m.stack,m.mem⟩ own ex.ret,?_,fun a => ?_⟩
  · simp only [segment,EVM.step,frame,hm.1,dec,EVM.execute]
  · have lt : a % W < W := Nat.mod_lt _ (by decide)
    exact next _ _ _ (reach_bind hz j _) (bounded he lt) ⟨rfl,bound v lt node fr hm.2.1,memOk_nil' _⟩

/-- CALL with operands gas, address and value from the graph, input words
    `data` from memory and an empty return window. The success bit becomes
    word `j`. The address has to be a literal, which bounds it. -/
def call (g : Nodes) (w : Witness) (code : List Nat) (s : CState)
    (gas addr value : Nat) (data : List Nat) (j : Nat) : Option CState :=
  match s.tags with
  | _ :: .lit a :: _ :: .lit off :: .lit len :: .lit 0 :: .lit 0 :: ts =>
    let r := w.atN j
    if (opcode code s.pc = some (EVM.Instr.call,s.pc+1) ∧ operands g w s.tags [gas,addr,value] = true ∧
        a < 2^160) ∧ (len = 32 * data.length ∧ allBelowB g.length data = true ∧
        checkOuts P (bare w.low) s.mem off (data.map w.atN) = true) ∧
        (bare w.low).node r = some (.wvar j) ∧ fresh w.low j r ts = true then
      some ⟨s.pc+1,.is r :: ts,[]⟩
    else none
  | _ => none

/-- Both arms go on in one state. Only the bit, the account and the
    return buffer tell them apart. -/
def reply (j : Nat) (k : List Nat → Tail) (e : Kernel.Env) (own : Own) : Reply → Run
  | .failed d => k d (bindWord e j 0) own
  | .ok d store added => k d (bindWord e j 1) (own.afterCall store added)

def asks (v : Kernel.Env → Nat → Nat) (cd : TxCall) (gas addr value : Nat) (data : List Nat)
    (j : Nat) (k : List Nat → Tail) : Tail := fun e own =>
  if cd.static && v e value > 0 then .halts else
    .ask (.call (v e addr) (v e value) (v e gas) (wordsBytes (data.map (v e)))) own
      (reply j k e own)

theorem call_ok {z g w code cd} {ex : Extra} {s gas addr value data j t k} (v : Valid g w)
    (h : call g w code s gas addr value data j = some t)
    (next : ∀ d, Resume w.low code cd {ex with ret := d} t (Reach [j] z) (k d)) :
    Resume w.low code cd ex s z
      (asks (DAG.value g cd) cd gas addr value data j k) := by
  intro e own m hz he hm
  simp only [call,opcode_eq] at h
  split at h <;> try contradiction
  rename_i t0 a t2 off len ts tags
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨⟨dec,args,small⟩,⟨rfl,lt,outs⟩,node,fr⟩ := ok
  replace dec := ex.fetch dec
  obtain ⟨rest,eq,hs⟩ := pop v args he hm.2.1
  have stack := hm.2.1
  rw [tags] at stack hs
  rw [eq] at stack
  have ha : DAG.value g cd e addr = a := stack.2.1
  obtain ⟨o,_,rfl,ho,h1⟩ := rel_cons hs
  obtain ⟨n,_,rfl,hn,h2⟩ := rel_cons h1
  obtain ⟨x,_,rfl,hx,h3⟩ := rel_cons h2
  obtain ⟨y,r,rfl,hy,h4⟩ := rel_cons h3
  change o = off at ho
  change n = 32 * data.length at hn
  change x = 0 at hx
  change y = 0 at hy
  subst o n x y
  have mem := checkOuts_sound v.low hm.2.2 _ _ outs
  rw [List.length_map,refs v cd e he data lt] at mem
  have near : ¬ 2^160 ≤ DAG.value g cd e addr := by rw [ha]; exact Nat.not_le.mpr small
  obtain ⟨pc,st,mm⟩ := m
  have hpc : pc = s.pc := hm.1
  subst pc
  simp only at eq mem
  subst st
  have input : bytesAt mm off (32 * data.length) = wordsBytes (data.map (DAG.value g cd e)) := by
    rw [bytesAt_words,mem]
  unfold asks
  split
  · rename_i yes
    replace yes : cd.static = true ∧ 0 < DAG.value g cd e value := by
      simpa only [Bool.and_eq_true,decide_eq_true_eq] using yes
    rw [From]
    refine ⟨1,?_⟩
    simp only [segment,EVM.step,frame,dec,EVM.execute,List.map_cons,List.map_nil,List.cons_append,
      List.nil_append,ite_eq_right near,ite_eq_left yes]
  · rename_i no
    replace no : ¬ (cd.static = true ∧ 0 < DAG.value g cd e value) := by
      simpa only [Bool.and_eq_true,decide_eq_true_eq] using no
    rw [← input,From]
    have quiet : ∀ d, EVM.writeReply mm 0 0 d = mm := fun d => by
      funext i; simp only [EVM.writeReply,EVM.write,Nat.zero_min]; exact ite_eq_right (by omega)
    refine ⟨1,fun
      | .failed d => frame ⟨s.pc+1,0::r,mm⟩ own d
      | .ok d store added => frame ⟨s.pc+1,1::r,mm⟩ (own.afterCall store added) d,?_,?_⟩
    · simp only [segment,EVM.step,frame,dec,EVM.execute,List.map_cons,List.map_nil,List.cons_append,
        List.nil_append,ite_eq_right near,ite_eq_right no]
      exact congrArg some (congrArg (EVM.Boundary.ask _ _) (funext fun a => by
        cases a <;> dsimp only <;> rw [quiet] <;> rfl))
    · intro a
      cases a with
      | failed d =>
        exact next d _ _ _ (reach_bind hz j _) (bounded he (by decide))
          ⟨rfl,bound v (by decide) node fr h4,memOk_nil' _⟩
      | ok d store added =>
        exact next d _ _ _ (reach_bind hz j _) (bounded he (by decide))
          ⟨rfl,bound v (by decide) node fr h4,memOk_nil' _⟩

/-- RETURNDATACOPY of one word. The word becomes word `j` and is all that
    is known of memory afterwards. -/
def copy (w : Witness) (code : List Nat) (s : CState) (off j : Nat) : Option CState :=
  match s.tags with
  | .lit dst :: .lit o :: .lit len :: ts =>
    let r := w.atN j
    if (opcode code s.pc = some (EVM.Instr.retcopy,s.pc+1) ∧ o = off ∧ len = 32) ∧
        (bare w.low).node r = some (.wvar j) ∧ fresh w.low j r ts = true then
      some ⟨s.pc+1,ts,[Seg.word dst (.is r)]⟩
    else none
  | _ => none

/-- Bytes past the end of the return buffer halt. -/
def copies (ret : List Nat) (off j : Nat) (k : Tail) : Tail := fun e own =>
  if off + 32 ≤ ret.length then
    k (bindWord e j (loadWord (fun i => (ret.drop off).getD i 0) 0)) own
  else .halts

theorem copy_ok {z g w code cd} {ex : Extra} {s off j t k} (v : Valid g w)
    (h : copy w code s off j = some t) (next : Resume w.low code cd ex t (Reach [j] z) k) :
    Resume w.low code cd ex s z (copies ex.ret off j k) := by
  intro e own m hz he hm
  simp only [copy,opcode_eq] at h
  split at h <;> try contradiction
  rename_i dst o len ts tags
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨⟨dec,rfl,rfl⟩,node,fr⟩ := ok
  replace dec := ex.fetch dec
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨_,_,eq,ha,h1⟩ := rel_cons stack
  obtain ⟨_,_,rfl,hb,h2⟩ := rel_cons h1
  obtain ⟨_,r,rfl,hc,h3⟩ := rel_cons h2
  cases ha; cases hb; cases hc
  unfold copies
  split
  · rename_i enough
    have lt := loadWord_lt (fun i => (ex.ret.drop o).getD i 0) 0
    have top := bound v lt node fr h3
    refine onward (m' := frame ⟨s.pc+1,r,copyBytes (ex.ret.drop o) dst 32 m.mem⟩ own ex.ret)
      (by simp only [EVM.step,frame,hm.1,dec,EVM.execute,eq,ite_eq_left enough,EVM.reply_part _ _ _ _ _ enough])
      (next _ _ _ (reach_bind hz j _) (bounded he lt) ⟨rfl,top.2,fun asm _ => ?_⟩)
    have len : min 32 (ex.ret.drop o).length = 32 := by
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

inductive Slice where
  | gas (j : Nat) (next : Slice)
  | call (gas addr value : Nat) (data : List Nat) (j : Nat) (next : Slice)
  | copy (off j : Nat) (next : Slice)
  /-- A Flow piece that ends in the state `cut`, where `next` starts. -/
  | seq (p : Flow) (cut : CState) (next : Slice)
  | flow (p : Flow)

def Slice.eval (v : Kernel.Env → Nat → Nat) (cd : TxCall) : Slice → Extra → Tail
  | .gas j p,ex => fun e own => .ask .gas own fun a => eval v cd p ex (bindWord e j (a % W)) own
  | .call a b c d j p,ex => asks v cd a b c d j fun d => eval v cd p {ex with ret := d}
  | .copy off j p,ex => copies ex.ret off j (eval v cd p ex)
  | .seq p _ q,ex => p.eval v cd ex (eval v cd q ex)
  | .flow p,ex => p.eval v cd ex fun _ _ => .halts

def Slice.check (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) :
    Slice → CState → Bool
  | .gas j p,s => ((l.next w code s).bind fun t => AskSlice.gas w code t j).any (check g w l code p)
  | .call a b c d j p,s =>
    ((l.next w code s).bind fun t => AskSlice.call g w code t a b c d j).any (check g w l code p)
  | .copy off j p,s =>
    ((l.next w code s).bind fun t => AskSlice.copy w code t off j).any (check g w l code p)
  | .seq p t q,s => p.still && DAG.check g w l code p s (some t) && check g w l code q t
  | .flow p,s => DAG.check g w l code p s none

theorem Slice.check_ok {g w l code} (v : Valid g w) (size : l.image = 0) (cd) :
    ∀ (p : Slice) s (ex : Extra) z, ex.image = [] → check g w l code p s = true →
      Resume w.low code cd ex s z (p.eval (DAG.value g cd) cd ex)
  | .gas j p,s,ex,z,no,h => by
    simp only [check,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨u,⟨t,hs,ht⟩,hp⟩ := h
    exact next_ok v hs (gas_ok v ht (check_ok v size cd p u ex _ no hp))
  | .call a b c d j p,s,ex,z,no,h => by
    simp only [check,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨u,⟨t,hs,ht⟩,hp⟩ := h
    exact next_ok v hs (call_ok v ht fun d => check_ok v size cd p u {ex with ret := d} _ no hp)
  | .copy off j p,s,ex,z,no,h => by
    simp only [check,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨u,⟨t,hs,ht⟩,hp⟩ := h
    exact next_ok v hs (copy_ok v ht (check_ok v size cd p u ex _ no hp))
  | .seq p t q,s,ex,z,no,h => by
    simp only [check,Bool.and_eq_true] at h
    exact DAG.check_ok v cd ex (by rw [no,size]; rfl) p s (some t) z _ h.1.2
      (by rintro d _ ⟨⟩ st; rw [st h.1.1]; exact check_ok v size cd q t ex _ no h.2)
  | .flow p,s,ex,z,no,h => DAG.check_ok v cd ex (by rw [no,size]; rfl) p s none z _ h (by simp)

def accepts (g : Nodes) (p : Slice) (w : Witness) (l : Layout) (code : List Nat) :=
  upper g w && decide (l.image = 0) && p.check g w l code ⟨0,[],[]⟩

theorem verified {g p w l code} (h : accepts g p w l code = true) (cd pre) :
    Runs cd pre code (p.eval (DAG.value g cd) cd {} Kernel.noEnv pre) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨u,size⟩,c⟩ := h
  have run := p.check_ok (upper_ok u) size cd _ {} (fun _ => True) rfl c Kernel.noEnv pre
    ⟨0,[],fun _ => 0⟩ trivial (fun _ => Nat.zero_lt_succ _) ⟨rfl,trivial,memOk_nil' _⟩
  rwa [Extra.full_ret] at run

/-! GAS, then a Flow that returns the answer. -/

def gasCode : List Nat := [0x5a,0x5f,0x52,0x60,32,0x5f,0xf3]
def gasNodes : Nodes := [.wvar 0]
def gasWitness : Witness := ⟨gasNodes,[0],gasNodes,[0],[.node ⟨0,.is 0,[]⟩],[0]⟩
def gasCuts : Layout := layout [(0,⟨0,[]⟩),(1,⟨4,[]⟩)]
def gasPath : Slice := .gas 0 (.flow (.finish [0]))

theorem gas_checked : accepts gasNodes gasPath gasWitness gasCuts gasCode = true := by
  decide +kernel

theorem gas_runs (cd : TxCall) (pre : Own) :
    Runs cd pre gasCode ((do return [← Tx.gas] : Tx (List Nat)) cd pre) :=
  verified gas_checked cd pre

/-! Two GAS in a row are two questions. Nothing makes the answers equal. -/

def twiceCode : List Nat := [0x5a,0x5a,0x60,32,0x52,0x5f,0x52,0x60,64,0x5f,0xf3]
def twiceNodes : Nodes := [.wvar 0,.wvar 1]
def twiceWitness : Witness :=
  ⟨twiceNodes,[0,1],twiceNodes,[0,1],[.node ⟨0,.is 0,[]⟩,.node ⟨1,.is 1,[]⟩],[0,1]⟩
def twiceCuts : Layout := layout [(0,⟨0,[]⟩),(1,⟨0,[]⟩),(2,⟨6,[]⟩)]
def twicePath : Slice := .gas 0 <| .gas 1 <| .flow (.finish [0,1])
def twice : Tx (List Nat) := do return [← Tx.gas,← Tx.gas]

theorem twice_checked : accepts twiceNodes twicePath twiceWitness twiceCuts twiceCode = true := by
  decide +kernel

theorem twice_runs (cd : TxCall) (pre : Own) : Runs cd pre twiceCode (twice cd pre) :=
  verified twice_checked cd pre

/-! A read, GAS, and a CALL that forwards exactly that answer with 32
    bytes of input. A failure or a reply shorter than a word reverts. The
    first word of the reply is logged and comes back beside the word read
    before the call, after a write over what the callee left. -/

def relayCode : List Nat :=
  [0x60,1,0x54,0x5a,0x5f,0x5f,0x60,32,0x5f,0x85,0x61,16,0,0x5f,0x35,0x5f,0x52,0x86,0xf1,
   0x60,25,0x57,0x5f,0x5f,0xfd,0x5b,0x3d,0x60,31,0x10,0x60,36,0x57,0x5f,0x5f,0xfd,
   0x5b,0x60,32,0x5f,0x5f,0x3e,0x60,32,0x5f,0xa0,0x5f,0x55,0x60,32,0x52,0x60,64,0x5f,0xf3]

def relay : Tx (List Nat) := do
  let v ← sload 1
  let g ← Tx.gas
  let word ← MonadTarn.readCall (· 0)
  let (ok,data) ← Tx.call 0x1000 v g (wordsBytes [word])
  Core.req ok []
  Core.req (decide (32 ≤ data.length % W)) []
  let first := loadWord (fun i => data.getD i 0) 0
  emit ⟨[],wordsBytes [first]⟩
  sstore 0 g
  return [first,v]

def relayNodes : Nodes :=
  [.num 1,.wvar 1,.wvar 2,.num 0x1000,.word 0,.wvar 5,.num 0,.wvar 7,.num 31,.op .lt [8,7],.wvar 10]
def relayWitness : Witness :=
  ⟨relayNodes,List.range 11,relayNodes,List.range 11,
   [.node ⟨0,.lit 1,[]⟩,.node ⟨1,.is 1,[]⟩,.node ⟨2,.is 2,[]⟩,.node ⟨3,.lit 0x1000,[]⟩,
    .node ⟨4,.word 0,[]⟩,.node ⟨5,.is 5,[]⟩,.node ⟨6,.lit 0,[]⟩,.node ⟨7,.is 7,[]⟩,
    .node ⟨8,.lit 31,[]⟩,.node ⟨9,.is 9,[8,7]⟩,.node ⟨10,.is 10,[]⟩],List.range 11⟩
def relayCuts : Layout := layout
  [(0,⟨1,[]⟩),(3,⟨0,[]⟩),(4,⟨11,[]⟩),(19,⟨1,[]⟩),(22,⟨2,[]⟩),(25,⟨1,[]⟩),(27,⟨3,[9]⟩),(33,⟨2,[]⟩),
   (36,⟨4,[]⟩),(41,⟨0,[]⟩),(42,⟨2,[]⟩),(46,⟨1,[]⟩),(48,⟨4,[]⟩)]

/-- After the CALL. The first Flow piece reads RETURNDATASIZE. The last
    one logs, writes and returns. -/
def replyPath (off word : Nat) : Slice :=
  .seq (.require 5 [] (.read .retSize 7 (.require 9 [] .pass)))
    ⟨41,[.lit 0,.lit 0,.lit 32,.is 2,.is 1],[]⟩ <|
  .copy off 10 <| .flow (.log [word] [] (.write false 6 2 (.finish [word,1])))

def relayPath (gas addr value : Nat) (data : List Nat) (off word : Nat) : Slice :=
  .seq (.read (.slot 0) 1 .pass) ⟨3,[.is 1],[]⟩ <|
  .gas 2 <| .call gas addr value data 5 <| replyPath off word

theorem relay_checked :
    accepts relayNodes (relayPath 2 3 1 [4] 0 10) relayWitness relayCuts relayCode = true := by
  decide +kernel

/-- What follows a successful CALL, with the bound words in place. -/
private theorem relay_reply (cd : TxCall) (own : Own) (d : List Nat) (e : Kernel.Env) :
    (replyPath 0 10).eval (DAG.value relayNodes cd) cd ⟨d,[],[]⟩ (bindWord e 5 1) own =
      if (if 31 < d.length % W then 1 else 0) = 0 then .reverts [] else
      if 0 + 32 ≤ d.length then
        if cd.static then .halts else
          let first := loadWord (fun i => (d.drop 0).getD i 0) 0
          .pure [first,e.word 1] ((own.emit ⟨[],wordsBytes [first]⟩).sstore 0 (e.word 2))
      else .halts := by
  have tree (v : Kernel.Env → Nat → Nat) (e : Kernel.Env) :
      (replyPath 0 10).eval v cd ⟨d,[],[]⟩ e own =
        let e7 := bindWord e 7 (d.length % W)
        let e10 := bindWord e7 10 (loadWord (fun i => (d.drop 0).getD i 0) 0)
        if v e 5 = 0 then .reverts [] else if v e7 9 = 0 then .reverts [] else
        if 0 + 32 ≤ d.length then
          if cd.static then .halts else if cd.static then .halts else
            .pure [v e10 10,v e10 1]
              ((own.emit ⟨[],wordsBytes [v e10 10]⟩).sstore (v e10 6) (v e10 2))
        else .halts := rfl
  have v1 (e) : DAG.value relayNodes cd e 1 = e.word 1 := rfl
  have v2 (e) : DAG.value relayNodes cd e 2 = e.word 2 := rfl
  have v5 (e) : DAG.value relayNodes cd e 5 = e.word 5 := rfl
  have v6 (e) : DAG.value relayNodes cd e 6 = 0 := rfl
  have v9 (e) : DAG.value relayNodes cd e 9 = if 31 < e.word 7 then 1 else 0 := rfl
  have v10 (e) : DAG.value relayNodes cd e 10 = e.word 10 := rfl
  rw [tree]
  simp only [v1,v2,v5,v6,v9,v10,bindWord_eq,put]
  cases cd.static <;> rfl

theorem relay_runs (cd : TxCall) (pre : Own) : Runs cd pre relayCode (relay cd pre) := by
  have eq : relay cd pre = (relayPath 2 3 1 [4] 0 10).eval (DAG.value relayNodes cd) cd {}
      Kernel.noEnv pre := by
    simp only [relay,bind,Run.bind,sload,Tx.gas,Tx.call,MonadTarn.readCall]
    refine congrArg (RunWith.ask _ _) (funext fun a => ?_)
    show _ = if cd.static && pre.slot 1 % W > 0 then _ else _
    split
    · rfl
    · refine congrArg (RunWith.ask _ _) (funext fun r => ?_)
      cases r with
      | failed d => simp only [Run.bind,req_apply]; rfl
      | ok d store added =>
        simp only [Run.bind,req_apply,ite_true,decide_eq_true_eq]
        refine Eq.trans ?_ (relay_reply cd _ d _).symm
        -- The size is read modulo W, so the copy cannot run past the end.
        by_cases long : 32 ≤ d.length % W
        · have fits : 0 + 32 ≤ d.length := by
            rw [Nat.zero_add]; exact Nat.le_trans long (Nat.mod_le _ _)
          rw [ite_eq_left long,ite_eq_left (show 31 < d.length % W from long),ite_eq_left fits,
            ite_eq_right (by decide)]
          simp only [emit,sstore,Tx.write]
          cases cd.static <;> rfl
        · rw [ite_eq_right long,ite_eq_right (show ¬ 31 < d.length % W from long),ite_eq_left rfl]
          rfl
  rw [eq]
  exact verified relay_checked cd pre

/-! Every operand and the opcode itself are held to the source. -/

def refused (p : Slice) (code : List Nat) : Bool :=
  !accepts relayNodes p relayWitness relayCuts code

theorem reject_relay_mutations :
    -- The value for the gas, the gas for the value, no input, another word.
    (refused (relayPath 1 3 1 [4] 0 10) relayCode && refused (relayPath 2 3 2 [4] 0 10) relayCode &&
     refused (relayPath 2 3 1 [] 0 10) relayCode && refused (relayPath 2 3 1 [1] 0 10) relayCode) = true ∧
    -- The gas on top is the value, another target, a window of 32 bytes.
    (refused (relayPath 2 3 1 [4] 0 10) (relayCode.set 17 0x87) &&
     refused (relayPath 2 3 1 [4] 0 10) (relayCode.set 11 17) &&
     refused (relayPath 2 3 1 [4] 0 10) (relayCode.set 4 0x59)) = true ∧
    -- CALLCODE for CALL, PC for GAS, a success that reverts.
    (refused (relayPath 2 3 1 [4] 0 10) (relayCode.set 18 0xf2) &&
     refused (relayPath 2 3 1 [4] 0 10) (relayCode.set 3 0x58) &&
     refused (relayPath 2 3 1 [4] 0 10) (relayCode.set 20 22)) = true := by
  decide +kernel

theorem reject_reply_mutations :
    -- Another offset in the source, or the size returned for the word.
    (refused (relayPath 2 3 1 [4] 1 10) relayCode && refused (relayPath 2 3 1 [4] 0 7) relayCode) = true ∧
    -- CALLDATASIZE for the size, a bound of 30, CALLDATACOPY for the copy,
    -- 31 bytes copied, no copy at all.
    (refused (relayPath 2 3 1 [4] 0 10) (relayCode.set 26 0x36) &&
     refused (relayPath 2 3 1 [4] 0 10) (relayCode.set 28 30) &&
     refused (relayPath 2 3 1 [4] 0 10) (relayCode.set 41 0x37) &&
     refused (relayPath 2 3 1 [4] 0 10) (relayCode.set 38 31) &&
     refused (relayPath 2 3 1 [4] 0 10) (relayCode.set 41 0x5b)) = true := by
  decide +kernel

/-- A span is stock code. It cannot hide an EXTCODECOPY, whose rule the Tx
    machine cuts, nor a question. -/
theorem reject_in_span :
    [0x3c,0x5a,0xf1,0xfa].all (fun op => !piece gasWitness.graph [op] 1) = true ∧
    piece gasWitness.graph [0x50] 1 = true := by decide +kernel

end Tarn.Tx.AskSlice

/-- info: 'Tarn.Tx.AskSlice.gas_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.AskSlice.gas_ok

/-- info: 'Tarn.Tx.AskSlice.call_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.AskSlice.call_ok

/-- info: 'Tarn.Tx.AskSlice.copy_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.AskSlice.copy_ok

/-- info: 'Tarn.Tx.AskSlice.verified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.AskSlice.verified

/-- info: 'Tarn.Tx.AskSlice.gas_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.AskSlice.gas_runs

/-- info: 'Tarn.Tx.AskSlice.twice_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.AskSlice.twice_runs

/-- info: 'Tarn.Tx.AskSlice.relay_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.AskSlice.relay_runs
