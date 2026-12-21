/- A slice of the checker for GAS and for CALL with an empty return
   window, one rule per question. The rules meet the production ones at
   DAG.Resume: spans, reads, writes, forks and whole Flow pieces on both
   sides of a question are Flow.lean's own. No generator emits this form.
   DAG.check_ok needs a return buffer shorter than 2^256, which nothing
   says of a CALL's reply, so no Flow piece is taken after one. -/
import Tarn.Tx.Flow

namespace Tarn.Tx.AskSlice
open Kernel DAG

private local instance : Modulus P := ⟨by decide, by decide⟩

/-- The answer of GAS becomes word `j`. Remembered memory is dropped, as
    after a storage read. -/
def gas (w : Witness) (code : List Nat) (s : CState) (j : Nat) : Option CState :=
  let r := w.atN j
  if opcode code s.pc = some (Tx.Op.gas,s.pc+1) ∧ (bare w.low).node r = some (.wvar j) ∧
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
  simp [bindWord,put]

theorem bounded {e j a} (he : Bounded e) (ha : a < W) : Bounded (bindWord e j a) := by
  intro k
  simp only [bindWord,put]
  split <;> first | exact ha | exact he k

theorem gas_ok {z g w code cd ret s j t k} (v : Valid g w)
    (h : gas w code s j = some t) (next : Resume w.low code cd ret t z k) :
    Resume w.low code cd ret s z fun e own =>
      .ask .gas own fun a => k (bindWord e j (a % W)) own := by
  intro e own m hz he hm
  simp only [gas,opcode_eq] at h
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨dec,node,fr⟩ := ok
  rw [From]
  refine ⟨1,fun a => ⟨⟨s.pc+1,a % W :: m.stack,m.mem⟩,own,ret⟩,?_,fun a => ?_⟩
  · simp only [segment,step,hm.1,dec,execute]
  · have lt : a % W < W := Nat.mod_lt _ (by decide)
    exact next _ _ _ hz (bounded he lt) ⟨rfl,bound v lt node fr hm.2.1,memOk_nil' _⟩

/-- CALL with operands gas, address and value from the graph, input words
    `data` from memory and an empty return window. The success bit becomes
    word `j`. The address has to be a literal, which bounds it. -/
def call (g : Nodes) (w : Witness) (code : List Nat) (s : CState)
    (gas addr value : Nat) (data : List Nat) (j : Nat) : Option CState :=
  match s.tags with
  | _ :: .lit a :: _ :: .lit off :: .lit len :: .lit 0 :: .lit 0 :: ts =>
    let r := w.atN j
    if (opcode code s.pc = some (Tx.Op.call,s.pc+1) ∧ operands g w s.tags [gas,addr,value] = true ∧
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

theorem call_ok {z g w code cd ret s gas addr value data j t k} (v : Valid g w)
    (h : call g w code s gas addr value data j = some t)
    (next : ∀ d, Resume w.low code cd d t z (k d)) :
    Resume w.low code cd ret s z
      (asks (DAG.value g cd) cd gas addr value data j k) := by
  intro e own m hz he hm
  simp only [call,opcode_eq] at h
  split at h <;> try contradiction
  rename_i t0 a t2 off len ts tags
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨⟨dec,args,small⟩,⟨rfl,lt,outs⟩,node,fr⟩ := ok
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
    rw [From]
    refine ⟨1,?_⟩
    simp only [segment,step,dec,execute,List.map_cons,List.map_nil,List.cons_append,
      List.nil_append,ite_eq_right near,ite_eq_left yes]
  · rename_i no
    rw [← input,From]
    refine ⟨1,fun
      | .failed d => resume (s.pc+1) r mm 0 0 own false d
      | .ok d store added => resume (s.pc+1) r mm 0 0 (own.afterCall store added) true d,?_,?_⟩
    · simp only [segment,step,dec,execute,List.map_cons,List.map_nil,List.cons_append,
        List.nil_append,ite_eq_right near,ite_eq_right no]
      exact congrArg some (congrArg (Boundary.ask _ _) (funext fun a => by cases a <;> rfl))
    · intro a
      cases a with
      | failed d =>
        exact next d _ _ _ hz (bounded he (by decide))
          ⟨rfl,bound v (by decide) node fr h4,memOk_nil' _⟩
      | ok d store added =>
        exact next d _ _ _ hz (bounded he (by decide))
          ⟨rfl,bound v (by decide) node fr h4,memOk_nil' _⟩

inductive Slice where
  | gas (j : Nat) (next : Slice)
  | call (gas addr value : Nat) (data : List Nat) (j : Nat) (next : Slice)
  /-- A Flow piece that ends in the state `cut`, where `next` starts. -/
  | seq (p : Flow) (cut : CState) (next : Slice)
  | flow (p : Flow)
  | write (temp : Bool) (key val : Nat) (next : Slice)
  | choose (cond : Nat) (yes no : Slice)
  | revert (data : List Nat)
  | finish (xs : List Nat)

def Slice.eval (v : Kernel.Env → Nat → Nat) (cd : TxCall) : Slice → List Nat → Tail
  | .gas j p,ret => fun e own => .ask .gas own fun a => eval v cd p ret (bindWord e j (a % W)) own
  | .call a b c d j p,_ => asks v cd a b c d j (eval v cd p)
  | .seq p _ q,ret => p.eval v cd ret (eval v cd q ret)
  | .flow p,ret => p.eval v cd ret fun _ _ => .halts
  | .write temp x y p,ret => fun e own =>
    if cd.static then .halts else eval v cd p ret e (update temp own (v e x) (v e y))
  | .choose i a b,ret => fun e own =>
    if v e i = 0 then eval v cd b ret e own else eval v cd a ret e own
  | .revert data,_ => fun _ _ => .reverts data
  | .finish xs,_ => fun e own => .pure (xs.map (v e)) own

/-- `short` says that the return buffer is still the frame's first one. -/
def Slice.check (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) :
    Bool → Slice → CState → Bool
  | short,.gas j p,s =>
    ((l.next w code s).bind fun t => AskSlice.gas w code t j).any (check g w l code short p)
  | _,.call a b c d j p,s =>
    ((l.next w code s).bind fun t => AskSlice.call g w code t a b c d j).any (check g w l code false p)
  | short,.seq p t q,s => short && DAG.check g w l code p s (some t) && check g w l code short q t
  | short,.flow p,s => short && DAG.check g w l code p s none
  | short,.write temp x y p,s =>
    ((l.next w code s).bind fun t => store g w code t temp x y).any (check g w l code short p)
  | short,.choose i a b,s => (l.next w code s).any fun t => (fork g w code t i).any fun (u,r) =>
    check g w l code short a u && check g w l code short b r
  | _,.revert data,s => (l.next w code s).any fun t => reverts w code t data
  | _,.finish xs,s => (l.next w code s).any fun t => DAG.finish g w code t xs

theorem Slice.check_ok {g w l code} (v : Valid g w) (cd z) :
    ∀ (p : Slice) short s ret, check g w l code short p s = true →
      (short = true → List.length ret < W) →
      Resume w.low code cd ret s z (p.eval (DAG.value g cd) cd ret)
  | .gas j p,short,s,ret,h,hr => by
    simp only [check,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨u,⟨t,hs,ht⟩,hp⟩ := h
    exact next_ok v hs (gas_ok v ht (check_ok v cd z p short u ret hp hr))
  | .call a b c d j p,_,s,ret,h,_ => by
    simp only [check,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨u,⟨t,hs,ht⟩,hp⟩ := h
    exact next_ok v hs (call_ok v ht fun d => check_ok v cd z p false u d hp (by simp))
  | .seq p t q,short,s,ret,h,hr => by
    simp only [check,Bool.and_eq_true] at h
    obtain ⟨⟨yes,hp⟩,hq⟩ := h
    exact DAG.check_ok v cd ret (hr yes) p s (some t) z _ hp
      (by rintro _ ⟨⟩; exact check_ok v cd z q short t ret hq hr)
  | .flow p,short,s,ret,h,hr => by
    simp only [check,Bool.and_eq_true] at h
    exact DAG.check_ok v cd ret (hr h.1) p s none z _ h.2 (by simp)
  | .write temp x y p,short,s,ret,h,hr => by
    simp only [check,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨u,⟨t,hs,ht⟩,hp⟩ := h
    exact next_ok v hs (store_ok v ht (check_ok v cd z p short u ret hp hr))
  | .choose i a b,short,s,ret,h,hr => by
    simp only [check,Option.any_eq_true,Bool.and_eq_true] at h
    obtain ⟨t,hs,⟨u,r⟩,hf,ha,hb⟩ := h
    exact next_ok v hs (fork_ok v hf (check_ok v cd z a short u ret ha hr)
      (check_ok v cd z b short r ret hb hr))
  | .revert data,_,s,ret,h,_ => by
    simp only [check,Option.any_eq_true] at h
    obtain ⟨t,hs,ht⟩ := h
    exact next_ok v hs (reverts_ok v ht cd ret z)
  | .finish xs,_,s,ret,h,_ => by
    simp only [check,Option.any_eq_true] at h
    obtain ⟨t,hs,ht⟩ := h
    exact next_ok v hs (finish_ok v ht cd ret z)

def accepts (g : Nodes) (p : Slice) (w : Witness) (l : Layout) (code : List Nat) :=
  upper g w && p.check g w l code true ⟨0,[],[]⟩

theorem verified {g p w l code} (h : accepts g p w l code = true) (cd pre) :
    Runs cd pre code (p.eval (DAG.value g cd) cd [] Kernel.noEnv pre) := by
  obtain ⟨u,c⟩ := Bool.and_eq_true_iff.mp h
  exact p.check_ok (upper_ok u) cd 0 true _ [] c (fun _ => by decide) Kernel.noEnv pre
    ⟨0,[],fun _ => 0⟩ rfl (fun _ => Nat.zero_lt_succ _) ⟨rfl,trivial,memOk_nil' _⟩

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

/-! A read, GAS, and a CALL that forwards exactly that answer with 32
    bytes of input. A failure reverts. A success stores the answer over
    what the callee left and returns the word read before the call. -/

def relayCode : List Nat :=
  [0x60,1,0x54,0x5a,0x5f,0x5f,0x60,32,0x5f,0x85,0x61,16,0,0x5f,0x35,0x5f,0x52,0x86,0xf1,
   0x60,25,0x57,0x5f,0x5f,0xfd,0x5b,0x5f,0x55,0x5f,0x52,0x60,32,0x5f,0xf3]

def relay : Tx (List Nat) := do
  let v ← sload 1
  let g ← Tx.gas
  let word ← MonadTarn.readCall (· 0)
  let (ok,_) ← Tx.call 0x1000 v g (wordsBytes [word])
  if ok then
    sstore 0 g
    return [v]
  else throw []

def relayNodes : Nodes := [.num 1,.wvar 1,.wvar 2,.num 0x1000,.word 0,.wvar 5,.num 0]
def relayWitness : Witness :=
  ⟨relayNodes,[0,1,2,3,4,5,6],relayNodes,[0,1,2,3,4,5,6],
   [.node ⟨0,.lit 1,[]⟩,.node ⟨1,.is 1,[]⟩,.node ⟨2,.is 2,[]⟩,.node ⟨3,.lit 0x1000,[]⟩,
    .node ⟨4,.word 0,[]⟩,.node ⟨5,.is 5,[]⟩,.node ⟨6,.lit 0,[]⟩],[0,1,2,3,4,5,6]⟩
def relayCuts : Layout := layout
  [(0,⟨1,[]⟩),(3,⟨0,[]⟩),(4,⟨11,[]⟩),(19,⟨1,[]⟩),(22,⟨2,[]⟩),(25,⟨2,[]⟩),(28,⟨4,[]⟩)]
def relayPath (gas addr value : Nat) (data : List Nat) : Slice :=
  .seq (.read (.slot 0) 1 .pass) ⟨3,[.is 1],[]⟩ <|
  .gas 2 <| .call gas addr value data 5 <|
  .choose 5 (.write false 6 2 (.finish [1])) (.revert [])

theorem relay_checked :
    accepts relayNodes (relayPath 2 3 1 [4]) relayWitness relayCuts relayCode = true := by
  decide +kernel

theorem relay_runs (cd : TxCall) (pre : Own) : Runs cd pre relayCode (relay cd pre) := by
  have eq : relay cd pre = (relayPath 2 3 1 [4]).eval (DAG.value relayNodes cd) cd []
      Kernel.noEnv pre := by
    simp only [relay,bind,Run.bind,sload,Tx.gas,Tx.call,MonadTarn.readCall]
    refine congrArg (RunWith.ask _ _) (funext fun a => ?_)
    show _ = if cd.static && pre.slot 1 % W > 0 then _ else _
    split
    · rfl
    · refine congrArg (RunWith.ask _ _) (funext fun r => ?_)
      cases r with
      | failed d => rfl
      | ok d store added =>
        show Run.bind (if cd.static then _ else _) _ = if cd.static then _ else _
        split <;> rfl
  rw [eq]
  exact verified relay_checked cd pre

/-! Every operand and the opcode itself are held to the source. -/

def refused (p : Slice) (code : List Nat) : Bool :=
  !accepts relayNodes p relayWitness relayCuts code

theorem reject_relay_mutations :
    -- The value for the gas, the gas for the value, no input, another word.
    (refused (relayPath 1 3 1 [4]) relayCode && refused (relayPath 2 3 2 [4]) relayCode &&
     refused (relayPath 2 3 1 []) relayCode && refused (relayPath 2 3 1 [1]) relayCode) = true ∧
    -- The gas on top is the value, another target, a window of 32 bytes.
    (refused (relayPath 2 3 1 [4]) (relayCode.set 17 0x87) &&
     refused (relayPath 2 3 1 [4]) (relayCode.set 11 17) &&
     refused (relayPath 2 3 1 [4]) (relayCode.set 4 0x59)) = true ∧
    -- CALLCODE for CALL, PC for GAS, a success that reverts.
    (refused (relayPath 2 3 1 [4]) (relayCode.set 18 0xf2) &&
     refused (relayPath 2 3 1 [4]) (relayCode.set 3 0x58) &&
     refused (relayPath 2 3 1 [4]) (relayCode.set 20 22)) = true := by
  decide +kernel

/-- No Flow piece after a CALL, where the return buffer may be of any
    length. -/
theorem reject_flow_after_call :
    refused (.seq (.read (.slot 0) 1 .pass) ⟨3,[.is 1],[]⟩ <| .gas 2 <| .call 2 3 1 [4] 5 <|
      .flow (.choose 5 (.write false 6 2 (.finish [1])) (.revert []))) relayCode = true := by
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

/-- info: 'Tarn.Tx.AskSlice.verified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.AskSlice.verified

/-- info: 'Tarn.Tx.AskSlice.gas_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.AskSlice.gas_runs

/-- info: 'Tarn.Tx.AskSlice.relay_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.AskSlice.relay_runs
