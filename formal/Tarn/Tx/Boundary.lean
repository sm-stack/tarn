/- Ordered operations consume only checked graph IDs. A write threads
   the actual frame to the continuation. No load reads a symbolic store. -/
import Tarn.Tx.Graph

namespace Tarn.Tx.DAG
open Kernel

private local instance : Modulus P := ⟨by decide, by decide⟩

deriving instance DecidableEq for Tx.Op

inductive Read where
  | slot (key : Nat) | temp (key : Nat) | blockhash (number : Nat) | blobhash (i : Nat)
  | caller | address | origin | gasprice | coinbase | timestamp | number
  | prevrandao | gaslimit | chainid | selfbalance | basefee | blobbasefee | retSize
  deriving Repr, DecidableEq

def Read.op : Read → Tx.Op
  | .slot _ => .sload | .temp _ => .tload | .blockhash _ => .blockhash | .blobhash _ => .blobhash
  | .caller => .caller | .address => .address | .origin => .origin | .gasprice => .gasprice
  | .coinbase => .coinbase | .timestamp => .timestamp | .number => .number
  | .prevrandao => .prevrandao | .gaslimit => .gaslimit | .chainid => .chainid
  | .selfbalance => .selfbalance | .basefee => .basefee | .blobbasefee => .blobbasefee
  | .retSize => .retSize

def Read.args : Read → List Nat
  | .slot k | .temp k | .blockhash k | .blobhash k => [k]
  | _ => []

def Read.get (cd : TxCall) (s : Own) (ex : Extra) (v : Nat → Nat) : Read → Nat
  | .slot k => s.slot (v k) % W
  | .temp k => s.temp (v k) % W
  | .blockhash k => cd.blockCtx.blockhash (v k) % W
  | .blobhash k => cd.blockCtx.blobhash (v k) % W
  | .caller => cd.sender % 2^160
  | .address => cd.self % 2^160
  | .origin => cd.blockCtx.origin % W
  | .gasprice => cd.blockCtx.gasprice % W
  | .coinbase => cd.blockCtx.coinbase % W
  | .timestamp => cd.blockCtx.timestamp % W
  | .number => cd.blockCtx.number % W
  | .prevrandao => cd.blockCtx.prevrandao % W
  | .gaslimit => cd.blockCtx.gaslimit % W
  | .chainid => cd.blockCtx.chainid % W
  | .selfbalance => s.store.balance % W
  | .basefee => cd.blockCtx.basefee % W
  | .blobbasefee => cd.blockCtx.blobbasefee % W
  | .retSize => ex.ret.length % W

def operands (g : Nodes) (w : Witness) (ts : List Tag) (xs : List Nat) :=
  allBelowB g.length xs && exactAll P (bare w.low) ts (xs.map w.atN)

theorem refs {g w} (v : Valid g w) (cd e) (he : Bounded e) :
    ∀ xs, allBelowB g.length xs = true →
      (xs.map w.atN).map (value w.low cd e) = xs.map (value g cd e)
  | [], _ => rfl
  | i::xs,h => by
    simp only [allBelowB,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.map_cons,List.map_cons,List.map_cons,v.refines cd e i he h.1,refs v cd e he xs h.2]

theorem pop {g w ts xs cd e st} (v : Valid g w) (h : operands g w ts xs = true)
    (he : Bounded e) (hs : Stack w.low cd e ts st) :
    ∃ rest, st = xs.map (value g cd e) ++ rest ∧ Stack w.low cd e (drop xs.length ts) rest := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨rest,eq,_,ok⟩ := exactAll_sound v.low _ _ _ b hs
  rw [List.length_map] at ok
  exact ⟨rest,eq.trans (congrArg (· ++ rest) (refs v cd e he xs a)),ok⟩

def load (g : Nodes) (w : Witness) (code : List Nat) (s : CState) (q : Read) (j : Nat) :
    Option CState :=
  let r := w.atN j
  let ts := drop q.args.length s.tags
  if opcode code s.pc = some (q.op,s.pc+1) ∧ operands g w s.tags q.args = true ∧
      (bare w.low).node r = some (.wvar j) ∧ fresh w.low j r ts = true then
    some ⟨s.pc+1,.is r :: ts,[]⟩
  else none

abbrev Tail := Kernel.Env → Own → Run

/-- From state `s` the code does what `k` says, in every environment that
    `z` admits. -/
def Resume (g : Nodes) (code : List Nat) (cd : TxCall) (ex : Extra) (s : CState)
    (z : Kernel.Env → Prop) (k : Tail) :=
  ∀ (e : Kernel.Env) own m, z e → Bounded e → At g cd e s m → From cd (ex.full code) ⟨m,own,ex.ret⟩ (k e own)

theorem Resume.mono {g code cd ex s k} {z z' : Kernel.Env → Prop} (h : ∀ e, z' e → z e)
    (r : Resume g code cd ex s z k) : Resume g code cd ex s z' k :=
  fun e own m hz => r e own m (h e hz)

theorem load_ok {z g w code cd ex s q j t k} (v : Valid g w)
    (h : load g w code s q j = some t)
    (next : Resume w.low code cd ex t (Reach [j] z) k) :
    Resume w.low code cd ex s z fun e own =>
      k (bindWord e j (q.get cd own ex (value g cd e))) own := by
  intro e own m hz he hm
  simp only [load,opcode_eq] at h
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨dec,args,node,fr⟩ := ok
  replace dec := ex.fetch dec
  obtain ⟨rest,eq,hs⟩ := pop v args he hm.2.1
  let a := q.get cd own ex (value g cd e)
  have ha : a < W := by
    cases q <;> first
      | exact Nat.mod_lt _ (by decide)
      | exact Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 2^160)) (by decide : 2^160 < W)
  have bound : Bounded (bindWord e j a) := by
    intro k
    simp only [bindWord,put]
    split <;> first | exact ha | exact he k
  refine onward (m' := ⟨⟨s.pc+1,a::rest,m.mem⟩,own,ex.ret⟩) ?_
    (next _ _ _ (reach_bind hz j a) bound ⟨rfl,⟨⟨?_,ha⟩,rebind fr a hs⟩,memOk_nil' _⟩)
  · simp only [step,hm.1,dec]
    obtain ⟨pc,st,mem⟩ := m
    simp only at eq
    subst st
    cases q <;> rfl
  · rw [Kernel.den_wvar _ _ _ _ _ (ctx_node v.low node)]
    simp [a,bindWord,put]

def storeOp (temp : Bool) : Tx.Op := if temp then .tstore else .sstore

def store (g : Nodes) (w : Witness) (code : List Nat) (s : CState) (temp : Bool) (x y : Nat) :
    Option CState :=
  if opcode code s.pc = some (storeOp temp,s.pc+1) ∧
      operands g w s.tags [x,y] = true then
    some ⟨s.pc+1,drop 2 s.tags,s.mem⟩
  else none

def update (temp : Bool) (s : Own) (x y : Nat) :=
  if temp then s.tstore x y else s.sstore x y

theorem store_ok {z g w code cd ex s temp x y t k} (v : Valid g w)
    (h : store g w code s temp x y = some t) (next : Resume w.low code cd ex t z k) :
    Resume w.low code cd ex s z fun e own =>
      if cd.static then .halts else k e (update temp own (value g cd e x) (value g cd e y)) := by
  intro e own m hz he hm
  simp only [store,opcode_eq] at h
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨dec,args⟩ := ok
  replace dec := ex.fetch dec
  obtain ⟨rest,eq,hs⟩ := pop v args he hm.2.1
  obtain ⟨pc,st,mem⟩ := m
  simp only at eq
  subst st
  have hpc : pc = s.pc := hm.1
  subst pc
  split
  · rename_i yes
    refine ⟨1,?_⟩
    cases temp <;> simp [storeOp] at dec <;> simp [segment,step,dec,execute,protect,yes]
  · rename_i no
    refine onward ?_ (next _ _ ⟨s.pc+1,rest,mem⟩ hz he ⟨rfl,hs,hm.2.2⟩)
    cases temp <;> simp [storeOp] at dec <;> simp [step,dec,execute,protect,no,update]

def record (g : Nodes) (w : Witness) (code : List Nat) (s : CState) (data topics : List Nat) :
    Option CState :=
  match s.tags with
  | .lit off :: .lit len :: ts =>
    if opcode code s.pc = some (.log topics.length,s.pc+1) ∧ operands g w ts topics = true ∧
        len = 32 * data.length ∧ allBelowB g.length data = true ∧
        checkOuts P (bare w.low) s.mem off (data.map w.atN) = true then
      some ⟨s.pc+1,drop topics.length ts,s.mem⟩
    else none
  | _ => none

private theorem splitTopics (topics rest : List Nat) :
    splitN topics.length (topics ++ rest) = some (topics,rest) := by
  induction topics with
  | nil => rfl
  | cons x xs ih => simp only [List.length_cons,List.cons_append,splitN,ih]

theorem record_ok {z g w code cd ex s data topics t k} (v : Valid g w)
    (h : record g w code s data topics = some t) (next : Resume w.low code cd ex t z k) :
    Resume w.low code cd ex s z fun e own =>
      if cd.static then .halts else
        k e (own.emit ⟨topics.map (value g cd e),wordsBytes (data.map (value g cd e))⟩) := by
  intro e own m hz he hm
  simp only [record,opcode_eq] at h
  split at h <;> try contradiction
  rename_i off len ts tags
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨dec,args,rfl,lt,outs⟩ := ok
  replace dec := ex.fetch dec
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨a,as,eq,ha,hs⟩ := rel_cons stack
  obtain ⟨b,bs,rfl,hb,hs2⟩ := rel_cons hs
  change a = off at ha
  change b = 32 * data.length at hb
  subst a b
  obtain ⟨r,rfl,tail⟩ := pop v args he hs2
  have split := splitTopics (topics.map (value g cd e)) r
  rw [List.length_map] at split
  have mem := checkOuts_sound v.low hm.2.2 _ _ outs
  rw [List.length_map,refs v cd e he data lt] at mem
  split
  · rename_i yes
    refine ⟨1,?_⟩
    simp [segment,step,hm.1,dec,execute,eq,split,protect,yes]
  · rename_i no
    refine onward ?_ (next _ _ ⟨s.pc+1,r,m.mem⟩ hz he ⟨rfl,tail,hm.2.2⟩)
    simp [step,hm.1,dec,execute,eq,split,protect,no,bytesAt_words,mem]

end Tarn.Tx.DAG
