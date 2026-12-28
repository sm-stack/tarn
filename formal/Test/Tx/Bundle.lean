/- Tarn.Tx.Bundle by example: a router of 36 bytes that sends every call on to
   a facet at 0x3000, first beside revm and then as theorems.

   1. The lines of evmrun/tests/machine/delegated.txt, which revm runs too.
   2. Behind the router a facet that stores, logs and calls does what its
      source says of the router's account.
   3. In a static frame a halt and a revert with no data stay apart, and
      without the byte before the data they do not.
   4. What is not closed: another gas operand, an address without known code,
      a precompile. And what has no closed tree. -/
import Tarn.Tx.Facet

namespace Tarn.Tx.BundleTest
open EVM (From Enters RunsBundle Boundary segment start)

/-- CALLDATACOPY of all, DELEGATECALL of 0x3000 with this gas operand, and
    then the data returned, or reverted with but for its first byte. -/
def routerWith (gas : List Nat) (addr : Nat) : List Nat :=
  [0x36,0x5f,0x5f,0x37, 0x5f,0x5f,0x36,0x5f,0x61,addr / 256,addr % 256] ++ gas ++ [0xf4,0x60,0x1c,0x57,
   0x60,1,0x3d,0x03,0x80,0x60,1,0x5f,0x3e,0x5f,0xfd,
   0x5b,0x3d,0x5f,0x5f,0x3e,0x3d,0x5f,0xf3]
def router : List Nat := routerWith [0x5f,0x19] 0x3000

/-! ### 1. The lines that revm runs -/

namespace Revm

def digit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
def hex (s : String) : List Nat :=
  let rec go : List Char → List Nat
    | a :: b :: rest => (16 * digit a + digit b) :: go rest
    | _ => []
  go s.toList

def rows (text : String) : List (List String) :=
  ((text.splitOn "\n").filter fun l => l ≠ "" && !l.startsWith "#").map (·.splitOn " ")

def block : BlockCtx := ⟨0,0,1,0,0,0,0,0xabc,0,0,fun _ => 0,fun _ => 0,0⟩
/-- 0x4000 returns its CALLER. A call that is not static brings 7 wei. -/
def call (static : Bool) (facet : List Nat) : TxCall where
  data := fun i => if static then 0 else [1,2,3].getD i 0
  size := if static then 0 else 3
  value := if static then 0 else 7
  chain := { hash := fun _ => 0, precompile := fun _ _ => none, codeAt := fun a =>
    if a = 0x3000 then facet else if a = 0x4000 then hex "335f5260205ff3" else [] }
  caller := if static then 0x1000 else 0xabc
  static := static
  self := 0x2000
  blockCtx := block

/-- Hands the call on as `router` does, and returns its own slot 0 after it. -/
def reader : List Nat := hex "5f5f365f6130005f19f46010575f5ffd5b5f545f5260205ff3"

def reply (own : Own) : Run → Option Reply
  | .pure ws s => some (.ok (ws.flatMap wordBytes) s.store (s.logs.drop own.logs.length))
  | .raw d s => some (.ok d s.store (s.logs.drop own.logs.length))
  | .reverts d => some (.failed d)
  | .halts => some (.failed [])
  | _ => none

/-- How a frame ends, computed as `Enters` has it. A CALL is a question, and
    here the code at its address answers it. -/
def drive : Nat → TxCall → List Nat → EVM.State → Option Run
  | 0, _, _, _ => none
  | n+1, cd, code, m => match segment cd code 100 m with
    | some (.done r) => some r
    | some (.ask (.delegate a g i) s k) =>
      if g ≠ W-1 ∨ cd.chain.codeAt a = [] then none else
      ((drive n (cd.delegated i) (cd.chain.codeAt a) (start s)).bind (reply s)).bind fun r => drive n cd code (k r)
    | some (.ask (.call a v _ i) s k) =>
      let child := { cd.delegated i with caller := cd.self, self := a, value := v }
      match (drive n child (cd.chain.codeAt a) (start EVM.blank)).bind (reply EVM.blank) with
      | some (.ok d _ _) => drive n cd code (k (.ok d s.store []))
      | _ => none
    | _ => none

/-- The ending, its bytes, and the topics and data of its logs. -/
def seen (cd : TxCall) (code : List Nat) : Option (String × List Nat × List (List Nat × List Nat)) :=
  let logs (s : Own) := s.logs.map fun l => (l.topics,l.data)
  match drive 9 cd code (start ⟨⟨fun _ => 0,fun _ => 0,cd.value⟩,[]⟩) with
  | some (.pure ws s) => some ("return",ws.flatMap wordBytes,logs s)
  | some (.raw d s) => some ("return",d,logs s)
  | some (.reverts d) => some ("revert",d,[])
  | some .halts => some ("halt",[],[])
  | _ => none

def field (s : String) : List Nat := if s == "-" then [] else hex s
/-- A log of one topic, which the router's account emits. -/
def log (s : String) : List (List Nat × List Nat) := match s.splitOn "/" with
  | ["2000",topic,data] => [([beNat (hex topic) 0],hex data)]
  | _ => []

def lines : List (List String) := rows (include_str "../../../evmrun/tests/machine/delegated.txt")

#guard lines.length = 23
#guard lines.all fun
  | [_,frame,facet,ending,bytes,logged] =>
    seen (call (frame == "static") (hex facet)) (if frame == "reads" then reader else router) ==
      some (ending,field bytes,log logged)
  | _ => false

end Revm

/-! ### 2. The facet's source behind the router -/

/-- What RETURNDATACOPY leaves, read again. -/
private theorem copied (mem : Nat → Nat) (d : List Nat) (off n : Nat) (h : off+n ≤ d.length) :
    bytesAt (EVM.write mem 0 n (EVM.bytesFrom d off)) 0 n = ((d.drop off).take n).map (· % 256) := by
  rw [List.map_take,List.map_drop]
  refine Kernel.bytesAt_cut _ _ n 0 off (by rw [List.length_map]; exact h) fun j hj => ?_
  simp only [EVM.write,EVM.bytesFrom,Nat.zero_add]
  rw [ite_eq_left ⟨Nat.zero_le _,hj⟩,Nat.sub_zero,Nat.mod_mod,List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD,List.getElem?_map]
  cases d[off+j]? <;> rfl

private theorem hears_failed (cd : TxCall) (mem : Nat → Nat) (s : Own) (d : List Nat) :
    From cd router ⟨14,[0],mem,s,d⟩ (unmarked d) := by
  let n := wsub (d.length % W) 1
  have copy : EVM.step cd router ⟨25,[0,1,n,n],mem,s,d⟩ =
      if 1+n ≤ d.length then .next ⟨26,[n],EVM.write mem 0 n (EVM.bytesFrom d 1),s,d⟩ else .exit (.done .halts) := rfl
  refine onward rfl <| onward rfl <| onward rfl <| onward rfl <| onward rfl <| onward rfl <| onward rfl <|
    onward rfl (m' := ⟨25,[0,1,n,n],mem,s,d⟩) ?_
  show From _ _ _ (if 1+n ≤ d.length then _ else _)
  split
  · rename_i fits
    rw [ite_eq_left fits] at copy
    refine onward copy ?_
    rw [← copied mem d 1 n fits]
    exact ⟨2,rfl⟩
  · rename_i past
    rw [ite_eq_right past] at copy
    exact ⟨1,by rw [segment,copy]⟩

private theorem hears_ok (cd : TxCall) (mem : Nat → Nat) (s : Own) (d : List Nat) :
    From cd router ⟨14,[1],mem,s,d⟩ (output (replyBytes d) s) := by
  have fits : 0 + d.length % W ≤ d.length := by rw [Nat.zero_add]; exact Nat.mod_le _ _
  have copy : EVM.step cd router ⟨32,[0,0,d.length % W],mem,s,d⟩ =
      if 0+d.length % W ≤ d.length then .next ⟨33,[],EVM.write mem 0 (d.length % W) (EVM.bytesFrom d 0),s,d⟩
      else .exit (.done .halts) := rfl
  rw [ite_eq_left fits] at copy
  refine onward rfl <| onward (m' := ⟨28,[],mem,s,d⟩) rfl <| onward rfl <| onward rfl <| onward rfl <| onward rfl <|
    onward copy <| onward rfl <| onward rfl (m' := ⟨35,[0,d.length % W],_,s,d⟩) ?_
  have bytes := copied mem d 0 _ fits
  rw [List.drop_zero] at bytes
  rw [replyBytes,← bytes,output_mem]
  have ret : EVM.step cd router ⟨35,[0,d.length % W],EVM.write mem 0 (d.length % W) (EVM.bytesFrom d 0),s,d⟩ =
      if d.length % W % 32 = 0 then .exit (.done (.pure ((List.range (d.length % W / 32)).map fun i =>
        loadWord (EVM.write mem 0 (d.length % W) (EVM.bytesFrom d 0)) (0+32*i)) s))
      else .exit (.done (.raw (bytesAt (EVM.write mem 0 (d.length % W) (EVM.bytesFrom d 0)) 0 (d.length % W)) s)) := rfl
  split
  · rename_i whole
    rw [ite_eq_left whole] at ret
    exact ⟨1,by rw [segment,ret,EVM.readWords_eq]⟩
  · rename_i odd
    rw [ite_eq_right odd] at ret
    exact ⟨1,by rw [segment,ret]⟩

/-- The router's own tree, for every reply and every call that is real. -/
theorem router_runs {cd : TxCall} (real : cd.Padded) (pre : Own) :
    Runs cd pre router (.ask (.delegate 0x3000 (W-1) (bytesAt cd.data 0 cd.size)) pre (handed pre)) := by
  have whole : bytesAt cd.data 0 cd.size =
      bytesAt (EVM.write (fun _ => 0) 0 (cd.size % W) fun i => cd.data (0+i) % 256) 0 (cd.size % W) := by
    rw [Nat.mod_eq_of_lt real.1]
    refine Kernel.bytesAt_congr _ _ _ fun i hi => ?_
    simp only [EVM.write,Nat.zero_add]
    rw [ite_eq_left ⟨Nat.zero_le _,hi⟩,Nat.sub_zero,Nat.mod_mod]
  rw [whole]
  refine ⟨14,_,rfl,fun a => ?_⟩
  cases a with
  | failed d => exact hears_failed cd _ pre d
  | ok d st added => exact hears_ok cd _ (pre.afterCall st added) d

/-- Stores the caller, logs the value as a topic and calls the caller. If that
    fails it reverts with no data, else it returns its own address. -/
def facet : List Nat :=
  [0x33,0x5f,0x55, 0x34,0x5f,0x5f,0xa1, 0x5f,0x5f,0x5f,0x5f,0x5f,0x33,0x5f,0x19,0xf1, 0x60,0x1b,0x57,
   0x60,1,0x5f,0x53,0x60,1,0x5f,0xfd, 0x5b,0x30,0x5f,0x52,0x60,0x20,0x5f,0xf3]

def source (cd : TxCall) (s : Own) : Run :=
  if cd.static then .halts else
  let s := (s.sstore 0 cd.sender).emit ⟨[cd.value % W],[]⟩
  .ask (.call cd.sender 0 (W-1) []) s fun
    | .failed _ => .reverts []
    | .ok _ st added => .pure [cd.self % 2^160] (s.afterCall st added)

theorem facet_tree (cd : TxCall) (pre : Own) : Runs cd pre facet ((source cd pre).marked 1) := by
  let s := pre.sstore 0 cd.sender
  have write : EVM.step cd facet ⟨2,[0,cd.sender],fun _ => 0,pre,[]⟩ =
      if cd.static then .exit (.done .halts) else .next ⟨3,[],fun _ => 0,s,[]⟩ := rfl
  refine onward rfl (onward (m' := ⟨2,[0,cd.sender],fun _ => 0,pre,[]⟩) rfl ?_)
  unfold source
  cases static : cd.static with
  | true =>
    rw [static] at write
    exact ⟨1,by rw [segment,write]; rfl⟩
  | false =>
    rw [static] at write
    have log : EVM.step cd facet ⟨6,[0,0,cd.value % W],fun _ => 0,s,[]⟩ =
        if cd.static then .exit (.done .halts) else .next ⟨7,[],fun _ => 0,s.emit ⟨[cd.value % W],[]⟩,[]⟩ := rfl
    rw [static] at log
    refine onward write <| onward rfl <| onward rfl <| onward (m' := ⟨6,[0,0,cd.value % W],fun _ => 0,s,[]⟩) rfl <|
      onward log <| onward rfl <| onward rfl <| onward rfl <| onward rfl <| onward rfl <| onward rfl <| onward rfl <|
      onward (m' := ⟨15,[W-1,cd.sender,0,0,0,0,0],fun _ => 0,s.emit ⟨[cd.value % W],[]⟩,[]⟩) rfl ?_
    have near : ¬ 2^160 ≤ cd.sender := Nat.not_le.mpr (Nat.mod_lt _ (Nat.two_pow_pos 160))
    have paid : ¬ (cd.static = true ∧ 0 < 0) := fun h => absurd h.2 (Nat.lt_irrefl 0)
    refine ⟨1,_,by simp only [segment,EVM.step,show EVM.fetch facet 15 = some (.call,16) from rfl,EVM.execute,
      ite_eq_right near,ite_eq_right paid]; rfl,fun a => ?_⟩
    cases a with
    | failed d => exact ⟨8,rfl⟩
    | ok d st added =>
      have word := Kernel.loadWord_store_same (EVM.writeReply (fun _ => 0) 0 0 d) 0 (cd.self % 2^160)
      rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 160)) (by decide)),EVM.storeWord_eq] at word
      refine Eq.mp (congrArg (fun w => From cd facet _ (.pure [w] _)) word) ?_
      exact ⟨9,rfl⟩

/-- The router with its facet on the router's account: the storage, the log,
    the call, the caller, the value and the address are those of one frame. -/
theorem bundle_runs {cd : TxCall} (real : cd.Padded) (held : cd.chain.codeAt 0x3000 = facet) (pre : Own) :
    RunsBundle cd pre router (source cd pre) := by
  refine facet_runs real rfl held nofun (router_runs real pre) (facet_tree cd pre) ?_
  unfold source
  split
  · trivial
  · exact fun a => by cases a <;> trivial

/-! ### 3. A halt and a revert with no data -/

/-- What the router can do before code that ends: the question, or the one
    graft of that end. -/
theorem only {cd : TxCall} {pre : Own} {r out : Run} (real : cd.Padded) (h : RunsBundle cd pre router r)
    (ends : ∃ n, segment cd (cd.chain.codeAt 0x3000) n (start pre) = some (.done out)) :
    (∃ f, r = .ask (.delegate 0x3000 (W-1) (bytesAt cd.data 0 cd.size)) pre f) ∨ out.Graft pre (handed pre) r := by
  obtain ⟨_,ends⟩ := ends
  obtain ⟨_,k,e,next⟩ := router_runs real pre
  rcases h.asks e with ⟨f,h,_⟩ | ⟨_,_,_,callee,f,runs,after,_,graft⟩
  · exact .inl ⟨f,h⟩
  · rw [delegated_self real] at runs
    have same : f = handed pre := funext fun a => by
      have one := next a
      have h := after a
      revert one h
      generalize f a = x
      cases a <;> simp only [handed,unmarked,output] <;> split <;> exact fun ⟨_,one⟩ h => h.ends one
    rw [runs.ends ends,same] at graft
    exact .inr graft

/-- PUSH0 PUSH0 SSTORE STOP. -/
def writes : List Nat := [0x5f,0x5f,0x55,0x00]
/-- Reverts with no data, as a facet says it and as other code does. -/
def refuses : List Nat := [0x60,1,0x5f,0x53,0x60,1,0x5f,0xfd]
def bare : List Nat := [0x5f,0x5f,0xfd]

private theorem writes_halts {cd : TxCall} (static : cd.static = true) (pre : Own) :
    Runs cd pre writes .halts := by
  have write : EVM.step cd writes ⟨2,[0,0],fun _ => 0,pre,[]⟩ =
      if cd.static then .exit (.done .halts) else .next ⟨3,[],fun _ => 0,pre.sstore 0 0,[]⟩ := rfl
  rw [static] at write
  exact onward rfl (onward (m' := ⟨2,[0,0],fun _ => 0,pre,[]⟩) rfl ⟨1,by rw [segment,write]; rfl⟩)

theorem static_write_halts {cd : TxCall} (real : cd.Padded) (static : cd.static = true)
    (held : cd.chain.codeAt 0x3000 = writes) (pre : Own) : RunsBundle cd pre router .halts :=
  facet_runs (byte := 1) real rfl held nofun (router_runs real pre) (writes_halts static pre) trivial

theorem refusal_reverts {cd : TxCall} (real : cd.Padded) (held : cd.chain.codeAt 0x3000 = refuses) (pre : Own) :
    RunsBundle cd pre router (.reverts []) :=
  facet_runs (byte := 1) real rfl held nofun (router_runs real pre) ⟨7,rfl⟩ trivial

/-- Neither passes for the other, in a static frame or not. -/
theorem refusal_is_no_halt {cd : TxCall} (real : cd.Padded) (held : cd.chain.codeAt 0x3000 = refuses) (pre : Own) :
    ¬ RunsBundle cd pre router .halts := fun h => by
  rcases only (out := .reverts [1]) real h ⟨7,held ▸ rfl⟩ with ⟨_,h⟩ | h
  · cases h
  · exact nomatch h.trans (unmarked_cons (by decide) nofun)
theorem halt_is_no_refusal {cd : TxCall} (real : cd.Padded) (static : cd.static = true)
    (held : cd.chain.codeAt 0x3000 = writes) (pre : Own) : ¬ RunsBundle cd pre router (.reverts []) := fun h => by
  rcases only (out := .halts) real h (held ▸ writes_halts static pre) with ⟨_,h⟩ | h
  · cases h
  · exact nomatch h.trans unmarked_nil

/-- The mutant: a facet without the byte. Its revert comes out as a halt. -/
theorem bare_is_no_refusal {cd : TxCall} (real : cd.Padded) (held : cd.chain.codeAt 0x3000 = bare) (pre : Own) :
    ¬ RunsBundle cd pre router (.reverts []) := fun h => by
  rcases only (out := .reverts []) real h ⟨3,held ▸ rfl⟩ with ⟨_,h⟩ | h
  · cases h
  · exact nomatch h.trans unmarked_nil

/-! ### 4. What is not closed -/

/-- Other code at the address: the bundle does what that code does. -/
theorem other_code {cd : TxCall} (real : cd.Padded) (held : cd.chain.codeAt 0x3000 = [0x00]) (pre : Own) {r : Run}
    (h : RunsBundle cd pre router r) :
    (∃ f, r = .ask (.delegate 0x3000 (W-1) (bytesAt cd.data 0 cd.size)) pre f) ∨ r = .pure [] pre := by
  refine (only (out := .pure [] pre) real h ⟨1,held ▸ rfl⟩).imp_right fun h => h.trans ?_
  simp only [handed,List.flatMap_nil,List.drop_length]
  show RunWith.pure [] ⟨pre.store,pre.logs ++ []⟩ = _
  rw [List.append_nil]

/-- No code known there: a question. -/
theorem unknown_code {cd : TxCall} (held : cd.chain.codeAt 0x3000 = []) (pre : Own) {r : Run}
    (h : RunsBundle cd pre router r) : ∃ i f, r = .ask (.delegate 0x3000 (W-1) i) pre f := by
  rcases h.asks (n := 14) rfl with ⟨f,h,_⟩ | ⟨_,_,known,_⟩
  · exact ⟨_,f,h⟩
  · exact absurd held known

/-- Less gas than all: a question, whatever code is known. -/
theorem other_gas (cd : TxCall) (pre : Own) {r : Run} (h : RunsBundle cd pre (routerWith [0x60,7] 0x3000) r) :
    ∃ i f, r = .ask (.delegate 0x3000 7 i) pre f := by
  rcases h.asks (n := 13) rfl with ⟨f,h,_⟩ | ⟨gas,_⟩
  · exact ⟨_,f,h⟩
  · exact absurd gas (by decide)

/-- A precompile: a question, whatever `codeAt` says of its address. -/
theorem precompile (cd : TxCall) (pre : Own) {r : Run} (h : RunsBundle cd pre (routerWith [0x5f,0x19] 2) r) :
    ∃ i f, r = .ask (.delegate 2 (W-1) i) pre f := by
  rcases h.asks (n := 14) rfl with ⟨f,h,_⟩ | ⟨_,plain,_⟩
  · exact ⟨_,f,h⟩
  · exact nomatch plain

/-- CALLER SELFDESTRUCT: no closed tree. -/
theorem destroyed {cd : TxCall} (real : cd.Padded) (static : cd.static = false)
    (held : cd.chain.codeAt 0x3000 = [0x33,0xff]) (pre : Own) {r : Run} (h : RunsBundle cd pre router r) :
    ∃ f, r = .ask (.delegate 0x3000 (W-1) (bytesAt cd.data 0 cd.size)) pre f := by
  have end_ : EVM.step cd [0x33,0xff] ⟨1,[cd.sender],fun _ => 0,pre,[]⟩ =
      if cd.static then .exit (.done .halts) else .exit (.done (.destroys (cd.sender % 2^160) pre)) := by
    cases static : cd.static <;> simp only [EVM.step,show EVM.fetch [0x33,0xff] 1 = some (.selfdestruct,2) from rfl,EVM.execute,static] <;> rfl
  rw [static] at end_
  have run : Runs cd pre [0x33,0xff] (.destroys (cd.sender % 2^160) pre) :=
    onward (m' := ⟨1,[cd.sender],fun _ => 0,pre,[]⟩) rfl ⟨1,by rw [segment,end_]; rfl⟩
  exact (only real h (held ▸ run)).resolve_right id

/-- DELEGATECALL of the facet and STOP: the success flag is not read. -/
def ignores : List Nat := [0x5f,0x5f,0x5f,0x5f,0x61,0x30,0,0x5f,0x19,0xf4,0x00]

/-- A caller that stops well after a failed reply has no closed tree, whatever
    code the facet has: the facet may run out of gas, or not run at all. -/
theorem goes_on (cd : TxCall) (pre : Own) {r : Run} (h : RunsBundle cd pre ignores r) :
    ∃ i f, r = .ask (.delegate 0x3000 (W-1) i) pre f := by
  rcases h.asks (n := 8) rfl with ⟨f,h,_⟩ | ⟨_,_,_,_,f,_,after,fails,_⟩
  · exact ⟨_,f,h⟩
  · have went := (after (.failed [])).ends (n := 1) (out := .pure [] pre) rfl
    have fails := fails []
    rw [went] at fails
    exact fails.elim

/-- The mutant: before a facet whose own tree succeeds, the router stops well
    in the model. It would on the chain too if the facet had failed. -/
theorem ignored_success {cd : TxCall} (static : cd.static = false) (held : cd.chain.codeAt 0x3000 = writes)
    (pre : Own) : Runs cd pre (cd.chain.codeAt 0x3000) (.pure [] (pre.sstore 0 0)) ∧
      ¬ RunsBundle cd pre ignores (.pure [] (pre.sstore 0 0)) := by
  refine ⟨?_,fun h => by obtain ⟨_,_,h⟩ := goes_on cd pre h; cases h⟩
  rw [held]
  have write : EVM.step cd writes ⟨2,[0,0],fun _ => 0,pre,[]⟩ =
      if cd.static then .exit (.done .halts) else .next ⟨3,[],fun _ => 0,pre.sstore 0 0,[]⟩ := rfl
  rw [static] at write
  exact onward rfl (onward (m' := ⟨2,[0,0],fun _ => 0,pre,[]⟩) rfl (onward write ⟨1,rfl⟩))

/-! ### Axioms -/

/-- info: 'Tarn.Tx.facet_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms facet_runs
/-- info: 'Tarn.Tx.BundleTest.bundle_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms bundle_runs
/-- info: 'Tarn.Tx.BundleTest.static_write_halts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms static_write_halts
/-- info: 'Tarn.Tx.BundleTest.bare_is_no_refusal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms bare_is_no_refusal
/-- info: 'Tarn.Tx.BundleTest.goes_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms goes_on

end Tarn.Tx.BundleTest
