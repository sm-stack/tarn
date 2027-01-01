/- A returning procedure exchanges only its arguments and results.
   The return PC and the caller's other stack slots stay in this account. -/
import Tarn.Tx.Transfer
import Tarn.Tx.Link
import Tarn.Tx.Regions
import Tarn.Tx.Parts
import Tarn.Tx.ProcedureBuffer

namespace Tarn.Tx.Procedure
open EVM (From frame)
open PackedCall (path cons save pack before)

def request (copy : Bool) (cd : TxCall) (mem : Nat → Nat) (base : Nat) (args : List Nat) :=
  if copy then pack mem base args cd else save mem base args

def length (copy : Bool) (cd : TxCall) (args : List Nat) :=
  32 * args.length + if copy then cd.size else 0

def child (copy : Bool) (cd : TxCall) (addr : Nat) (mem : Nat → Nat) (base : Nat) (args : List Nat) :=
  EVM.callee cd addr (request copy cd mem base args) base (length copy cd args)

/-- Argument numbering in the child is independent of the caller's
    scratch base and of the optional trailing calldata. -/
theorem arguments {cd : TxCall} (copy : Bool) (addr base : Nat) (args : List Nat) (mem : Nat → Nat)
    (small : ∀ x ∈ args, x < W) (i : Nat) (lt : i < args.length) :
    loadWord (child copy cd addr mem base args).data (32*i) = args[i] := by
  refine Eq.trans ?_ (PackedCall.stack (cd := cd) addr base args mem small i lt)
  unfold loadWord
  congr 1
  apply Kernel.bytesAt_congr
  intro j hj
  cases copy <;>
    simp only [child,request,length,PackedCall.child,EVM.callee,pack,EVM.write,Bool.false_eq_true,
      ite_false,ite_true,Nat.add_zero,Nat.zero_add,Nat.add_assoc] <;>
    (repeat' split) <;> first | rfl | omega

theorem shifted_input {cd : TxCall} (addr base : Nat) (args : List Nat) (mem : Nat → Nat)
    (real : cd.Padded) (room : 32 * args.length + cd.size < W) (off : Nat) (small : off < W) :
    loadWord (child true cd addr mem base args).data (PackedCall.shifted (32*args.length) off) =
      loadWord cd.data off := by
  have data : ∀ i, i < cd.size → pack mem base args cd (base + (32 * args.length + i)) = cd.data i :=
    fun i hi => by rw [← Nat.add_assoc,PackedCall.payload real mem base args i hi]
  have h := PackedCall.at_word (mem := fun k => pack mem base args cd (base+k)) real room data small addr
  simpa only [child,EVM.callee,request,length,ite_true,Nat.zero_add] using h

def storeArgs (base : Nat) : Nat → List Instr
  | 0 => []
  | n+1 => .swap 1 :: .push base :: .mstore :: storeArgs (base+32) n

theorem storeArgs_ok {cd code own ret out} (args : List Nat) (mem : Nat → Nat)
    {base pc stop back : Nat} {st : List Nat}
    (h : path code pc (storeArgs base args.length) = some stop)
    (k : From cd code (frame ⟨stop,back::st,save mem base args⟩ own ret) out) :
    From cd code (frame ⟨pc,back::(args ++ st),mem⟩ own ret) out := by
  induction args generalizing base pc mem with
  | nil => cases h; exact k
  | cons x xs ih =>
    obtain ⟨a,w,h⟩ := cons h
    obtain ⟨b,p,h⟩ := cons h
    obtain ⟨_,s,h⟩ := cons h
    refine onward (m' := frame ⟨a,x::back::(xs ++ st),mem⟩ own ret) (step_next (i := .swap 1) w rfl) ?_
    refine onward (m' := frame ⟨b,base::x::back::(xs ++ st),mem⟩ own ret) (step_next (i := .push base) p rfl) ?_
    exact onward (step_next (i := .mstore) s rfl) (ih (storeWord mem base x) h k)

def answered (mem : Nat → Nat) (base : Nat) (ys : List Nat) :=
  EVM.writeReply mem base (32*ys.length) (wordsBytes ys)

theorem result {ys : List Nat} (mem : Nat → Nat) (base : Nat)
    (small : ∀ y ∈ ys, y < W) (i : Nat) (lt : i < ys.length) :
    loadWord (answered mem base ys) (base+32*i) = ys[i] := by
  have h := wordAt_words [] ys i lt
  rw [List.append_nil,Nat.mod_eq_of_lt (small _ (List.getElem_mem lt))] at h
  refine Eq.trans ?_ h
  unfold wordAt loadWord
  congr 1
  apply Kernel.bytesAt_congr
  intro j hj
  simp only [answered,EVM.writeReply,EVM.write,EVM.bytesFrom,wordsBytes_length,Nat.min_self,
    Nat.add_assoc,Nat.zero_add]
  have fits : base ≤ base + (32*i+j) ∧ base + (32*i+j) < base + 32*ys.length := ⟨Nat.le_add_right _ _,by omega⟩
  rw [ite_eq_left fits,Nat.add_sub_cancel_left,Nat.mod_mod]

theorem preserved (copy : Bool) (cd : TxCall) (mem : Nat → Nat) (base : Nat)
    (xs ys : List Nat) (k : Nat) (lt : k < base) :
    answered (request copy cd mem base xs) base ys k = mem k := by
  unfold answered EVM.writeReply EVM.write
  rw [ite_eq_right (by omega)]
  cases copy
  · exact before base xs mem k lt
  · simp only [request,ite_true,pack,EVM.write]
    rw [ite_eq_right (by omega),before _ _ _ _ lt]

/-- Restore the last result first. Each load leaves the return PC on top. -/
def restore (code : List Nat) (pc base : Nat) : Nat → Option Nat
  | 0 => some pc
  | n+1 => do
    let here ← restore code pc (base+32) n
    path code here [.push base,.mload,.swap 1]

theorem restore_ok {cd code own ret out} (ys : List Nat) (mem : Nat → Nat)
    {base pc stop back : Nat} {st : List Nat}
    (slots : ∀ i, (lt : i < ys.length) → loadWord mem (base+32*i) = ys[i])
    (h : restore code pc base ys.length = some stop)
    (k : From cd code (frame ⟨stop,back::(ys ++ st),mem⟩ own ret) out) :
    From cd code (frame ⟨pc,back::st,mem⟩ own ret) out := by
  induction ys generalizing base stop with
  | nil => cases h; exact k
  | cons y ys ih =>
    obtain ⟨mid,r,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a,p,h⟩ := cons h
    obtain ⟨b,l,h⟩ := cons h
    obtain ⟨_,w,h⟩ := cons h
    cases h
    refine ih (base := base+32) (fun i lt => ?_) r ?_
    · rw [show base+32+32*i = base+32*(i+1) by omega]
      exact slots (i+1) (Nat.succ_lt_succ lt)
    have first : loadWord mem base = y := by
      simpa using slots 0 (Nat.zero_lt_succ _)
    refine onward (m' := frame ⟨a,base::back::(ys ++ st),mem⟩ own ret) (step_next (i := .push base) p rfl) ?_
    refine onward (m' := frame ⟨b,y::back::(ys ++ st),mem⟩ own ret) (step_next (i := .mload) l (by simp [execI,first])) ?_
    exact onward (step_next (i := .swap 1) w rfl) k

/-- Require the failure relay as well as the successful return. -/
def status (code : List Nat) (pc dest : Nat) : Bool :=
  decide (EVM.fetch code pc = some (.push dest,pc+3)) &&
  decide (EVM.fetch code (pc+3) = some (.jumpi,pc+4)) &&
  DAG.relays code (DAG.cut (pc+4) []) false &&
  EVM.isDest code dest &&
  decide (EVM.fetch code dest = some (.jumpdest,dest+1))

private theorem resumeSuccess {cd : TxCall} {code : List Nat} {after dest : Nat}
    {st ret : List Nat} {m own out}
    (ok : status code after dest = true)
    (k : From cd code (frame ⟨dest+1,st,m⟩ own ret) out) :
    From cd code (frame ⟨after,1::st,m⟩ own ret) out := by
  simp only [status,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨p,j⟩,_⟩,valid⟩,d⟩ := ok
  refine onward (m' := frame ⟨after+3,dest::1::st,m⟩ own ret) (step_next (i := .push dest) p rfl) ?_
  refine onward (m' := frame ⟨dest,st,m⟩ own ret) ?_ ?_
  · simp [EVM.step,frame,j,EVM.execute,valid]
  exact onward (step_next (i := .jumpdest) d rfl) k

/-- A successful satellite must provide the advertised words, not an
    arbitrary nonempty reply. The continuation gets its original stack
    underneath exactly those values, with all memory below base unchanged. -/
theorem invoke {cd : TxCall} {code target : List Nat} {base addr pc after dest stop jump back : Nat}
    {copy : Bool} {mem : Nat → Nat} {xs ys st ret : List Nat} {own out}
    (call : EVM.fetch code pc = some (.staticcall,after))
    (small : addr < 2^160) (plain : Precompile.ofAddr addr = none)
    (pin : cd.chain.codeAt addr = target) (known : target ≠ [])
    (independent : EVM.Satellite.independent target 0 = true)
    (runs : Runs (child copy cd addr mem base xs) EVM.blank target (.pure ys EVM.blank))
    (words : ∀ y ∈ ys, y < W) (ok : status code after dest = true)
    (loads : restore code (dest+1) base ys.length = some stop)
    (exit : EVM.fetch code stop = some (.jump,jump)) (to_ : EVM.isDest code back = true)
    (k : From cd code (frame ⟨back,ys ++ st,answered (request copy cd mem base xs) base ys⟩ own
      (wordsBytes ys)) out) :
    From cd code (frame ⟨pc,(W-1)::addr::base::length copy cd xs::base::(32*ys.length)::back::st,
      request copy cd mem base xs⟩ own ret) out := by
  refine step_satellite (a := (true,wordsBytes ys)) call small plain pin known independent runs ?_ ?_
  · simp only [EVM.answer,Kernel.flatMap_wordBytes]
  refine resumeSuccess ok ?_
  let m := answered (request copy cd mem base xs) base ys
  refine restore_ok ys m (result _ _ words) loads (onward ?_ k)
  simp only [EVM.step,frame,exit,EVM.execute,to_,ite_true,m]

private theorem outputSlots (ys : List Nat) (mem : Nat → Nat) (base : Nat)
    (words : ∀ y ∈ ys, y < W) :
    readWords (save mem base ys) base ys.length = ys := by
  induction ys generalizing mem base with
  | nil => rfl
  | cons y ys ih =>
    rw [save,List.length_cons,readWords,ih _ _ (fun a ha => words a (List.mem_cons_of_mem _ ha))]
    congr 1
    refine Eq.trans (Kernel.loadWord_congr (g := storeWord mem base y) ?_) ?_
    · exact fun i hi => before _ _ _ _ (by omega)
    · rw [Kernel.loadWord_store_same,Nat.mod_eq_of_lt (words y List.mem_cons_self)]

/-- The child returns the result stack in the same order the parent
    restores. The body may leave any memory behind. -/
def epilogue (code : List Nat) (back n : Nat) : Bool :=
  EVM.isDest code back && (do
    let pc ← path code back [.jumpdest]
    let stop ← path code pc (PackedCall.stores 0 n)
    path code stop [.push (32*n),.push 0,.ret]).isSome

theorem epilogue_ok {cd : TxCall} {code : List Nat} {back : Nat} {own : Own} {ret : List Nat}
    (ys : List Nat) (words : ∀ y ∈ ys, y < W)
    (ok : epilogue code back ys.length = true) (mem : Nat → Nat) :
    From cd code (frame ⟨back,ys,mem⟩ own ret) (.pure ys own) := by
  obtain ⟨_,ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨last,h⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨pc,d,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨stop,s,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,j,d⟩ := cons d
  cases d
  obtain ⟨a,p,h⟩ := cons h
  obtain ⟨b,q,h⟩ := cons h
  obtain ⟨_,r,h⟩ := cons h
  let m := save mem 0 ys
  refine onward (step_next (i := .jumpdest) j rfl) (PackedCall.stores_ok ys mem s ?_)
  refine onward (m' := frame ⟨a,[32*ys.length],m⟩ own ret) (step_next (i := .push _) p rfl) ?_
  refine onward (m' := frame ⟨b,[0,32*ys.length],m⟩ own ret) (step_next (i := .push _) q rfl) ?_
  refine ⟨1,step_done (i := .ret) (out := .returns ys) r ?_⟩
  simp only [execI,m]
  rw [Nat.mul_mod_right,ite_eq_left rfl,Nat.mul_div_cancel_left _ (by decide : 0 < 32),outputSlots _ _ _ words]

/-- The relocated body starts at its own destination. Its continuation
    is a local PC even when the original caller has other live words. -/
def prologue (code : List Nat) (arity back : Nat) : Option Nat := do
  let pc ← path code 0 (PackedCall.loads 0 arity)
  path code pc [.push back]

private theorem enter_ok {cd : TxCall} {code : List Nat} {copy : Bool} {addr base start back : Nat}
    {mem : Nat → Nat} {xs : List Nat} {out : Run}
    (small : ∀ x ∈ xs, x < W) (enter : prologue code xs.length back = some start)
    (body : From (child copy cd addr mem base xs) code
      (frame ⟨start,back::xs,fun _ => 0⟩ EVM.blank []) out) :
    Runs (child copy cd addr mem base xs) EVM.blank code out := by
  obtain ⟨pc,l,h⟩ := Option.bind_eq_some_iff.mp enter
  obtain ⟨_,p,h⟩ := cons h
  cases h
  refine PackedCall.loads_ok xs (fun _ => 0) (fun i hi => ?_) l ?_
  · rw [Nat.zero_add]
    exact arguments copy addr base xs mem small i hi
  refine onward (step_next (i := .push back) p rfl) body

theorem satellite {cd : TxCall} {code : List Nat} {copy : Bool} {addr base start back : Nat}
    {mem : Nat → Nat} {xs ys : List Nat}
    (small : ∀ x ∈ xs, x < W) (words : ∀ y ∈ ys, y < W)
    (enter : prologue code xs.length back = some start)
    (exit : epilogue code back ys.length = true)
    (body : EVM.isDest code back = true →
      (∀ m, From (child copy cd addr mem base xs) code
        (frame ⟨back,ys,m⟩ EVM.blank []) (.pure ys EVM.blank)) →
      From (child copy cd addr mem base xs) code
        (frame ⟨start,back::xs,fun _ => 0⟩ EVM.blank []) (.pure ys EVM.blank)) :
    Runs (child copy cd addr mem base xs) EVM.blank code (.pure ys EVM.blank) := by
  refine enter_ok small enter ?_
  exact body (Bool.and_eq_true_iff.mp exit).1 (epilogue_ok ys words exit)

/-- The input window already holds the parameters. Append the
    original calldata only if the child needs it. -/
def payload (copy : Bool) (cd : TxCall) (mem : Nat → Nat) (base n : Nat) :=
  if copy then EVM.write mem (base+n) cd.size (fun i => cd.data i % 256) else mem

/-- The saved suffix is byte exact. No alignment or zero padding
    assumption is needed, including for the final partial word. -/
def Cached (cd : TxCall) (start : Nat) (mem : Nat → Nat) :=
  ∀ i, start ≤ i → i < start + cd.size → mem i = cd.data (i-start) % 256

private theorem save_tail (base : Nat) (xs : List Nat) (mem : Nat → Nat) (i : Nat)
    (h : base + 32*xs.length ≤ i) : save mem base xs i = mem i := by
  induction xs generalizing base mem with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at h
    rw [save,ih _ _ (by omega),Kernel.storeWord_out _ _ _ (.inr (by omega))]

def send (code : List Nat) (pc base n results addr : Nat) (copy : Bool) (reuse := false) : Option Nat := do
  let pc ← path code pc (if copy && !reuse then [.cdsize,.push 0,.push (base+n),.cdcopy] else [])
  let pc ← path code pc [.push (32*results),.push base,.push n]
  let pc ← path code pc (if copy then [.cdsize,.add] else [])
  path code pc [.push base,.push addr,.push 0,.not]

theorem send_ok {cd : TxCall} {code own ret out mem} {pc stop base addr n results : Nat}
    {copy reuse : Bool} {r : List Nat}
    (room : n + (if copy then cd.size else 0) < W)
    (saved : reuse = true → Cached cd (base+n) mem)
    (h : send code pc base n results addr copy reuse = some stop)
    (k : From cd code (frame ⟨stop,(W-1)::addr::base::(n + if copy then cd.size else 0)::base::(32*results)::r,
      payload copy cd mem base n⟩ own ret) out) :
    From cd code (frame ⟨pc,r,mem⟩ own ret) out := by
  obtain ⟨begin_,c,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨finishArgs,args,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨last,t,h⟩ := Option.bind_eq_some_iff.mp h
  let m := payload copy cd mem base n
  let l := n + if copy then cd.size else 0
  let kept := base :: (32*results) :: r
  have finish : From cd code (frame ⟨last,l::kept,m⟩ own ret) out := by
    obtain ⟨a,p,h⟩ := cons h
    obtain ⟨b,q,h⟩ := cons h
    obtain ⟨e,u,h⟩ := cons h
    obtain ⟨_,w,h⟩ := cons h
    cases h
    refine onward (m' := frame ⟨a,base::l::kept,m⟩ own ret) (step_next (i := .push _) p rfl) ?_
    refine onward (m' := frame ⟨b,addr::base::l::kept,m⟩ own ret) (step_next (i := .push _) q rfl) ?_
    refine onward (m' := frame ⟨e,0::addr::base::l::kept,m⟩ own ret) (step_next (i := .push _) u rfl) ?_
    exact onward (step_next (i := .not) w rfl) k
  have pushes : From cd code (frame ⟨begin_,r,m⟩ own ret) out := by
    obtain ⟨a,p,args⟩ := cons args
    obtain ⟨b,q,args⟩ := cons args
    obtain ⟨f,u,args⟩ := cons args
    cases args
    refine onward (m' := frame ⟨a,(32*results)::r,m⟩ own ret) (step_next (i := .push _) p rfl) ?_
    refine onward (m' := frame ⟨b,kept,m⟩ own ret) (step_next (i := .push _) q rfl) ?_
    refine onward (m' := frame ⟨finishArgs,n::kept,m⟩ own ret) (step_next (i := .push _) u rfl) ?_
    cases copy
    · cases t; exact finish
    obtain ⟨a,p,t⟩ := cons t
    obtain ⟨_,q,t⟩ := cons t
    cases t
    change n + cd.size < W at room
    refine onward (m' := frame ⟨a,cd.size::n::kept,m⟩ own ret)
      (step_next (i := .cdsize) p (by simp only [execI,Nat.mod_eq_of_lt (by omega : cd.size < W)])) ?_
    refine onward (step_next (i := .add) q ?_) finish
    simp only [execI,Nat.add_comm cd.size n,Nat.mod_eq_of_lt room]
    rfl
  cases copy
  · cases c; exact pushes
  cases reuse
  case true =>
    cases c
    have eq : m = mem := by
      funext i
      simp only [m,payload,ite_true,EVM.write]
      split
      · rename_i h
        exact (saved rfl i h.1 h.2).symm
      · rfl
    rw [eq] at pushes
    exact pushes
  obtain ⟨a,p,c⟩ := cons c
  obtain ⟨b,q,c⟩ := cons c
  obtain ⟨f,u,c⟩ := cons c
  obtain ⟨_,w,c⟩ := cons c
  cases c
  change n + cd.size < W at room
  refine onward (m' := frame ⟨a,cd.size::r,mem⟩ own ret)
    (step_next (i := .cdsize) p (by simp only [execI,Nat.mod_eq_of_lt (by omega : cd.size < W)])) ?_
  refine onward (m' := frame ⟨b,0::cd.size::r,mem⟩ own ret) (step_next (i := .push _) q rfl) ?_
  refine onward (m' := frame ⟨f,(base+n)::0::cd.size::r,mem⟩ own ret) (step_next (i := .push _) u rfl) ?_
  refine onward (step_next (i := .cdcopy) w ?_) pushes
  simp only [execI,m,payload,ite_true]
  congr 2
  funext i
  simp only [copyData,EVM.write,Nat.zero_add]

def prepare (code : List Nat) (pc base argc results addr : Nat) (copy : Bool) : Option Nat := do
  let pc ← path code pc [.jumpdest]
  let pc ← path code pc (storeArgs base argc)
  send code pc base (32*argc) results addr copy

theorem prepare_ok {cd : TxCall} {code own ret out mem} {pc stop base addr back results : Nat}
    {copy : Bool} {xs st : List Nat}
    (room : length copy cd xs < W)
    (h : prepare code pc base xs.length results addr copy = some stop)
    (k : From cd code (frame ⟨stop,(W-1)::addr::base::length copy cd xs::base::(32*results)::back::st,
      request copy cd mem base xs⟩ own ret) out) :
    From cd code (frame ⟨pc,back::(xs ++ st),mem⟩ own ret) out := by
  obtain ⟨_,d,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,j,d⟩ := cons d
  cases d
  obtain ⟨_,s,h⟩ := Option.bind_eq_some_iff.mp h
  refine onward (step_next (i := .jumpdest) j rfl) (storeArgs_ok xs mem s ?_)
  exact send_ok room (by nofun) h (by cases copy <;> exact k)

/-- Check one returning call boundary on both deployed accounts. The
    return PC on the parent's stack is independent of the child's PC. -/
def crossing (code target : List Nat) (pc base argc results addr start done_ : Nat) (copy : Bool) : Bool :=
  decide (addr < 2^160 ∧ Precompile.ofAddr addr = none ∧ target ≠ []) &&
    EVM.Satellite.independent target 0 &&
    decide (prologue target argc done_ = some start) && epilogue target done_ results &&
    (prepare code pc base argc results addr copy).any fun site =>
      (DAG.opcode code site).any fun (op,after) =>
        decide (op = .staticcall) && status code after (after+11) &&
        (restore code (after+12) base results).any fun stop =>
          (DAG.opcode code stop).any fun (last,_) => decide (last = .jump)

theorem crossing_ok {cd : TxCall} {code target : List Nat} {copy : Bool}
    {pc base addr start done_ back : Nat} {xs ys st ret : List Nat} {mem own out}
    (ok : crossing code target pc base xs.length ys.length addr start done_ copy = true)
    (pin : cd.chain.codeAt addr = target) (room : length copy cd xs < W)
    (small : ∀ x ∈ xs, x < W) (words : ∀ y ∈ ys, y < W) (to_ : EVM.isDest code back = true)
    (body : EVM.isDest target done_ = true →
      (∀ m, From (child copy cd addr mem base xs) target
        (frame ⟨done_,ys,m⟩ EVM.blank []) (.pure ys EVM.blank)) →
      From (child copy cd addr mem base xs) target
        (frame ⟨start,done_::xs,fun _ => 0⟩ EVM.blank []) (.pure ys EVM.blank))
    (k : From cd code (frame ⟨back,ys ++ st,answered (request copy cd mem base xs) base ys⟩ own
      (wordsBytes ys)) out) :
    From cd code (frame ⟨pc,back::(xs ++ st),mem⟩ own ret) out := by
  simp only [crossing,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true,DAG.opcode_eq] at ok
  obtain ⟨⟨⟨⟨⟨lt,plain,known⟩,safe⟩,enter⟩,leave⟩,site,send,⟨op,after⟩,call,⟨⟨isCall,reply⟩,
    stop,loads,⟨last,jump⟩,exit,isJump⟩⟩ := ok
  change op = .staticcall at isCall
  change last = .jump at isJump
  subst op last
  exact prepare_ok room send (invoke call lt plain pin known safe
    (satellite small words enter leave body) words reply loads exit to_ k)

section Body
open Kernel DAG

/-- Local numbering allows one arithmetic body proof for every invocation.
    The wrapper's return PC must survive as the top word at the final jump. -/
def bodyCheck (x : DAG.Graph) (target : List Nat) (start back : Nat)
    (params outputs : List Nat) (span : DAG.Span) : Bool :=
  (advance x target ⟨start,.lit back :: params.map Tag.is,[]⟩ span).any fun t =>
    decide (t.tags = .lit back :: outputs.map Tag.is) &&
    decide (EVM.fetch target t.pc = some (.jump,t.pc+1))

private theorem resultStack {g : List Node} {cd : TxCall} {e : Env} {ys : List Nat}
    (ids : List Nat) (ok : Rel (TagOk P cd.toCall noLoops e g) (ids.map Tag.is) ys) :
    ys = ids.map (den P cd.toCall noLoops e g) := by
  induction ids generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons i ids ih =>
    cases ys with
    | nil => contradiction
    | cons y ys => rw [List.map_cons,ok.1.1,ih ok.2]

theorem bodyCheck_ok {x : DAG.Graph} {target : List Nat} {start back : Nat}
    {params outputs : List Nat} {span : DAG.Span} {cd : TxCall} {g : List Node} {e : Env}
    {xs : List Nat} {out : Run}
    (v : Graph.Valid g x) (h : bodyCheck x target start back params outputs span = true)
    (args : Rel (TagOk P cd.toCall noLoops e g) (params.map Tag.is) xs)
    (dest : EVM.isDest target back = true)
    (k : ∀ mem, From cd target
      (frame ⟨back,outputs.map (den P cd.toCall noLoops e g),mem⟩ EVM.blank []) out) :
    From cd target (frame ⟨start,back::xs,fun _ => 0⟩ EVM.blank []) out := by
  simp only [bodyCheck,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨t,step,tags,exit⟩ := h
  have go := advance_ok (m := ⟨start,back::xs,fun _ => 0⟩) (cd := cd) (e := e)
    (own := EVM.blank) (ret := []) (out := out) v step [] ⟨rfl,⟨rfl,args⟩,memOk_nil' _⟩
  rw [List.append_nil] at go
  apply go
  rintro ⟨pc,st,mem⟩ ⟨rfl',values,_⟩
  change pc = t.pc at rfl'
  subst pc
  rw [tags] at values
  obtain ⟨r,ys,eq,hr,ok⟩ := rel_cons values
  change st = r::ys at eq
  change r = back at hr
  rw [eq,hr,resultStack outputs ok]
  refine onward ?_ (k mem)
  simp [EVM.step,frame,exit,EVM.execute,dest]

/-- Arithmetic satellites are checked at their own entry and return
    destinations. The parent proves just the bindings at each site. -/
theorem checkedCall {cd : TxCall} {code target : List Nat} {copy : Bool}
    {pc base addr start done_ back : Nat} {xs ys st ret : List Nat} {mem own out}
    {x : DAG.Graph} {g : List Node} {e : Env} {params outputs : List Nat} {span : DAG.Span}
    (ok : crossing code target pc base xs.length ys.length addr start done_ copy = true)
    (pin : cd.chain.codeAt addr = target) (room : length copy cd xs < W)
    (small : ∀ x ∈ xs, x < W) (words : ∀ y ∈ ys, y < W) (to_ : EVM.isDest code back = true)
    (v : Graph.Valid g x) (h : bodyCheck x target start done_ params outputs span = true)
    (args : Rel (TagOk P (child copy cd addr mem base xs).toCall noLoops e g) (params.map Tag.is) xs)
    (results : outputs.map (den P (child copy cd addr mem base xs).toCall noLoops e g) = ys)
    (k : From cd code (frame ⟨back,ys ++ st,answered (request copy cd mem base xs) base ys⟩ own
      (wordsBytes ys)) out) :
    From cd code (frame ⟨pc,back::(xs ++ st),mem⟩ own ret) out := by
  refine crossing_ok ok pin room small words to_ (fun valid next => ?_) k
  exact bodyCheck_ok v h args valid fun m => by rw [results]; exact next m

/-- The local graph preserves the arity prefix through tidying. -/
def parameters (g : Nodes) (arity : Nat) : Bool :=
  (List.range arity).all fun j => decide (nodeAt g j = some (.wvar j))

private theorem distinctSlots (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.range_succ,List.nodup_append]
    refine ⟨ih,by simp,fun i hi j hj => ?_⟩
    rw [List.mem_singleton.mp hj]
    exact Nat.ne_of_lt (List.mem_range.mp hi)

private theorem arguments_ok {g : Nodes} {xs : List Nat} (cd : Call)
    (inputs : parameters g xs.length = true) (small : ∀ x ∈ xs, x < W) :
    Rel (TagOk P cd noLoops (assign noEnv (List.range xs.length) xs) g)
      ((List.range xs.length).map Tag.is) xs := by
  let js := List.range xs.length
  have h := assigned noEnv js xs (distinctSlots _) List.length_range
  generalize he : assign noEnv js xs = e at h ⊢
  have fields : ∀ j ∈ js, nodeAt g j = some (.wvar j) :=
    fun j hj => of_decide_eq_true (List.all_eq_true.mp inputs j hj)
  change Rel (TagOk P cd noLoops e g) (js.map Tag.is) xs
  have len : js.length = xs.length := List.length_range
  clear inputs he
  generalize js = ids at h fields len ⊢
  induction ids generalizing xs with
  | nil =>
    cases xs with
    | nil => exact True.intro
    | cons => cases len
  | cons j ids ih =>
    cases xs with
    | nil => cases len
    | cons x xs =>
      refine ⟨⟨?_,small _ List.mem_cons_self⟩,ih (fun y hy => small y (List.mem_cons_of_mem _ hy))
        (fun p hp => h p (List.mem_cons_of_mem _ hp))
        (fun i hi => fields _ (List.mem_cons_of_mem _ hi)) (Nat.succ.inj len)⟩
      rw [den_wvar _ _ _ _ _ (fields _ List.mem_cons_self)]
      exact (h (j,x) List.mem_cons_self).symm

/-- Consume the Reader's procedure link directly. The caller supplies
    the argument bounds, without unfolding any operation in the body. -/
theorem linkedCall {cd : TxCall} {code target : List Nat} {copy : Bool}
    {pc base addr start done_ back : Nat} {xs ys st ret : List Nat} {mem own out}
    {x : DAG.Graph} {g : Nodes} {outputs : List Nat} {span : DAG.Span}
    (ok : crossing code target pc base xs.length ys.length addr start done_ copy = true)
    (pin : cd.chain.codeAt addr = target) (room : length copy cd xs < W)
    (small : ∀ x ∈ xs, x < W) (words : ∀ y ∈ ys, y < W) (to_ : EVM.isDest code back = true)
    (v : Graph.Valid g x) (inputs : parameters g xs.length = true)
    (h : bodyCheck x target start done_ (List.range xs.length) outputs span = true)
    (link : ∀ e s, (Program.mk g [⟨.finish outputs,.stop⟩]).enter xs e
        (child copy cd addr mem base xs) s = Run.returns ys s)
    (k : From cd code (frame ⟨back,ys ++ st,answered (request copy cd mem base xs) base ys⟩ own
      (wordsBytes ys)) out) :
    From cd code (frame ⟨pc,back::(xs ++ st),mem⟩ own ret) out := by
  refine checkedCall ok pin room small words to_ v h (arguments_ok _ inputs small) ?_ k
  exact (RunWith.pure.inj (link noEnv EVM.blank)).1

/-- An ordered body may contain turns, joins and local buffers. Its
    return jump discharges the same stack interface as a straight span.
    The first local slots hold the arguments from the prologue. -/
def orderedBodyCheck (g : Nodes) (w : Witness) (l : Layout) (target : List Nat)
    (start back arity : Nat) (p : Flow) (outputs : List Nat) : Bool :=
  decide (l.image = 0 ∧ l.data.getD 0 = 0) && parameters w.low arity &&
    g.all wordy && allBelowB g.length outputs && p.hands true &&
    epilogue target back outputs.length &&
    checkIn none g w l target p [] (cut start (.lit back :: (List.range arity).map Tag.is))
      (some (cut back ((outputs.map w.atN).map Tag.is))) none

/-- Prove the local program once with the ordinary ordered checker.
    Every path reaching the return PC supplies the selected results from
    its final environment, including the last iteration of a loop. -/
theorem orderedBodyCheck_ok {g w l target start back p outputs} {cd : TxCall} {xs : List Nat}
    (v : Valid g w) (h : orderedBodyCheck g w l target start back xs.length p outputs = true)
    (small : ∀ x ∈ xs, x < W) :
    From cd target (frame ⟨start,back::xs,fun _ => 0⟩ EVM.blank [])
      ((Program.mk g [⟨p.splice (.finish outputs),.stop⟩]).enter xs noEnv cd EVM.blank) := by
  simp only [orderedBodyCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨image,data⟩,params⟩,words⟩,below⟩,hands⟩,exit⟩,checked⟩ := h
  let e := assign noEnv (List.range xs.length) xs
  let k : Tail := fun a s => .pure (outputs.map (value g cd a)) s
  have run := checkIn_ok (arms := none) v cd {} image.symm data (by intros; contradiction)
    p [] _ _ none (fun _ => True) k checked (fun _ _ => Low.nil)
  have claim : Resume w.low target cd {} (cut start (.lit back :: (List.range xs.length).map Tag.is))
      (fun _ => True) (p.run g cd {} k) := by
    apply run
    intro d t _ a own m hz ha hm
    have eq := Option.some.inj (show some (cut back ((outputs.map w.atN).map Tag.is)) = some t from hz.2)
    subst t
    have stack := resultStack _ hm.2.1
    change m.stack = (outputs.map w.atN).map (value w.low cd a) at stack
    rw [refs v cd a ha outputs below] at stack
    have pc : m.pc = back := hm.1
    have bounded : ∀ y ∈ outputs.map (value g cd a), y < W := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
      exact value_lt words ha cd i
    rw [Extra.full_ret]
    cases m
    simp only at stack pc
    subst_vars
    exact epilogue_ok _ bounded (by simpa only [List.length_map] using exit) _
  have bounded : Bounded e := assign_lt _ _ (fun _ => (by decide : 0 < W)) small
  have go := claim e EVM.blank ⟨start,back::xs,fun _ => 0⟩ trivial bounded
    ⟨rfl,⟨rfl,arguments_ok _ params small⟩,memOk_nil' _⟩
  rw [Extra.full_ret] at go
  change From cd target _ ((p.splice (.finish outputs)).eval (value g cd) cd {}
    (fun _ _ => .halts) e EVM.blank)
  rw [splice_eval _ _ (.finish outputs) _ p _ hands]
  exact go

/-- A rejected guard bypasses the success continuation. The bytes are
    the full child reply even when the output window is shorter. -/
def resume (failure : Option (List Nat)) (success : Run) : Run :=
  match failure with
  | none => success
  | some data => .reverts data

private theorem relayFailure {cd : TxCall} {code : List Nat} {own : Own} {pc dest : Nat}
    {d : List Nat} (ok : status code pc dest = true) (short : d.length < W)
    (bytes : ∀ x ∈ d, x < 256) (st : List Nat) (m : Nat → Nat) :
    From cd code (frame ⟨pc,0::st,m⟩ own d) (.reverts d) := by
  simp only [status,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨p,j⟩,relay⟩,_⟩,_⟩ := ok
  refine onward (m' := frame ⟨pc+3,dest::0::st,m⟩ own d) (step_next (i := .push dest) p rfl) ?_
  refine onward (m' := frame ⟨pc+4,st,m⟩ own d) ?_ ?_
  · simp only [EVM.step,frame,j,EVM.execute,ite_true]
  have stack : Stack [] cd noEnv (st.map Tag.lit) st := by
    induction st with
    | nil => trivial
    | cons _ _ ih => exact ⟨rfl,ih⟩
  have run := relays_ok (cd := cd) (ex := ⟨d,[],[]⟩) (low := []) (z := fun _ => True)
    (s := cut (pc+4) (st.map Tag.lit)) (ok := false) relay
    noEnv own ⟨pc+4,st,m⟩ trivial (fun _ => Nat.zero_lt_succ _) ⟨rfl,stack,memOk_nil' _⟩
  rw [Extra.full_ret] at run
  change From _ _ _ (.reverts (replyBytes d)) at run
  rw [replyBytes_same short bytes] at run
  exact run

namespace ArrayCall

def callee (copy : Bool) (cd : TxCall) (mem : Nat → Nat) (base n addr : Nat) :=
  EVM.callee cd addr (payload copy cd mem base n) base (n + if copy then cd.size else 0)

/-- Only the live array, then the scalar arguments, precede any original input. -/
def input (copy : Bool) (cd : TxCall) (mem : Nat → Nat) (base n addr : Nat) (xs : List Nat) :=
  callee copy cd (save mem (base+n) xs) base (n+32*xs.length) addr

theorem argument {g cd base e mem} {stop : Stop}
    (held : Held g cd (.first base) stop e mem) (copy : Bool) (addr : Nat) (xs : List Nat) :
    bytesAt (input copy cd mem base (contents e).length addr xs).data 0 (contents e).length =
      contents e := by
  refine Eq.trans ?_ held.2.1
  apply Kernel.bytesAt_congr
  intro i hi
  cases copy <;> simp only [input,callee,payload,EVM.callee,EVM.write,Nat.zero_add,
    Bool.false_eq_true,ite_false,ite_true,Nat.add_zero] <;>
    rw [ite_eq_left (by omega)] <;> simp only [Nat.mod_mod]
  · rw [before _ _ _ _ (by omega)]; rfl
  rw [ite_eq_right (by omega),before _ _ _ _ (by omega)]; rfl

theorem slots {cd : TxCall} (copy : Bool) (addr base n : Nat) (xs : List Nat) (mem : Nat → Nat)
    (small : ∀ x ∈ xs, x < W) (i : Nat) (lt : i < xs.length) :
    loadWord (input copy cd mem base n addr xs).data (n+32*i) = xs[i] := by
  refine Eq.trans ?_ (arguments (cd := cd) copy addr (base+n) xs mem small i lt)
  unfold loadWord
  congr 1
  apply Kernel.bytesAt_congr
  intro j hj
  cases copy <;>
    simp only [input,callee,payload,child,request,length,EVM.callee,pack,EVM.write,Bool.false_eq_true,
      ite_false,ite_true,Nat.add_zero,Nat.add_assoc] <;>
    (repeat' split) <;> first | rfl | omega

theorem calldata {cd : TxCall} (mem : Nat → Nat) (base n addr off : Nat)
    (real : cd.Padded) (room : n + cd.size < W) (small : off < W) :
    loadWord (callee true cd mem base n addr).data (PackedCall.shifted n off) = loadWord cd.data off := by
  have data : ∀ i, i < cd.size → payload true cd mem base n (base + (n + i)) = cd.data i := by
    intro i hi
    simp only [payload,ite_true,EVM.write,← Nat.add_assoc]
    rw [ite_eq_left ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hi _⟩,Nat.add_sub_cancel_left,Nat.mod_eq_of_lt (real.2.1 i)]
  have h := PackedCall.at_word (mem := fun k => payload true cd mem base n (base+k)) real room data small addr
  simpa only [callee,EVM.callee,ite_true,Nat.zero_add] using h

def prologue (code : List Nat) (home count back : Nat) (arity := 0) : Option Nat := do
  let pc ← path code 0 [.push (32*count),.push 0,.push home,.cdcopy]
  let pc ← path code pc (PackedCall.loads (32*count) arity)
  path code pc [.push back]

def epilogue (code : List Nat) (back home count : Nat) :=
  EVM.isDest code back && (path code back [.jumpdest,.push (32*count),.push home,.ret]).isSome

/-- Establish the same array at its local base, without placing its
    individual elements on the child's operand stack. -/
theorem enter {cd : TxCall} {code : List Nat} {home count back start : Nat} {out : Run}
    {xs : List Nat} (slots : ∀ i, (lt : i < xs.length) → loadWord cd.data (32*count+32*i) = xs[i])
    (ok : prologue code home count back xs.length = some start)
    (body : ∀ m, bytesAt m home (32*count) = bytesAt cd.data 0 (32*count) →
      From cd code (frame ⟨start,back::xs,m⟩ EVM.blank []) out) :
    Runs cd EVM.blank code out := by
  obtain ⟨d,first,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,loads,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a,p,h'⟩ := cons first
  obtain ⟨b,q,h'⟩ := cons h'
  obtain ⟨c,r,h'⟩ := cons h'
  obtain ⟨_,w,h'⟩ := cons h'
  cases h'
  obtain ⟨_,s,h⟩ := cons h
  cases h
  let z := fun _ : Nat => 0
  let m := copyData cd.data 0 home (32*count) z
  change From cd code (frame ⟨0,[],z⟩ EVM.blank []) out
  refine onward (m' := frame ⟨a,[32*count],z⟩ EVM.blank []) (step_next (i := .push _) p rfl) ?_
  refine onward (m' := frame ⟨b,[0,32*count],z⟩ EVM.blank []) (step_next (i := .push _) q rfl) ?_
  refine onward (m' := frame ⟨c,[home,0,32*count],z⟩ EVM.blank []) (step_next (i := .push _) r rfl) ?_
  refine onward (m' := frame ⟨d,[],m⟩ EVM.blank []) (step_next (i := .cdcopy) w rfl) ?_
  refine PackedCall.loads_ok xs m slots loads ?_
  refine onward (step_next (i := .push _) s rfl) (body m ?_)
  apply Kernel.bytesAt_congr
  intro i hi
  simp only [m,copyData,Nat.add_sub_cancel_left,Nat.zero_add]
  rw [ite_eq_left ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hi _⟩,Nat.mod_mod]

theorem leave {own : Own} {cd : TxCall} {code : List Nat} {home count back : Nat} {mem : Nat → Nat}
    (ok : epilogue code back home count = true) :
    From cd code (frame ⟨back,[],mem⟩ own []) (Run.returns (readWords mem home count) own) := by
  obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨a,j,h⟩ := cons h
  obtain ⟨b,p,h⟩ := cons h
  obtain ⟨c,q,h⟩ := cons h
  obtain ⟨_,r,h⟩ := cons h
  refine onward (m' := frame ⟨a,[],mem⟩ own []) (step_next (i := .jumpdest) j rfl) ?_
  refine onward (m' := frame ⟨b,[32*count],mem⟩ own []) (step_next (i := .push _) p rfl) ?_
  refine onward (m' := frame ⟨c,[home,32*count],mem⟩ own []) (step_next (i := .push _) q rfl) ?_
  refine ⟨1,step_done (i := .ret) (out := .returns (readWords mem home count)) r ?_⟩
  simp only [execI,Nat.mul_mod_right,ite_true,Nat.mul_div_cancel_left _ (by decide : 0 < 32)]

def finish (code : List Nat) (back cursor : Nat) (_ : List Nat) (last : Stop) (_ : Nat) (t : CState) : Bool :=
  decide (last = (cursor : Stop) ∧ t.tags = [.lit back] ∧
    DAG.opcode code t.pc = some (.jump,t.pc+1))

def wrapper (g : Nodes) (w : Witness) (l : Layout) (code : List Nat)
    (home count cursor start back : Nat) (body : Grow) (params : List Nat := []) : Bool :=
  decide (l.data = some 0 ∧ l.image = 0 ∧ cursor < g.length ∧
    nodeAt w.low (w.atN cursor) = some (.num (home+32*count)) ∧
    prologue code home count back params.length = some start) && epilogue code back home count &&
    g.all wordy && w.low.all wordy && body.still

/-- A fixed-array procedure starts and finishes with the same cursor.
    The full body, including each loop turn, uses the buffer checker. -/
def check (g : Nodes) (w : Witness) (l : Layout) (code : List Nat)
    (home count cursor start back : Nat) (body : Grow) (params : List Nat := []) : Bool :=
  wrapper g w l code home count cursor start back body params &&
    body.check g w code home (l.way w code home) (finish code back cursor)
      ⟨none,home+32*count+1,[]⟩ [] cursor (home+32*count+1) (cut start (.lit back :: params.map Tag.is)) none

theorem check_ok {g w l code home count cursor start back body} {cd : TxCall} {e : Env}
    {xs params : List Nat} (v : Valid g w)
    (ok : check g w l code home count cursor start back body params = true)
    (slots : ∀ i, (lt : i < xs.length) → loadWord cd.data (32*count+32*i) = xs[i])
    (args : Rel (TagOk P cd.toCall noLoops e w.low) (params.map Tag.is) xs)
    (bounded : Bounded e) (len : (contents e).length = 32 * count)
    (input : bytesAt cd.data 0 (32*count) = contents e) :
    Runs cd EVM.blank code
      (body.eval (value g cd) cd {} (fun a => output (contents a)) e EVM.blank) := by
  simp only [check,wrapper,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨data,image,lt,top,entry⟩,exit⟩,gw⟩,lw⟩,still⟩,steps⟩ := ok
  have endAt : ∀ a, Bounded a → value g cd a cursor = home + 32 * count := fun a ha =>
    (v.refines cd a cursor ha lt).symm.trans (den_num _ _ _ _ _ top)
  have n : params.length = xs.length := by rw [resultStack _ args,List.length_map]
  rw [n] at entry
  refine enter slots entry ?_
  intro mem copy
  have held : Held g cd (.first home) (cursor : Nat) e mem := by
    refine ⟨⟨?_,nofun⟩,?_,fun _ => nofun,nofun⟩
    · change value g cd e cursor = home + (contents e).length
      rw [endAt _ bounded,len]
    rw [len]
    exact copy.trans input
  have run := Grow.check_ok (ex := {}) (B := home+32*count+1) (o := l.way w code home)
    (fin := finish code back cursor) v gw lw (way_ok v) body [] cursor _
    (e = ·) (fun a => output (contents a)) steps
    (by rintro _ rfl; exact ⟨Low.nil,by rw [len]; exact Nat.lt_succ_self _⟩)
    (by
      intro d same fs stop size t z hf _ a own m _ ha at_ filled
      obtain ⟨rfl,tags,j⟩ := of_decide_eq_true hf
      rw [DAG.opcode_eq] at j
      have pc := at_.1
      have stack := at_.2.1
      rw [tags] at stack
      obtain ⟨x,xs,eq,hx,tail⟩ := rel_cons stack
      change x = back at hx
      cases xs <;> try contradiction
      rw [hx] at eq
      have cursorEq : value g cd a cursor = home + (contents a).length := filled.1.1
      rw [endAt _ ha,Nat.add_left_cancel_iff] at cursorEq
      have bytes : bytesAt m.mem home (contents a).length = contents a := filled.2.1
      rw [← cursorEq] at bytes
      dsimp only
      rw [← bytes,output_mem,Nat.mul_mod_right,ite_eq_left rfl,
          Nat.mul_div_cancel_left _ (by decide : 0 < 32)]
      rw [same still, Extra.full_ret]
      have dest := (Bool.and_eq_true_iff.mp exit).1
      refine onward (m' := frame ⟨back,[],m.mem⟩ own []) ?_ ?_
      · simp [EVM.step,frame,pc,j,eq,EVM.execute,dest]
      exact leave exit)
    (by simp [Layout.way,data,image])
    e EVM.blank ⟨start,back::xs,mem⟩ rfl bounded
    ⟨rfl,⟨rfl,args⟩,memOk_nil' _⟩ held
  rw [Extra.full_ret] at run
  exact run

private theorem restored (mem : Nat → Nat) (base : Nat) (ys : List Nat) :
    bytesAt (answered mem base ys) base (wordsBytes ys).length = wordsBytes ys := by
  have get (j : Nat) (hj : j < (wordsBytes ys).length) :
      answered mem base ys (base+j) % 256 = (wordsBytes ys).getD (0+j) 0 := by
    have fit := hj
    rw [wordsBytes_length] at fit
    have word := wordsBytes_lt ys _ (List.getElem_mem hj)
    simp only [answered,EVM.writeReply,EVM.write,EVM.bytesFrom,wordsBytes_length,Nat.min_self,
      Nat.zero_add,Nat.add_sub_cancel_left]
    rw [ite_eq_left ⟨Nat.le_add_right _ _,Nat.add_lt_add_left fit _⟩,Nat.mod_mod,
      Kernel.getD_of_lt _ hj,Nat.mod_eq_of_lt word]
  simpa using Kernel.bytesAt_cut (answered mem base ys) (wordsBytes ys) _ base 0 (by simp) get

/-- A fixed-size argument and its result use the same memory window.
    Its cursor remains valid at the exact size established by the child. -/
theorem returned {g cd base e} {stop : Nat} (mem : Nat → Nat) (ys : List Nat)
    (end_ : value g cd e stop = base + 32 * ys.length) (result : contents e = wordsBytes ys) :
    Held g cd (.first base) stop e (answered mem base ys) := by
  refine ⟨⟨?_,nofun⟩,?_,fun _ => nofun,nofun⟩
  · rw [result,wordsBytes_length]
    exact end_
  rw [result]
  exact restored _ _ _

/-- The call resumes at the success destination with all caller stack
    slots intact. On failure the success proof is never consumed. -/
theorem invoke {cd : TxCall} {code target : List Nat} {n base addr pc after dest : Nat}
    {copy : Bool} {mem : Nat → Nat} {ys st ret : List Nat} {own out}
    {failure : Option (List Nat)}
    (call : EVM.fetch code pc = some (.staticcall,after))
    (small : addr < 2^160) (plain : Precompile.ofAddr addr = none)
    (pin : cd.chain.codeAt addr = target) (known : target ≠ [])
    (independent : EVM.Satellite.independent target 0 = true)
    (runs : Runs (callee copy cd mem base n addr) EVM.blank target
      (resume failure (Run.returns ys EVM.blank)))
    (ok : status code after dest = true)
    (k : From cd code (frame ⟨dest+1,st,answered (payload copy cd mem base n) base ys⟩
      own (wordsBytes ys)) out) :
    From cd code (frame ⟨pc,(W-1)::addr::base::(n + if copy then cd.size else 0)::
      base::(32*ys.length)::st,payload copy cd mem base n⟩ own ret) (resume failure out) := by
  cases failure with
  | some d =>
    obtain ⟨short,bytes⟩ := EVM.From.shaped (EVM.start_words _) runs
    exact step_satellite (a := (false,d)) call small plain pin known independent runs rfl
      (relayFailure ok short bytes _ _)
  | none =>
    refine step_satellite (a := (true,wordsBytes ys)) call small plain pin known independent runs ?_ ?_
    · simp only [resume,Run.returns,EVM.answer,Kernel.flatMap_wordBytes]
    exact resumeSuccess ok k

/-- A table call consumes a fixed memory interval. The new contents and
    cursor establish the caller's continuation without exposing any
    values below the interval to the child. -/
theorem handoff {g : Nodes} {cd : TxCall} {code target : List Nat} {n base addr pc after dest stop : Nat}
    {copy : Bool} {mem : Nat → Nat} {ys st ret : List Nat} {own out} {e : Env}
    {failure : Option (List Nat)}
    (call : EVM.fetch code pc = some (.staticcall,after))
    (small : addr < 2^160) (plain : Precompile.ofAddr addr = none)
    (pin : cd.chain.codeAt addr = target) (known : target ≠ [])
    (independent : EVM.Satellite.independent target 0 = true)
    (runs : Runs (callee copy cd mem base n addr) EVM.blank target
      (resume failure (Run.returns ys EVM.blank)))
    (ok : status code after dest = true)
    (fits : 32*ys.length ≤ n)
    (end_ : value g cd e stop = base + 32 * ys.length) (result : contents e = wordsBytes ys)
    (k : ∀ m, Held g cd (.first base) stop e m → (∀ i, i < base → m i = mem i) →
      (copy = true → Cached cd (base+n) m) →
      From cd code (frame ⟨dest+1,st,m⟩ own (wordsBytes ys)) out) :
    From cd code (frame ⟨pc,(W-1)::addr::base::(n + if copy then cd.size else 0)::
      base::(32*ys.length)::st,payload copy cd mem base n⟩ own ret) (resume failure out) := by
  refine invoke call small plain pin known independent runs ok (k _ (returned _ ys end_ result) ?_ ?_)
  case refine_2 =>
    rintro rfl i lo hi
    simp only [answered,EVM.writeReply,payload,ite_true,EVM.write]
    rw [ite_eq_right (by omega),ite_eq_left ⟨lo,hi⟩]
  intro i hi
  unfold answered EVM.writeReply EVM.write
  rw [ite_eq_right (by omega)]
  cases copy
  · rfl
  simp only [payload,ite_true,EVM.write]
  rw [ite_eq_right (by omega)]

/-- The caller points both windows at the same fixed array. Scalar
    arguments are saved beyond that interval and consumed by the child. -/
def crossing (code target : List Nat) (pc base count addr : Nat) (copy : Bool) (arity := 0) (reuse := false) : Bool :=
  decide (addr < 2^160 ∧ Precompile.ofAddr addr = none ∧ target ≠ []) &&
    EVM.Satellite.independent target 0 &&
    (path code pc [.jumpdest]).any fun first =>
      ((path code first (storeArgs (base+32*count) arity)).bind fun at_ =>
        send code at_ base (32*count+32*arity) count addr copy reuse).any fun site =>
        (DAG.opcode code site).any fun (op,after) =>
          decide (op = .staticcall) && status code after (after+11) &&
          (DAG.opcode code (after+12)).any fun (last,_) => decide (last = .jump)

theorem crossing_ok {g : Nodes} {cd : TxCall} {code target : List Nat} {base addr pc stop back : Nat}
    {copy reuse : Bool} {mem : Nat → Nat} {xs ys st ret : List Nat} {own out} {e : Env}
    {failure : Option (List Nat)}
    (ok : crossing code target pc base ys.length addr copy xs.length reuse = true)
    (saved : reuse = true → Cached cd (base+(32*ys.length+32*xs.length)) mem)
    (pin : cd.chain.codeAt addr = target) (room : 32*ys.length + 32*xs.length + (if copy then cd.size else 0) < W)
    (to_ : EVM.isDest code back = true)
    (runs : Runs (input copy cd mem base (32*ys.length) addr xs) EVM.blank target
      (resume failure (Run.returns ys EVM.blank)))
    (end_ : value g cd e stop = base + 32 * ys.length) (result : contents e = wordsBytes ys)
    (k : ∀ m, Held g cd (.first base) stop e m → (∀ i, i < base → m i = mem i) →
      (copy = true → Cached cd (base+(32*ys.length+32*xs.length)) m) →
      From cd code (frame ⟨back,st,m⟩ own (wordsBytes ys)) out) :
    From cd code (frame ⟨pc,back::(xs ++ st),mem⟩ own ret) (resume failure out) := by
  simp only [crossing,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true,DAG.opcode_eq] at ok
  obtain ⟨⟨⟨lt,plain,known⟩,safe⟩,first,entry,site,setup,⟨op,after⟩,call,⟨⟨isCall,reply⟩,
    ⟨last,jump⟩,exit,isJump⟩⟩ := ok
  change op = .staticcall at isCall
  change last = .jump at isJump
  subst op last
  obtain ⟨_,j,h⟩ := cons entry
  cases h
  obtain ⟨_,saveArgs,send⟩ := Option.bind_eq_some_iff.mp setup
  refine onward (step_next (i := .jumpdest) j rfl) (storeArgs_ok xs mem saveArgs (send_ok room ?_ send ?_))
  · intro reuse_ i lo hi
    rw [save_tail _ _ _ _ (by omega)]
    exact saved reuse_ i lo hi
  refine handoff call lt plain pin known safe runs reply (by omega) end_ result ?_
  intro m held low cached
  refine onward ?_ (k m held (fun i hi => (low i hi).trans (before _ _ _ _ (by omega))) cached)
  simp only [EVM.step,frame,exit,EVM.execute,to_,ite_true]

/-- Connect the child's checked local update to the caller's new
    array. The source equation carries both success and rejection. -/
theorem checkedCall {g localG : Nodes} {cd : TxCall} {code target : List Nat}
    {base addr pc stop back start done_ home cursor : Nat} {copy : Bool} {mem : Nat → Nat}
    {xs ys st ret : List Nat} {own out} {before after : Env} {w l body params}
    {failure : Option (List Nat)}
    (stub : crossing code target pc base ys.length addr copy xs.length = true)
    (pin : cd.chain.codeAt addr = target) (room : 32*ys.length + 32*xs.length + (if copy then cd.size else 0) < W)
    (to_ : EVM.isDest code back = true)
    (v : Valid localG w) (ok : check localG w l target home ys.length cursor start done_ body params = true)
    (small : ∀ x ∈ xs, x < W)
    (args : ∀ call, call = input copy cd mem base (32*ys.length) addr xs →
      Rel (TagOk P call.toCall noLoops before w.low) (params.map Tag.is) xs)
    (bounded : Bounded before) (held : Held g cd (.first base) (stop : Nat) before mem)
    (len : (contents before).length = 32 * ys.length)
    (link : ∀ call, call = input copy cd mem base (32*ys.length) addr xs →
      body.eval (value localG call) call {} (fun a => output (contents a)) before EVM.blank =
        resume failure (Run.returns ys EVM.blank))
    (end_ : value g cd after stop = base + 32 * ys.length) (result : contents after = wordsBytes ys)
    (k : ∀ m, Held g cd (.first base) stop after m → (∀ i, i < base → m i = mem i) →
      From cd code (frame ⟨back,st,m⟩ own (wordsBytes ys)) out) :
    From cd code (frame ⟨pc,back::(xs ++ st),mem⟩ own ret) (resume failure out) := by
  have data := argument held copy addr xs
  rw [len] at data
  have runs := check_ok v ok (slots _ _ _ _ _ _ small) (args _ rfl) bounded len data
  rw [link _ rfl] at runs
  exact crossing_ok stub (by nofun) pin room to_ runs end_ result (fun m hm low _ => k m hm low)

end ArrayCall

/-- A returning ordered helper consumes the Reader's link after the
    calldata prefix and the child body have been checked independently. -/
theorem orderedCall {cd : TxCall} {code target : List Nat} {copy : Bool}
    {pc base addr start done_ back : Nat} {xs ys st ret : List Nat} {mem own out}
    {g w l p outputs} {failure : Option (List Nat)}
    (ok : crossing code target pc base xs.length ys.length addr start done_ copy = true)
    (pin : cd.chain.codeAt addr = target) (room : length copy cd xs < W)
    (small : ∀ x ∈ xs, x < W) (words : ∀ y ∈ ys, y < W) (to_ : EVM.isDest code back = true)
    (v : Valid g w) (h : orderedBodyCheck g w l target start done_ xs.length p outputs = true)
    (link : ∀ e s, (Program.mk g [⟨p.splice (.finish outputs),.stop⟩]).enter xs e
        (child copy cd addr mem base xs) s = resume failure (Run.returns ys s))
    (k : From cd code (frame ⟨back,ys ++ st,answered (request copy cd mem base xs) base ys⟩ own
      (wordsBytes ys)) out) :
    From cd code (frame ⟨pc,back::(xs ++ st),mem⟩ own ret) (resume failure out) := by
  have run := orderedBodyCheck_ok (cd := child copy cd addr mem base xs) v h small
  rw [link noEnv EVM.blank] at run
  cases failure with
  | none => exact crossing_ok ok pin room small words to_ (fun _ _ => run) k
  | some d =>
    simp only [crossing,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true,DAG.opcode_eq] at ok
    obtain ⟨⟨⟨⟨⟨lt,plain,known⟩,safe⟩,enter⟩,_⟩,site,send,⟨op,after⟩,call,⟨⟨isCall,reply⟩,_⟩⟩ := ok
    change op = .staticcall at isCall
    subst op
    have runs := enter_ok small enter run
    obtain ⟨short,bytes⟩ := EVM.From.shaped (EVM.start_words _) runs
    exact prepare_ok room send (step_satellite (a := (false,d)) call lt plain pin known safe runs rfl
      (relayFailure reply short bytes _ _))

private theorem takeWords {g : Nodes} {cd : TxCall} {e : Env} {tail : List Tag}
    {stack : List Nat} (ids : List Nat)
    (h : Rel (TagOk P cd.toCall noLoops e g) (ids.map Tag.is ++ tail) stack) :
    ∃ st, stack = ids.map (value g cd e) ++ st ∧ Rel (TagOk P cd.toCall noLoops e g) tail st := by
  induction ids generalizing stack with
  | nil => exact ⟨_,rfl,h⟩
  | cons i ids ih =>
    obtain ⟨x,xs,rfl,hx,hs⟩ := rel_cons h
    obtain ⟨st,rfl,ht⟩ := ih hs
    exact ⟨st,congrArg (· :: _) hx.1,ht⟩

private theorem giveWords {g : Nodes} {cd : TxCall} {e : Env} {tail : List Tag}
    {st : List Nat} (ids : List Nat) (hw : g.all wordy = true) (he : Bounded e)
    (h : Rel (TagOk P cd.toCall noLoops e g) tail st) :
    Rel (TagOk P cd.toCall noLoops e g) (ids.map Tag.is ++ tail) (ids.map (value g cd e) ++ st) := by
  induction ids with
  | nil => exact h
  | cons i _ ih => exact ⟨⟨rfl,value_lt hw he cd i⟩,ih⟩

/-- The caller's view of a pure procedure. A loop may bind new
    values. Its return must preserve the suspended part of the stack
    and every memory fact promised by the calling convention. -/
structure Handoff (g low : Nodes) (cd : TxCall) (p : Flow) (i : Info)
    (tail : List Tag) (post : Env → Env) (failure : Env → Option (List Nat) := fun _ => none) : Prop where
  eval : ∀ e, Bounded e → ∀ ex k own, p.eval (value g cd) cd ex k e own = resume (failure e) (k (post e) own)
  bounded : ∀ e, Bounded e → Bounded (post e)
  same : ∀ e, Bounded e → Same i.binds e (post e)
  stack : ∀ e, Bounded e → ∀ st, Stack low cd e tail st → Stack low cd (post e) tail st
  memory : ∀ e, Bounded e → ∀ mem, Holding low cd e i.entry.mem mem →
    Holding low cd (post e) i.entry.mem mem

theorem Handoff.pass {g low cd i tail} : Handoff g low cd .pass i tail id :=
  ⟨fun _ _ _ _ _ => rfl,fun _ he => he,fun _ _ => Same.refl _ _,
   fun _ _ _ h => h,fun _ _ _ h => h⟩

/-- A guard in a helper can reject before producing any results.
    Its successful branch preserves the original handoff. -/
theorem Handoff.require {g low cd p i tail post failure}
    (h : Handoff g low cd p i tail post failure) (test : Nat) (data : List Nat) :
    Handoff g low cd (.require test data p) i tail post
      (fun e => if value g cd e test = 0 then some data else failure e) := by
  refine ⟨?_,h.bounded,h.same,h.stack,h.memory⟩
  intro e he ex k own
  simp only [Flow.eval]
  split
  · rfl
  · exact h.eval e he ex k own

/-- A returning procedure block consumes just its arguments. The link
    fixes the caller's result tags for every admitted environment. -/
theorem remoteFollows {g : Nodes} {w : Witness} {l : Layout} {code : List Nat}
    {cd : TxCall} {bs : List Block} {i : Info} {copy : Bool} {pc base slot : Nat}
    {params results : List Nat} {tail : List Tag} {p : Flow} {post : Env → Env} {failure : Env → Option (List Nat)}
    (effect : Handoff g w.low cd p i tail post failure)
    (image : l.image = 0) (data : l.data = some 0)
    (entry : i.entry = ⟨pc,.is slot :: (params.map Tag.is ++ tail),i.entry.mem⟩)
    (below : beneath base i.entry.mem = true)
    (goal : i.goal = some (results.map Tag.is ++ tail,i.entry.mem)) (changes : i.still = false)
    (ret : nodeAt w.low slot = some (.wvar i.link)) (hw : w.low.all wordy = true)
    (call : ∀ e, Bounded e → ∀ mem own ret back st out,
      let xs := params.map (value w.low cd e)
      let ys := results.map (value w.low cd (post e))
      (∀ x ∈ xs, x < W) → (∀ y ∈ ys, y < W) → EVM.isDest code back = true →
      From cd code (frame ⟨back,ys ++ st,answered (request copy cd mem base xs) base ys⟩ own
        (wordsBytes ys)) out →
      From cd code (frame ⟨pc,back::(xs ++ st),mem⟩ own ret) (resume (failure e) out)) :
    Follows g w l code cd (⟨p,.back⟩::bs) bs.length i := by
  intro ex k r z hi hd _ hr hk e own m hz he hm
  rw [entry] at hm
  have empty : ex.full code = code := by
    rw [data] at hd
    have a : ex.args = [] := List.length_eq_zero_iff.mp (Eq.symm hd)
    simp [Extra.full,List.length_eq_zero_iff.mp (hi.trans image),a]
  obtain ⟨dest,is⟩ := hr (by rw [goal]; rfl)
  rw [EVM.isDest_eq] at dest
  obtain ⟨back,stack,eq,hb,hs⟩ := rel_cons hm.2.1
  have addrEq : back = r := (hb.1.trans (den_wvar _ _ _ _ _ ret)).trans (is e hz)
  obtain ⟨st,es,ht⟩ := takeWords params hs
  have words {env : Env} (bounded : Bounded env) (ids : List Nat) : ∀ x ∈ ids.map (value w.low cd env), x < W := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact value_lt hw bounded cd j
  have pcEq : m.pc = pc := hm.1
  have after := effect.bounded e he
  have next := hk (wordsBytes (results.map (value w.low cd (post e)))) _ goal (by simp [changes])
  rw [empty,DAG.evalFrom,ite_eq_left rfl]
  rw [effect.eval e he]
  change EVM.From cd code (EVM.frame ⟨m.pc,m.stack,m.mem⟩ own ex.ret) (resume (failure e) (k (post e) own))
  rw [pcEq,eq,addrEq,es]
  refine call e he m.mem own ex.ret r st _ (words he params) (words after results) dest ?_
  rw [← empty]
  exact next (post e) own ⟨_,_,_⟩ ⟨e,hz,effect.same e he⟩ after
    ⟨rfl,giveWords results hw after (effect.stack e he st ht),
    beneath_ok below (preserved copy cd m.mem base _ _) (effect.memory e he m.mem hm.2.2)⟩

/-- A child is checked once, in its own numbering. Neither the calling
    label nor the caller's stack depth occurs in this obligation. -/
structure Satellite where
  code : List Nat
  addr : Nat
  copy : Bool
  arity : Nat
  start : Nat
  done_ : Nat
  nodes : Nodes
  outputs : List Nat
  spans : Spans
  joins : Joins

/-- A locally numbered body needs no rewrite certificate. -/
def localWitness (nodes : Nodes) : Witness :=
  ⟨nodes,List.range nodes.length,[],[],[],[]⟩

theorem localValid (nodes : Nodes) : Valid nodes (localWitness nodes) := by
  refine ⟨bare_ok _,bare_ok _,?_⟩
  intro cd e i _ hi
  have lt : i < (List.range nodes.length).length := by simpa using hi
  simp only [localWitness,Witness.atN,mw,index_get _ _ lt,List.getElem?_eq_getElem lt,List.getElem_range]

def Satellite.checkBody (p : Satellite) (body : Flow) : Bool :=
  orderedBodyCheck p.nodes (localWitness p.nodes) (layout p.spans p.joins)
    p.code p.start p.done_ p.arity body p.outputs

/-- An arithmetic projection contributes no caller effects. -/
def Satellite.check (p : Satellite) : Bool := p.checkBody .pass

/-- The return PC and any suspended stack words remain in the parent.
    Different parent labels can refer to the same checked child. -/
structure Site where
  pc : Nat
  base : Nat
  slot : Nat
  params : List Nat
  results : List Nat
  tail : List Tag

/-- Recover the calling convention from the checked block interface.
    A result cannot consume stack words below the argument frame. -/
def Site.discover (arity results base : Nat) (i : Info) : Option Site := do
  let .is slot :: args := i.entry.tags | none
  let some (out,mem) := i.goal | none
  unless decide (mem = i.entry.mem) && beneath base mem do none
  let word : Tag → Option Nat
    | .is j => some j
    | _ => none
  let params ← (args.take arity).mapM word
  let returned ← (out.take results).mapM word
  let tail := args.drop arity
  if params.length != arity || returned.length != results || out.drop results != tail then none
  else some ⟨i.entry.pc,base,slot,params,returned,tail⟩

def Site.interface (s : Site) (target : List Nat) (addr arity outputs start done_ : Nat) (copy : Bool)
    (w : Witness) (l : Layout)
    (code : List Nat) (info : Trie Info) (label : Nat) : Bool :=
  (info.get label).any fun i =>
    decide (l.image = 0 ∧ l.data = some 0 ∧ s.params.length = arity ∧
      s.results.length = outputs ∧ i.entry = ⟨s.pc,.is s.slot :: (s.params.map Tag.is ++ s.tail),i.entry.mem⟩ ∧
      beneath s.base i.entry.mem = true ∧
      i.goal = some (s.results.map Tag.is ++ s.tail,i.entry.mem) ∧ i.still = false ∧
      nodeAt w.low s.slot = some (.wvar i.link)) &&
    crossing code target s.pc s.base arity s.results.length addr start done_ copy

def Site.check (s : Site) (p : Satellite) (w : Witness) (l : Layout)
    (code : List Nat) (info : Trie Info) (label : Nat) : Bool :=
  s.interface p.code p.addr p.arity p.outputs.length p.start p.done_ p.copy w l code info label

/-- Attach an ordered child using the same caller interface as a span.
    The child has its own graph and local jumps. Only its word equation
    depends on the caller's numbering. -/
theorem Site.attachOrdered {s : Site} {w localW : Witness} {l pieces : Layout}
    {code target : List Nat} {info : Trie Info} {cd : TxCall} {g nodes : Nodes} {bs : List Block}
    {addr arity start done_ : Nat} {copy : Bool} {outputs : List Nat} {p source : Flow} {post : Env → Env}
    {failure : Env → Option (List Nat)} (quiet : source.deaf = true)
    (effect : ∀ i, info.get bs.length = some i → Handoff g w.low cd source i s.tail post failure)
    (valid : Valid nodes localW)
    (body : orderedBodyCheck nodes localW pieces target start done_ arity p outputs = true)
    (site : s.interface target addr arity outputs.length start done_ copy w l code info bs.length = true)
    (words : w.low.all wordy = true) (pin : cd.chain.codeAt addr = target)
    (room : 32 * arity + (if copy then cd.size else 0) < W)
    (link : s.params.length = arity → ∀ e, Bounded e → ∀ env mem own,
      (Program.mk nodes [⟨p.splice (.finish outputs),.stop⟩]).enter
        (s.params.map (value w.low cd e)) env
          (child copy cd addr mem s.base (s.params.map (value w.low cd e))) own =
        resume (failure e) (Run.returns (s.results.map (value w.low cd (post e))) own))
    (rest : Checked g w l code info cd bs) :
    Checked g w l code info cd (⟨source,.back⟩::bs) := by
  refine .procedure quiet ?_ rest
  intro i hi
  simp only [Site.interface,hi,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at site
  obtain ⟨⟨image,data,n,_,entry,below,goal,changes,ret⟩,ok⟩ := site
  refine remoteFollows (copy := copy) (effect i hi) image data entry below goal changes ret words ?_
  intro e he mem own d back st out
  dsimp only
  intro small bounded dest k
  exact orderedCall (start := start) (done_ := done_) (l := pieces) (p := p) (outputs := outputs)
    (by simpa only [List.length_map,n] using ok) pin
    (by simpa only [length,List.length_map,n] using room) small bounded dest valid
    (by simpa only [List.length_map,n] using body) (fun env => link n e he env mem) k

/-- Each call discharges just the application of the local program
    to its arguments. Share the child certificate across all sites. -/
theorem Satellite.attach {p : Satellite} {s : Site} {w : Witness} {l : Layout}
    {code : List Nat} {info : Trie Info} {cd : TxCall} {g : Nodes} {bs : List Block}
    {source body : Flow} {post : Env → Env}
    {failure : Env → Option (List Nat)} (quiet : source.deaf = true)
    (effect : ∀ i, info.get bs.length = some i → Handoff g w.low cd source i s.tail post failure)
    (checked : p.checkBody body = true)
    (site : s.check p w l code info bs.length = true)
    (words : w.low.all wordy = true) (pin : cd.chain.codeAt p.addr = p.code)
    (room : 32 * p.arity + (if p.copy then cd.size else 0) < W)
    (link : s.params.length = p.arity → ∀ e, Bounded e → ∀ env mem own,
      (Program.mk p.nodes [⟨body.splice (.finish p.outputs),.stop⟩]).enter
        (s.params.map (value w.low cd e)) env
          (child p.copy cd p.addr mem s.base (s.params.map (value w.low cd e))) own =
        resume (failure e) (Run.returns (s.results.map (value w.low cd (post e))) own))
    (rest : Checked g w l code info cd bs) :
    Checked g w l code info cd (⟨source,.back⟩::bs) :=
  Site.attachOrdered (s := s) (p := body) (pieces := layout p.spans p.joins)
    (outputs := p.outputs) (start := p.start) (done_ := p.done_) (arity := p.arity)
    (copy := p.copy) quiet effect (localValid p.nodes) checked site words pin room link rest

/-- Reuse a complete local stretch before a returning procedure.
    Labels count every following block, including the already proved suffix. -/
theorem prepend {w : Witness} {l : Layout} {code : List Nat} {info : Trie Info}
    {cd : TxCall} {g : Nodes} {bs : List Block} (localBlocks : List Block)
    (ok : stretchOk g w l code info localBlocks (localBlocks.length + bs.length) = true)
    (rest : Checked g w l code info cd bs) :
    Checked g w l code info cd (localBlocks ++ bs) := by
  induction localBlocks with
  | nil => exact rest
  | cons b tail ih =>
    rw [List.length_cons,Nat.succ_add,stretchOk,Bool.and_eq_true] at ok
    exact .cons (by simpa using ok.1) (ih ok.2)

/-- The original program can retain its source call graph. Local
    inlining and a returning deployment use the same wiring equation. -/
theorem placed {w : Witness} {l : Layout} {code : List Nat} {info : Trie Info}
    {cd : TxCall} {g : Nodes} {source bs : List Block}
    (v : Valid g w) (names : named 0 g = true)
    (src : wired g.length (extras g.length source) source (source.length-1) .pass = true)
    (ok : wired g.length (extras g.length bs) bs (bs.length-1) .pass = true)
    (expanded : spliced g.length bs (bs.length-1) .pass = spliced g.length source (source.length-1) .pass)
    (start : (Program.mk g bs).starts info = true)
    (image : l.image = 0) (data : l.data = some 0)
    (checked : Checked g w l code info cd bs) (s : Own) :
    Runs cd s code ((Program.mk g source).run cd s) := by
  unfold Program.run
  rw [← Program.selective names ok src expanded]
  simpa only [List.append_nil] using (Program.mk g bs).runs_checked v start [] []
    image.symm (by rw [data]; rfl) cd s checked

/-- The reader may append an effect marker after the last result. -/
private def limit (p : Satellite) := p.outputs.foldl (fun n j => max n (j+1)) 0

/-- Image of the child graph in a particular caller. Only the parameter
    slots come from the call. All other nodes must have the same operation
    and must refer to already matched operands. -/
def projected (p : Satellite) (s : Site) (caller : Nodes) (to : Nat → Nat) : Bool :=
  p.outputs.all (fun j => Nat.blt j (limit p)) &&
  decide (s.results = p.outputs.map to) &&
  (List.range (limit p)).all fun i =>
    match nodeAt p.nodes i with
    | some (.wvar j) => decide (s.params[j]? = some (to i))
    | some (.word off) => decide (p.copy = true ∧ 32*p.arity ≤ off ∧ off < W ∧
        nodeAt caller (to i) = some (.word (off-32*p.arity)))
    | some (.num x) => decide (nodeAt caller (to i) = some (.num x))
    | some (.op op xs) => allBelowB i xs && allBelowB (to i) (xs.map to) &&
        decide (nodeAt caller (to i) = some (.op op (xs.map to)))
    | _ => false

private theorem mappedSlot {xs : List Nat} {f : Nat → Nat} {j y : Nat}
    (h : xs[j]? = some y) (env : Kernel.Env) :
    (assign env (List.range (xs.map f).length) (xs.map f)).word j = f y := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp h
  let ys := xs.map f
  have hj : j < ys.length := by simpa [ys] using lt
  have r : j < (List.range ys.length).length := by simpa using hj
  have h := assigned env _ ys (distinctSlots ys.length) List.length_range
    ((List.range ys.length)[j],ys[j]) (by
      rw [← List.getElem_zip (h := by simp; omega)]; exact List.getElem_mem _)
  simpa [ys] using h

theorem projected_link {p : Satellite} {s : Site} {caller : Nodes} {to : Nat → Nat}
    (ok : projected p s caller to = true)
    (cd input : TxCall) (e env : Kernel.Env) (own : Own)
    (reads : p.copy = true → ∀ off, 32*p.arity ≤ off → off < W →
      input.toCall off = cd.toCall (off-32*p.arity)) :
    (Program.mk p.nodes [⟨.finish p.outputs,.stop⟩]).enter
      (s.params.map (value caller cd e)) env input own =
        Run.returns (s.results.map (value caller cd e)) own := by
  unfold projected at ok
  obtain ⟨left,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨out,returned⟩ := Bool.and_eq_true_iff.mp left
  let xs := s.params.map (value caller cd e)
  let childEnv := assign env (List.range xs.length) xs
  have eq (i : Nat) (lt : i < (limit p)) :
      value p.nodes input childEnv i = value caller cd e (to i) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      unfold value
      have h := List.all_eq_true.mp all i (List.mem_range.mpr lt)
      split at h <;> try contradiction
      · rename_i j node
        rw [den_wvar _ _ _ _ _ node]
        exact mappedSlot (f := value caller cd e) (of_decide_eq_true h) env
      · rename_i off node
        obtain ⟨copy,lo,hi,src⟩ := of_decide_eq_true h
        rw [den_word _ _ _ _ _ node,den_word _ _ _ _ _ src]
        exact reads copy off lo hi
      · rename_i x node
        rw [den_num _ _ _ _ _ node,den_num _ _ _ _ _ (of_decide_eq_true h)]
      · rename_i op args node
        obtain ⟨both,op'⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨small,large⟩ := Bool.and_eq_true_iff.mp both
        have before := allBelowB_sound _ small
        rw [den_op _ _ _ _ _ node before,
            den_op _ _ _ _ _ (of_decide_eq_true op') (allBelowB_sound _ large),List.map_map]
        congr 1
        clear h node out returned op' large both small
        induction args with
        | nil => rfl
        | cons a as rest =>
          obtain ⟨aLt,others⟩ := before
          rw [List.map_cons,List.map_cons,rest others]
          exact congrArg (· :: _) (ih a aLt (Nat.lt_trans aLt lt))
  rw [of_decide_eq_true returned,List.map_map]
  change Run.returns (p.outputs.map (value p.nodes input childEnv)) own = _
  exact congrArg (fun ys => Run.returns ys own) (List.map_congr_left fun i hi =>
    eq i (Nat.blt_eq.mp (List.all_eq_true.mp out i hi)))

/-- A proposal for a call site is just its stack convention and a node
    map. The kernel checks both against the actual caller and child. -/
structure Binding where
  site : Site
  positions : List Nat

def Binding.at_ (b : Binding) (i : Nat) := b.positions[i]?.getD 0

/-- Walk backwards from returned words, recording a single caller node
    for each operation of a shared child. No search over caller nodes. -/
def Satellite.bind (p : Satellite) (w : Witness) (info : Trie Info) (label base : Nat) :
    Option Binding := do
  let site ← Site.discover p.arity p.outputs.length base (← info.get label)
  let mut images := p.outputs.zip site.results
  let mut positions := []
  for i in (List.range (limit p)).reverse do
    let image ← match ← nodeAt p.nodes i with
      | .wvar j => site.params[j]?
      | _ => images.lookup i
    if let some (.op _ args) := nodeAt p.nodes i then
      let some (.op _ actual) := nodeAt w.low image | none
      images := args.zip actual ++ images
    positions := image :: positions
  return ⟨site,positions⟩

def Binding.check (b : Binding) (p : Satellite) (w : Witness) (l : Layout)
    (code : List Nat) (info : Trie Info) (label : Nat) : Bool :=
  b.site.check p w l code info label && projected p b.site w.low b.at_

/-- A literal load can fold the prefix into its offset once the
    checker has excluded both a wrap and a read of the parameters. -/
private theorem literalRead {cd : TxCall} {addr base off : Nat} {xs : List Nat} {mem : Nat → Nat}
    (real : cd.Padded) (room : 32*xs.length + cd.size < W)
    (lo : 32*xs.length ≤ off) (hi : off < W) :
    (child true cd addr mem base xs).toCall off = cd.toCall (off-32*xs.length) := by
  have moved : PackedCall.shifted (32*xs.length) (off-32*xs.length) = off := by
    change (W + 0 - (if (32*xs.length+(off-32*xs.length))%W < 32*xs.length then 1 else 0)) % W |||
      (32*xs.length+(off-32*xs.length))%W = _
    rw [Nat.add_sub_of_le lo,Nat.mod_eq_of_lt hi,ite_eq_right (by omega),Nat.add_zero,Nat.sub_zero,Nat.mod_self,Nat.zero_or]
  have h := shifted_input addr base xs mem real room (off-32*xs.length) (by omega)
  rw [moved] at h
  exact h

theorem Binding.attach {b : Binding} {p : Satellite} {w : Witness} {l : Layout}
    {code : List Nat} {info : Trie Info} {cd : TxCall} {g : Nodes} {bs : List Block}
    (body : p.check = true) (site : b.check p w l code info bs.length = true)
    (words : w.low.all wordy = true) (pin : cd.chain.codeAt p.addr = p.code)
    (room : 32 * p.arity + (if p.copy then cd.size else 0) < W)
    (real : p.copy = true → cd.Padded)
    (rest : Checked g w l code info cd bs) :
    Checked g w l code info cd (⟨.pass,.back⟩::bs) := by
  obtain ⟨ok,link⟩ := Bool.and_eq_true_iff.mp site
  refine Satellite.attach (body := .pass) (post := id) (failure := fun _ => none) rfl (fun _ _ => Handoff.pass)
    body ok words pin room (fun arity e _ env mem own =>
      projected_link link cd _ e env own ?_) rest
  intro copy off lo hi
  rw [copy] at room ⊢
  simpa only [List.length_map,arity] using literalRead (xs := b.site.params.map (value w.low cd e)) (addr := p.addr) (mem := mem)
    (base := b.site.base) (off := off) (real copy) (by simpa only [List.length_map,arity,ite_true] using room)
    (by simpa only [List.length_map,arity] using lo) hi

/-- A local proof of the caller and the checked bindings for its
    satellites have already established the physical control graph.
    Reconnect it to the helper links and the original transaction. -/
theorem runsEntry {a b : DAG.Entry} {source : Tx (List Nat)} {w : Witness} {l : Layout}
    {code : List Nat} {info : Trie Info} {cd : TxCall} {bs : List Block}
    (eq : source = a.run) (same : b.Same a) (v : Valid b.nodes w)
    (names : named 0 b.nodes = true) (matchesEntry : recalls bs b = true)
    (start : (Program.mk b.nodes bs).starts info = true)
    (image : l.image = 0) (data : l.data = some 0)
    (checked : Checked b.nodes w l code info cd bs) (s : Own) :
    Runs cd s code (source cd s) := by
  have run := (Program.mk b.nodes bs).runs_checked v start [] []
    image.symm (by rw [data]; rfl) cd s checked
  rw [Program.same_calls names matchesEntry, same [] []] at run
  subst source
  simpa only [DAG.Entry.run,List.append_nil] using run

/-- Each cut counts whole source steps up to one suspension.
    A turn or a branch with its join stays in the same caller block.
    The checker independently splices these blocks back into the entry. -/
def bodies (p : Flow) (cuts : List Nat) : List Flow :=
  let (rest,parts) := cuts.foldl (fun (rest,parts) n =>
    (rest.drop n, rest.take n :: parts)) (p,[])
  parts.reverse ++ [rest] ++ List.replicate cuts.length Flow.pass

structure Plan where
  extra : Nodes
  accounts : List (Nat × Nat)
  calls : List Nat
  cuts : List Nat
  largest : Nat

theorem fitsWords {cd : TxCall} {p : Satellite} {largest : Nat}
    (room : cd.size + largest < W)
    (ok : (if p.copy then 32*p.arity ≤ largest else 32*p.arity < W)) :
    32 * p.arity + (if p.copy then cd.size else 0) < W := by
  by_cases h : p.copy = true
  · rw [ite_eq_left h] at ok ⊢
    omega
  · rw [ite_eq_right h] at ok ⊢
    omega

end Body

end Tarn.Tx.Procedure
