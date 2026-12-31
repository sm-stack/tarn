/- A returning word procedure exchanges only its arguments and results.
   The return PC and the caller's other stack slots stay in this account. -/
import Tarn.Tx.Transfer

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
  simp only [status,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨p,j⟩,_⟩,valid⟩,d⟩ := ok
  let m := answered (request copy cd mem base xs) base ys
  refine onward (m' := frame ⟨after+3,dest::1::back::st,m⟩ own (wordsBytes ys)) (step_next (i := .push dest) p rfl) ?_
  refine onward (m' := frame ⟨dest,back::st,m⟩ own (wordsBytes ys)) ?_ ?_
  · simp [EVM.step,frame,j,EVM.execute,valid]
  refine onward (m' := frame ⟨dest+1,back::st,m⟩ own (wordsBytes ys)) (step_next (i := .jumpdest) d rfl) ?_
  refine restore_ok ys m (result _ _ words) loads (onward ?_ k)
  simp only [EVM.step,frame,exit,EVM.execute,to_,ite_true,m]

end Tarn.Tx.Procedure
