import Bridge.Decode

namespace Osaka
open EthLib.Base EthLib.Execution.Evm Tarn

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

def view (e : Evm fork Meter) : Machine := ⟨e.pc, e.stack.val.map BitVec.toNat, mem e.memory⟩

structure StateRel (m : Machine) (e : Evm fork Meter) : Prop where
  machine : m = view e
  running : e.running = true
  clean : e.error = none
  aligned : e.memory.size % 32 = 0
  flags : e.validJumpDestinations = validJumpDestinations e.code

structure Inputs (cd : Call) (e : Evm fork Meter) : Prop where
  data : cd.data = mem e.message.data
  size : cd.size = e.message.data.size
  value : cd.value = e.message.value.toNat
  hash : ∀ b, cd.chain.hash (bytes b) % W = (keccak b).toNat

def payload : Outcome → List Nat
  | .returns ws => wordsBytes ws
  | .raw bs | .reverts bs => bs

def failure : Outcome → Option EvmError
  | .reverts _ => some .revert
  | _ => none

def words (b : ByteArray) := readWords (mem b) 0 (b.size / 32)

theorem words_eq {b : ByteArray} {m : Nat → Nat} {o n : Nat}
    (eq : bytes b = bytesAt m o n) : words b = readWords m o (n/32) := by
  have size : b.size = n := by rw [← length_bytes, eq, len_at]
  have aux (i count : Nat) (h : i + 32 * count ≤ n) :
      readWords (mem b) i count = readWords m (o+i) count := by
    induction count generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [readWords, readWords, ih (i+32) (by omega), Nat.add_assoc]
      apply congrArg (fun x => x :: readWords m (o+(i+32)) k)
      unfold Tarn.loadWord
      apply congrArg (fun l => beNat l 0)
      apply List.ext_getElem?
      intro j
      rw [get_at, get_at, mem_mod, Nat.add_assoc]
      split
      · rw [mem,eq,List.getD_eq_getElem?_getD,get_at,ite_eq_left (by omega)]
        rfl
      · rfl
  unfold words
  rw [size]
  exact aux 0 (n/32) (by omega)

structure SameOutcome (out : Outcome) (e : Evm fork Meter) : Prop where
  halted : e.running = false
  error : e.error = failure out
  output : bytes e.output = payload out
  aligned : e.error = none → e.output.size % 32 = 0 → out = .returns (words e.output)

inductive Ordinary (e : Evm fork Meter) : Step → Evm fork Meter → Prop where
  | next {m f} (rel : StateRel m f) (code : f.code = e.code) (msg : f.message = e.message) :
    Ordinary e (.next m) f
  | done {out f} (eq : SameOutcome out f) : Ordinary e (.done out) f

def Sim (cd : Call) (e : Evm fork Meter) (i : Instr) (n : Nat)
    (run : Evm fork Meter → Except EvmError (Evm fork Meter)) :=
  ∀ f, run e = .ok f → Ordinary e (execI cd (bytes e.code) i (e.pc+n) (view e)) f

section
variable {α β : Type} (p : Prop) [Decidable p] (f : α → Except EvmError β)

theorem bindIf (a b : Except EvmError α) :
    (if p then a else b) >>= f = if p then a >>= f else b >>= f := by split <;> rfl
theorem bindDif (a : p → Except EvmError α) (b : ¬p → Except EvmError α) :
    (if h : p then a h else b h) >>= f = if h : p then a h >>= f else b h >>= f := by split <;> rfl
theorem bindOk (x : α) : Except.ok x >>= f = f x := rfl
theorem bindErr (x : EvmError) : (Except.error x : Except EvmError α) >>= f = .error x := rfl
end

variable {cd : Call} {e : Evm fork Meter}

theorem unary (h : StateRel (view e) e) (i : Instr) (c : Nat) (fn : U256 → U256)
    (eval : ∀ (x : U256) s p m, execI cd (bytes e.code) i (p+1) ⟨p,x.toNat :: s,m⟩ =
      .next ⟨p+1,(fn x).toNat :: s,m⟩) :
    Sim cd e i 1 (unaryOp c fn) := by
  intro f hr
  rcases e with ⟨p, ⟨_|⟨x,s⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  simp only [unaryOp, popWord, Stack.pop, chargeGas, pushWord, Stack.push,
    bindIf, bindDif, bindOk, bindErr, Pure.pure, Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals
    cases hr
    simp only [view, List.map_cons, eval]
    exact .next ⟨rfl,h.running,h.clean,h.aligned,h.flags⟩ rfl rfl

theorem binary (h : StateRel (view e) e) (i : Instr) (c : Nat) (fn : U256 → U256 → U256)
    (eval : ∀ (x y : U256) s p m, execI cd (bytes e.code) i (p+1) ⟨p,x.toNat :: y.toNat :: s,m⟩ =
      .next ⟨p+1,(fn x y).toNat :: s,m⟩) :
    Sim cd e i 1 (binaryOp c fn) := by
  intro f hr
  rcases e with ⟨p, ⟨_|⟨x,_|⟨y,s⟩⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  · cases hr
  simp only [binaryOp, popWord, Stack.pop, chargeGas, pushWord, Stack.push,
    bindIf, bindDif, bindOk, bindErr, Pure.pure, Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals
    cases hr
    simp only [view, List.map_cons, eval]
    exact .next ⟨rfl,h.running,h.clean,h.aligned,h.flags⟩ rfl rfl

theorem ternary (h : StateRel (view e) e) (i : Instr) (c : Nat) (fn : U256 → U256 → U256 → U256)
    (eval : ∀ (x y w : U256) s p m, execI cd (bytes e.code) i (p+1) ⟨p,x.toNat :: y.toNat :: w.toNat :: s,m⟩ =
      .next ⟨p+1,(fn x y w).toNat :: s,m⟩) :
    Sim cd e i 1 (ternaryOp c fn) := by
  intro f hr
  rcases e with ⟨p, ⟨_|⟨x,_|⟨y,_|⟨w,s⟩⟩⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  · cases hr
  · cases hr
  simp only [ternaryOp, popWord, Stack.pop, chargeGas, pushWord, Stack.push,
    bindIf, bindDif, bindOk, bindErr, Pure.pure, Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals
    cases hr
    simp only [view, List.map_cons, eval]
    exact .next ⟨rfl,h.running,h.clean,h.aligned,h.flags⟩ rfl rfl


theorem exp_sim (h : StateRel (view e) e) :
    Sim cd e .exp 1 (expStep (Meter := Meter) fork) := by
  intro f hr
  rcases e with ⟨p, ⟨_|⟨x,_|⟨y,s⟩⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  · cases hr
  simp only [expStep, popWord, Stack.pop, chargeGas, pushWord, Stack.push,
    bindIf, bindDif, bindOk, bindErr, Pure.pure, Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  cases hr
  refine .next ⟨?_,h.running,h.clean,h.aligned,h.flags⟩ rfl rfl
  simp [advance, view, exp, Nat.powMod_def, W]

theorem nth_map (l : List U256) (n : Nat) :
    nth? (l.map BitVec.toNat) n = l[n]?.map BitVec.toNat := by
  induction n generalizing l <;> cases l <;> simp [nth?, *]

theorem set_map (l : List U256) (n : Nat) (x : U256) :
    setN (l.map BitVec.toNat) n x.toNat = (l.set n x).map BitVec.toNat := by
  induction n generalizing l <;> cases l <;> simp [setN, *]

theorem dup_sim (h : StateRel (view e) e) (i : Fin 16) :
    Sim cd e (.dup (i.val+1)) 1 (EthLib.Execution.Evm.dupN i) := by
  intro f hr
  cases hi : e.stack.val[i.val]? with
  | none =>
    simp only [EthLib.Execution.Evm.dupN, chargeGas, bindIf,
      bindOk, bindErr, Pure.pure, Except.pure, hi] at hr
    generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
    cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr,hi] at hr
    all_goals cases hr
  | some x =>
    simp only [EthLib.Execution.Evm.dupN, chargeGas, pushWord, Stack.push,
      bindIf, bindDif, bindOk, bindErr, Pure.pure, Except.pure, hi] at hr
    generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
    cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr,hi] at hr
    repeat' first | (split at hr) | (cases hr; done)
    cases hr
    simp only [view, execI, Tarn.dupN, Nat.add_sub_cancel, nth_map, hi, Option.map_some]
    exact .next ⟨rfl,h.running,h.clean,h.aligned,h.flags⟩ rfl rfl

theorem swap_sim (h : StateRel (view e) e) (i : Fin 16) :
    Sim cd e (.swap (i.val+1)) 1 (EthLib.Execution.Evm.swapN i) := by
  intro f hr
  rcases e with ⟨p, ⟨_|⟨x,s⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · simp only [EthLib.Execution.Evm.swapN, chargeGas, bindIf, bindOk,
      bindErr, Pure.pure, Except.pure] at hr
    generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
    cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
    all_goals cases hr
  simp only [EthLib.Execution.Evm.swapN, chargeGas, bindIf, bindOk,
    bindErr, Pure.pure, Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  · cases hr
  cases hi : s[i.val]? <;> rw [hi] at hr <;> cases hr
  simp only [view, execI, List.map_cons, Tarn.swapN, Nat.add_sub_cancel, nth_map, hi,
    Option.map_some, set_map]
  exact .next ⟨rfl,h.running,h.clean,h.aligned,h.flags⟩ rfl rfl

theorem push_sim (h : StateRel (view e) e) (i : Fin 33) :
    Sim cd e (.push (pushData e.code e.pc i.val).toNat) (1+i.val) (pushN i) := by
  intro f hr
  simp only [pushN, chargeGas, pushWord, Stack.push,
    bindIf, bindDif, bindOk, bindErr, Pure.pure, Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  all_goals exact .next ⟨rfl,h.running,h.clean,h.aligned,h.flags⟩ rfl rfl

end Osaka
