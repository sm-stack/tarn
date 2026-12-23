import Bridge.Reverse

namespace Osaka
open EthLib.Base EthLib.Execution.Evm Tarn
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

variable {msg : Message fork} {s : TransactionState} {u : Substate} {z : Evm fork Meter} {cd : Call}
  {code : List Nat} {out : Outcome}

/-- An ordinary bytecode frame, after the message environment is set up.
    The gas parameter is the frame's actual starting balance. The fork says
    which meter counts it (`Metered`). -/
def start [Metered fork Meter] (msg : Message fork) (s : TransactionState) (u : Substate) (g : Nat) : Evm fork Meter :=
  startFrame { msg with gas := g } s u (GasMeter.start g msg.reservoir)

def Executes (msg : Message fork) (s : TransactionState) (u : Substate) (g : Nat) (z : Evm fork Meter) :=
  execute g (start (Meter := Meter) msg s u g) (Nat.le_of_eq (LawfulGasMeter.gasHeld_start ..)) = .ok z

theorem start_held (msg : Message fork) (s : TransactionState) (u : Substate) (g : Nat) :
    GasMeter.gasHeld (start (Meter := Meter) msg s u g).gas ≤ g :=
  Nat.le_of_eq (LawfulGasMeter.gasHeld_start ..)

theorem lift_run (g : Nat) {mode : Bool}
    (hc : code = bytes msg.code) (env : Inputs cd (start (Meter := Meter) msg s u g))
    (model : Runs cd code out) (eth : Executes msg s u g z)
    (matchingEnv : Matching cd.chain (start (Meter := Meter) msg s u g) z mode)
    (paid : mode = true → Paid (start (Meter := Meter) msg s u g) z)
    (guarded : mode = false → Discipline (start (Meter := Meter) msg s u g) z)
    (goal : mode = true ∨ z.error = none) : SameOutcome out z := by
  have rel : StateRel fresh (start (Meter := Meter) msg s u g) := start_rel ..
  obtain ⟨fuel,hr⟩ := model
  change exec cd code fuel fresh = some out at hr
  rw [hc,rel.machine] at hr
  exact simulate matchingEnv paid guarded fuel rfl env (rel.machine ▸ rel) .start
    ⟨g,Nat.le_of_eq (LawfulGasMeter.gasHeld_start ..),eth⟩ goal hr

/-- Exact normal and reverting outcomes, including revert data. -/
theorem runs_refines_ethlib (g : Nat)
    (hc : code = bytes msg.code) (env : Inputs cd (start (Meter := Meter) msg s u g))
    (model : Runs cd code out) (eth : Executes msg s u g z)
    (matchingEnv : Matching cd.chain (start (Meter := Meter) msg s u g) z true)
    (paid : Paid (start (Meter := Meter) msg s u g) z) : SameOutcome out z :=
  lift_run g hc env model eth matchingEnv (fun _ => paid) (by intro h; cases h) (.inl rfl)

/-- A verified run needs no independent instruction coverage premise.
    The parent may have any amount of gas, and so may its children. -/
theorem successful_run_agrees (g : Nat)
    (hc : code = bytes msg.code) (env : Inputs cd (start (Meter := Meter) msg s u g))
    (model : Runs cd code out) (eth : Executes msg s u g z)
    (matchingEnv : Matching cd.chain (start (Meter := Meter) msg s u g) z false)
    (guarded : Discipline (start (Meter := Meter) msg s u g) z) (success : z.error = none) :
    SameOutcome out z :=
  lift_run g hc env model eth matchingEnv (by intro h; cases h) (fun _ => guarded) (.inr success)

/-- Reflection for arbitrary return lengths. This constructs a fuel witness. -/
theorem successful_run_reflects (g : Nat)
    (hc : code = bytes msg.code) (env : Inputs cd (start (Meter := Meter) msg s u g))
    (eth : Executes msg s u g z)
    (matchingEnv : Matching cd.chain (start (Meter := Meter) msg s u g) z false)
    (guarded : Discipline (start (Meter := Meter) msg s u g) z)
    (covered : Covered cd.chain (start (Meter := Meter) msg s u g) z) (success : z.error = none) :
    ∃ y, Runs cd code y ∧ SameOutcome y z := by
  have rel : StateRel fresh (start (Meter := Meter) msg s u g) := start_rel ..
  obtain ⟨y,hr,hy⟩ := reflect_run matchingEnv guarded covered rfl env
    (rel.machine ▸ rel) .start ⟨g,Nat.le_of_eq (LawfulGasMeter.gasHeld_start ..),eth⟩ success
  rw [← rel.machine] at hr
  subst code
  exact ⟨y,hr,hy⟩

/-- No lower bound on the parent gas or on the EIP-150 grant.
    Word outcomes require a whole number of 32-byte words. -/
theorem no_oog_forgery (g : Nat)
    (hc : code = bytes msg.code) (env : Inputs cd (start (Meter := Meter) msg s u g))
    (eth : Executes msg s u g z)
    (matchingEnv : Matching cd.chain (start (Meter := Meter) msg s u g) z false)
    (guarded : Discipline (start (Meter := Meter) msg s u g) z)
    (covered : Covered cd.chain (start (Meter := Meter) msg s u g) z)
    (success : z.error = none) (aligned : z.output.size % 32 = 0) :
    Runs cd code (.returns (words z.output)) := by
  obtain ⟨_,hr,hy⟩ := successful_run_reflects g hc env eth matchingEnv guarded covered success
  rwa [hy.aligned success aligned] at hr

/-! ### The two forks -/

theorem runs_refines_ethlib_fusaka {msg : Msg} {z : Frame} (g : Nat)
    (hc : code = bytes msg.code) (env : Inputs cd (start (Meter := Nat) msg s u g))
    (model : Runs cd code out) (eth : Executes msg s u g z)
    (matchingEnv : Matching cd.chain (start msg s u g) z true)
    (paid : Paid (start msg s u g) z) : SameOutcome out z :=
  runs_refines_ethlib g hc env model eth matchingEnv paid

theorem no_oog_forgery_under_arbitrary_gas {msg : Msg} {z : Frame} (g : Nat)
    (hc : code = bytes msg.code) (env : Inputs cd (start (Meter := Nat) msg s u g))
    (eth : Executes msg s u g z)
    (matchingEnv : Matching cd.chain (start msg s u g) z false)
    (guarded : Discipline (start msg s u g) z)
    (covered : Covered cd.chain (start msg s u g) z)
    (success : z.error = none) (aligned : z.output.size % 32 = 0) :
    Runs cd code (.returns (words z.output)) :=
  no_oog_forgery g hc env eth matchingEnv guarded covered success aligned

theorem runs_refines_ethlib_glamsterdam
    {msg : Glamsterdam.Msg} {z : Glamsterdam.Frame} (g : Nat)
    (hc : code = bytes msg.code) (env : Inputs cd (start (Meter := StateGasMeter) msg s u g))
    (model : Runs cd code out) (eth : Executes msg s u g z)
    (matchingEnv : Matching cd.chain (start msg s u g) z true)
    (paid : Paid (start msg s u g) z) : SameOutcome out z :=
  runs_refines_ethlib g hc env model eth matchingEnv paid

theorem no_oog_forgery_under_arbitrary_gas_glamsterdam
    {msg : Glamsterdam.Msg} {z : Glamsterdam.Frame} (g : Nat)
    (hc : code = bytes msg.code) (env : Inputs cd (start (Meter := StateGasMeter) msg s u g))
    (eth : Executes msg s u g z)
    (matchingEnv : Matching cd.chain (start msg s u g) z false)
    (guarded : Discipline (start msg s u g) z)
    (covered : Covered cd.chain (start msg s u g) z)
    (success : z.error = none) (aligned : z.output.size % 32 = 0) :
    Runs cd code (.returns (words z.output)) :=
  no_oog_forgery g hc env eth matchingEnv guarded covered success aligned

/-- The standard generated bytecode statement suffices at every gas limit.
    A successful frame implies the entry succeeded with the returned words. -/
theorem verified_bytecode (entry : Call → May (List Nat))
    (bytecode : ∀ data, Runs data code (Outcome.of (entry data))) (g : Nat)
    (hc : code = bytes msg.code) (env : Inputs cd (start (Meter := Meter) msg s u g))
    (eth : Executes msg s u g z)
    (matchingEnv : Matching cd.chain (start (Meter := Meter) msg s u g) z false)
    (guarded : Discipline (start (Meter := Meter) msg s u g) z) (success : z.error = none) :
    ∃ ws, entry cd = .ok ws ∧ Runs cd code (.returns ws) ∧ bytes z.output = wordsBytes ws := by
  have hr := bytecode cd
  have ho := successful_run_agrees g hc env hr eth matchingEnv guarded success
  cases he : entry cd with
  | ok ws =>
    rw [he] at hr ho
    exact ⟨ws,rfl,hr,ho.output⟩
  | error err =>
    rw [he] at ho
    have bad := ho.error
    rw [success] at bad
    cases bad

end Osaka
