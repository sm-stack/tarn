/- A one-word return join in the ordinary segment checker. Each incoming
   frame supplies its result to the same wvar. The continuation is checked
   once and may use only stock instructions. lift_exec threads Own through
   it unchanged, even when the incoming branches have different effects. -/
import Tarn.TxProto.IR
import Tarn.TxProto.Lift

namespace Tarn.TxProto.IR
open Kernel

-- A stock table cannot contain extension instructions. Project only the
-- control-flow skeleton and the return vocabulary. Even PUSH payloads may
-- change, so check each consumed instruction against the original bytes.
-- No execution of a replacement ADD is ever transported to the real code.
private def control (b : Nat) :=
  if 0x5f ≤ b ∧ b ≤ 0x7f ∨ b = 0x5b ∨ b = 0x57 ∨ b = 0x52 ∨ b = 0x20 ∨ b = 0xf3
  then b else 0x01

private theorem destinations (code : List Nat) (pc skip : Nat) :
    jumpdests (code.map control) pc skip = jumpdests code pc skip := by
  induction code generalizing pc skip with
  | nil => rfl
  | cons x xs ih =>
    cases skip with
    | succ => exact ih _ _
    | zero =>
      simp only [List.map_cons, jumpdests, ih]
      unfold control
      split
      · rfl
      · rename_i h
        rw [ite_eq_right (show x ≠ 0x5b from fun eq => h (.inr (.inl eq))),
          ite_eq_right (show ¬(0x5f ≤ x ∧ x ≤ 0x7f) from fun p => h (.inl p))]
        rfl

private def table : List Nat → Nat → Nat → Trie (Instr × Nat)
  | [], _, _ => .nil
  | _ :: rest, pc, n+1 => table rest (pc+1) n
  | op :: rest, pc, 0 =>
    match decode (op :: rest) with
    | some i => (table rest (pc+1) (i.2-1)).put (pc+1) pc i
    | none => table rest (pc+1) 0

def context (code : List Nat) : Ctx :=
  let ctrl := code.map control
  ⟨.node (some (.wvar 0)) .nil .nil, 1, table ctrl 0 0, code.length, ctrl, [0]⟩

-- Restrict the shared tail to straight-line, code-independent instructions.
-- In particular, neither CODECOPY nor a jump into the projected prefix is safe.
private def straight (code ctrl : List Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, pc =>
    let i := decode (drop pc code)
    decide (decode (drop pc ctrl) = i) &&
    match i with
    | some (.ret, _) => true
    | some (.jumpdest, len) | some (.push _, len) | some (.mstore, len) =>
      straight code ctrl n (pc + len)
    | _ => false

private theorem straight_exec {code ctrl : List Nat} {cd : Call} {n pc : Nat}
    (h : straight code ctrl n pc = true) (fuel : Nat) (st mem) :
    exec cd ctrl fuel ⟨pc,st,mem⟩ = exec cd code fuel ⟨pc,st,mem⟩ := by
  induction n generalizing pc fuel st mem with
  | zero => contradiction
  | succ n ih =>
    cases fuel with
    | zero => rfl
    | succ fuel =>
      rw [straight] at h
      obtain ⟨same, more⟩ := Bool.and_eq_true_iff.mp h
      simp only [exec, Tarn.step, of_decide_eq_true same]
      split at more
      · rename_i hi
        rw [hi]
        match st with
        | _ :: len :: _ => by_cases ok : len % 32 = 0 <;> simp only [execI, ok, ↓reduceIte]
        | [] | [_] => rfl
      · rename_i hi
        rw [hi]
        exact ih more fuel _ _
      · rename_i hi
        rw [hi]
        exact ih more fuel _ _
      · rename_i hi
        rw [hi]
        match st with
        | _ :: _ :: _ => exact ih more fuel _ _
        | [] | [_] => rfl
      · contradiction

def exitState (pc : Nat) : CState := ⟨pc, [.exact 0], []⟩

def last (code : List Nat) (pc steps : Nat) : Bool :=
  let c := context code
  tableOk c.table c.stop c.code 0 0 && c.dest pc &&
    straight code c.code steps pc && lastOk P c steps (exitState pc) []

private def bounded : Sym → Bool
  | .lit n => decide (n < W)
  | .arg _ | .slot .. | .temp .. | .mask _ | .add .. | .sub .. | .value | .calldataSize => true
  | .eq .. | .lt .. | .zero .. => true
  | _ => false

private theorem bounded_lt (e : Env) (v : Sym) (h : bounded v = true) : v.den e < W := by
  cases v <;> simp only [bounded, decide_eq_true_eq] at h <;> try contradiction
  · exact h
  · exact e.cd.toCall.word_lt _
  all_goals first | exact Nat.mod_lt _ (by decide) | rw [Sym.den]; split <;> decide

def exitCut (pc : Nat) (f : Frame) : Option Plan :=
  if f.pc < pc then none else some (match f.stack with
    | v :: _ => if f.joinOk { f with pc, stack := [v] } && bounded v then
        .ret f.own (some v) else .invalid
    | [] => .invalid)

private local instance : Modulus P := ⟨by decide, by decide⟩

private theorem checkedContext {code pc steps} (h : last code pc steps = true) :
    CtxOk [.wvar 0] (context code) :=
  ⟨rfl, (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1⟩

private theorem exit_sound {code pc steps} (h : last code pc steps = true)
    (e : Env) (f : Frame) (p : Plan) (eq : exitCut pc f = some p)
    {tail : Tail} (hr : p.Ready code tail e) :
    From e.cd code (f.den e) (p.den tail e) := by
  unfold exitCut at eq
  split at eq
  · contradiction
  cases eq
  revert hr
  split
  · rename_i v rest _
    split
    · rename_i good
      intro hr
      obtain ⟨joined, bound⟩ := Bool.and_eq_true_iff.mp good
      rw [Frame.join_sound e _ _ joined]
      have lt := bounded_lt e v bound
      have hc := checkedContext h
      have hm : StateOk P e.cd.toCall Kernel.noLoops { Kernel.noEnv with word := fun _ => v.den e } [.wvar 0]
          (exitState pc) ⟨pc, [v.den e], f.mem.den e⟩ :=
        ⟨rfl, ⟨⟨rfl, lt⟩, trivial⟩, memOk_nil' _⟩
      obtain ⟨fuel, exec⟩ := last_sound hc (Bool.and_eq_true_iff.mp h).2 hm
      rw [straight_exec (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2] at exec
      have run := lift_exec e.cd code (f.own.den e) fuel _ (e.replies f.retId) _ exec
      change From _ _ _ (.pure [v.den e % W] _)
      rw [Nat.mod_eq_of_lt lt, From]
      exact ⟨fuel, run⟩
    · exact fun hr => False.elim hr
  · exact fun hr => False.elim hr

-- Project just the two operands consumed by JUMPI. The remainder of
-- the frame (including the stack tail) is parametric in this rule.
private def operands (pc d : Nat) : CState := ⟨pc, [.lit d, .exact 0], []⟩

private def fork (c : Ctx) (go : Frame → Plan) (f : Frame) : Plan :=
  match f.stack with
  | .lit d :: v :: st =>
    if bounded v then
      match cforkVal P c 0 (operands f.pc d) with
      | some (yes, no) =>
        .branch v (go { f with pc := no.pc, stack := st }) (go { f with pc := yes.pc, stack := st })
      | none => .invalid
    else .invalid
  | _ => .invalid

private theorem liftJump {code pc len d v m} (cd : TxCall) (st mem own ret)
    (hi : decode (drop pc code) = some (.jumpi, len))
    (hc : decode (drop pc (context code).code) = some (.jumpi, len))
    (h : Tarn.step cd.toCall (context code).code ⟨pc, [d, v], mem⟩ = .next m) :
    TxProto.step cd code ⟨⟨pc, d :: v :: st, mem⟩, own, ret⟩ = .next ⟨⟨m.pc, st, mem⟩, own, ret⟩ := by
  simp only [Tarn.step, hc, execI] at h
  have dest : isDest (context code).code d = isDest code d := by
    simp only [isDest, context, destinations]
  rw [dest] at h
  simp only [TxProto.step, fetch, decodeAt, hi, execute, baseStep, baseRet, execI]
  split at h
  · rename_i hz
    cases h
    rw [ite_eq_left hz]
    rfl
  · rename_i hn
    rw [ite_eq_right hn]
    split at h
    · rename_i hd
      cases h
      rw [ite_eq_left hd]
      rfl
    · contradiction

private def Safe (code : List Nat) (tail : Tail) (go : Frame → Plan) :=
  ∀ e f, (go f).Ready code tail e → From e.cd code (f.den e) ((go f).den tail e)

private theorem fork_sound {code tail go} (hc : CtxOk [.wvar 0] (context code))
    (ih : Safe code tail go) (e : Env) (f : Frame) {len}
    (hi : (context code).instr f.pc = some (.jumpi, len))
    (real : decode (drop f.pc code) = some (.jumpi, len)) :
    (fork (context code) go f).Ready code tail e →
      From e.cd code (f.den e) ((fork (context code) go f).den tail e) := by
  unfold fork
  split
  · rename_i d v st hs
    split
    · rename_i bound
      split
      · rename_i yes no hf
        have hm : StateOk P e.cd.toCall Kernel.noLoops
            { Kernel.noEnv with word := fun _ => v.den e } [.wvar 0]
            (operands f.pc d) ⟨f.pc, [d, v.den e], f.mem.den e⟩ :=
          ⟨rfl, ⟨rfl, ⟨⟨rfl, bounded_lt e v bound⟩, trivial⟩⟩, memOk_nil' _⟩
        obtain ⟨m, step, chosen⟩ := cforkVal_sound hc hm hf
        have hl := liftJump e.cd (st.map (Sym.den e)) _ (f.own.den e) (e.replies f.retId)
          real (instr_decode hc hi) step
        have hframe : f.den e = ⟨⟨f.pc, d :: v.den e :: st.map (Sym.den e), f.mem.den e⟩,
            f.own.den e, e.replies f.retId⟩ := by rw [Frame.den, hs]; rfl
        rw [hframe]
        simp only [Plan.Ready, Plan.Needs, Plan.den, Plan.eval]
        rcases chosen with ⟨nz, h⟩ | ⟨z, h⟩
        · change v.den e ≠ 0 at nz
          rw [ite_eq_right nz, ite_eq_right nz]
          rw [h.1] at hl
          exact fun r => onward hl (ih e _ r)
        · change v.den e = 0 at z
          rw [ite_eq_left z, ite_eq_left z]
          rw [h.1] at hl
          exact fun r => onward hl (ih e _ r)
      · exact fun h => False.elim h
    · exact fun h => False.elim h
  · exact fun h => False.elim h

-- Each branch restarts a straight-line stateful segment. A prefix may
-- revert, but every successful arm must pass through the specified join.
private def cutAt (requireArm : Bool) (code : List Nat) (pc : Nat) (go : Frame → Plan) (f : Frame) : Option Plan :=
  let c := context code
  if f.pc < pc then
    match c.instr f.pc with
    | some (.jumpi, len) =>
      some (if decode (drop f.pc code) = some (.jumpi, len) then fork c go f else .invalid)
    | some (.ret, _) => some .invalid
    | _ => none
  else if requireArm then some .invalid else exitCut pc f

-- Individual certificates cover complete function bodies up to the
-- terminal join. They are independent of the table and all other arms.
abbrev Arm := Frame × Plan

def bodyCut (cursor : Cursor) (pc : Nat) (f : Frame) : Option Plan :=
  if f.pc < pc then
    if f.pc < cursor.pc ∨ cursor.bytes[f.pc - cursor.pc]? = some 0xf3 then some .invalid else none
  else exitCut pc f

def bodyPlan (code : List Nat) (pc : Nat) (f : Frame) : Plan :=
  let cursor := (Cursor.start code).advance f.pc
  walkRegion code cursor (bodyCut cursor pc) code.length f

def ArmOk (code : List Nat) (pc : Nat) (a : Arm) : Prop :=
  bodyPlan code pc a.1 = a.2

def lookupArm (f : Frame) : List Arm → Option Plan
  | [] => none
  | (a, p) :: rest => if f = a then some p else lookupArm f rest

private theorem lookup_sound {code pc steps arms}
    (h : last code pc steps = true) (hs : ∀ a ∈ arms, ArmOk code pc a)
    (tail : Tail) (e : Env) (f : Frame) (p : Plan) (eq : lookupArm f arms = some p) :
    p.Ready code tail e → From e.cd code (f.den e) (p.den tail e) := by
  have mem : (f, p) ∈ arms := by
    clear hs
    induction arms with
    | nil => contradiction
    | cons a as ih =>
      obtain ⟨g, q⟩ := a
      rw [lookupArm] at eq
      split at eq
      · cases eq
        subst g
        exact .head _
      · exact .tail _ (ih eq)
  have cert : bodyPlan code pc f = p := hs _ mem
  rw [← cert]
  apply walkRegion_sound ((Cursor.start_valid code).advance f.pc)
  intro e f p hp
  unfold bodyCut at hp
  split at hp
  · split at hp
    · cases hp
      exact fun h => False.elim h
    · contradiction
  · exact exit_sound h e f p hp

-- Only the dispatcher is walked here. A hit substitutes the certified
-- plan, guarded by equality of the entire symbolic frame.
def route (code : List Nat) (pc : Nat) (arms : List Arm) : Nat → Frame → Plan
  | 0, _ => .invalid
  | n+1, f =>
    match lookupArm f arms with
    | some p => p
    | none => walkRegion code (.start code) (cutAt (!arms.isEmpty) code pc (route code pc arms n)) code.length f

private theorem route_sound {code pc steps arms} (h : last code pc steps = true)
    (hs : ∀ a ∈ arms, ArmOk code pc a)
    (tail : Tail) (n : Nat) : Safe code tail (route code pc arms n) := by
  induction n with
  | zero => exact fun _ _ h => False.elim h
  | succ n ih =>
    intro e f
    rw [route]
    split
    · exact lookup_sound h hs tail e f _ ‹_›
    apply walkRegion_sound (Cursor.start_valid code)
    intro e f p hp
    unfold cutAt at hp
    dsimp only at hp
    split at hp
    · split at hp
      · rename_i len hi
        cases hp
        split
        · exact fork_sound (checkedContext h) ih e f hi ‹_›
        · exact fun h => False.elim h
      · cases hp
        exact fun h => False.elim h
      · contradiction
    · split at hp
      · cases hp
        exact fun h => False.elim h
      · exact exit_sound h e f p hp

def dispatchOk (code : List Nat) (pc : Nat) (arms : List Arm) (body : Ap) : Bool :=
  !arms.isEmpty && closed (plan body) && decide (route code pc arms code.length {pc := 0} = plan body)

theorem segmented {source : Tx (List Nat)} {body code pc steps arms}
    (eq : source = denote (plan body)) (endOk : last code pc steps = true)
    (hs : ∀ a ∈ arms, ArmOk code pc a) (ok : dispatchOk code pc arms body = true)
    (cd : TxCall) (pre : Own) : Runs cd pre code (source cd pre) := by
  rw [eq]
  let e := Env.start cd pre 0
  let tail : Tail := fun _ => .halts
  obtain ⟨closedOk, same⟩ := Bool.and_eq_true_iff.mp ok
  have hr := ready (Bool.and_eq_true_iff.mp closedOk).2 code tail e
  change From cd code (Frame.den e {pc := 0}) ((plan body).den tail e)
  rw [← of_decide_eq_true same] at hr ⊢
  exact route_sound endOk hs tail _ e _ hr

abbrev regions (code : List Nat) (pc : Nat) := route code pc []

def hasJoin : Ap → Bool
  | .word _ _ p | .req _ _ _ _ p => hasJoin p
  | .join .. => true
  | _ => false

def accepts (code : List Nat) (body : Ap) (cut : Option (Nat × Nat)) : Bool :=
  closed (plan body) && (hasJoin body == cut.isSome) &&
  match cut with
  | none => check code code.length {pc := 0} (plan body)
  | some (pc, steps) =>
    last code pc steps &&
    decide (regions code pc code.length {pc := 0} = plan body)

theorem verified {source : Tx (List Nat)} {body code cut}
    (eq : source = denote (plan body)) (ok : accepts code body cut = true)
    (cd : TxCall) (pre : Own) : Runs cd pre code (source cd pre) := by
  rw [eq]
  let e := Env.start cd pre 0
  let tail : Tail := fun _ => .halts
  have hr := ready (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1 code tail e
  change From cd code (Frame.den e {pc := 0}) ((plan body).den tail e)
  have h := (Bool.and_eq_true_iff.mp ok).2
  cases cut with
  | none => exact check_sound h tail e hr
  | some pair =>
    obtain ⟨pc, steps⟩ := pair
    obtain ⟨lastOk, accepted⟩ := Bool.and_eq_true_iff.mp h
    rw [← of_decide_eq_true accepted] at hr ⊢
    exact route_sound lastOk (arms := []) (by simp) tail _ e _ hr

end Tarn.TxProto.IR
