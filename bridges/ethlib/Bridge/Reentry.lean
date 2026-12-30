/- From a postcondition over allowed answers to EthLib. `Agree.wp` moves it
   to a frame whose answers are EthLib's own. The rest proves what those
   answers are: a contract that keeps its side of a lock or of an invariant
   gets it from every callee, however deep it calls back.

   A SELFDESTRUCT keeps code and storage until the transaction ends. What is
   deleted then is outside of a message. The balance of the contract is not
   covered, since anyone can raise it. -/
import Bridge.StateRun
import Bridge.Inner
import Tarn.Tx.GhostProof

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx
open Tarn hiding Address U256 Bytes32

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

/-- The frame `z` of the account `a` ended as this path of the tree does. -/
def Ended (a : Address) (z : Evm fork Meter) : Resolved → Prop
  | .returns ws s => SameOutcome (.returns ws) z ∧ World a s z.state z.substate
  | .raw bs s => SameOutcome (.raw bs) z ∧ World a s z.state z.substate
  | .reverts bs => SameOutcome (.reverts bs) z
  | .halts => z.error ≠ none
  | .destroys to s => Destroyed a to s z

def Holds (post : Resolved → Prop) (z : Evm fork Meter) : Prop :=
  ∃ x, post x ∧ Ended z.message.currentTarget z x

/-- The steps of a frame, whatever it calls. -/
inductive Reach : Evm fork Meter → Evm fork Meter → Prop where
  | refl {e : Evm fork Meter} : Reach e e
  | next {e f z : Evm fork Meter} (live : e.running = true)
      (hs : EthLib.Execution.Evm.step fork e = .ok (.next f)) (tail : Reach f z) : Reach e z
  | child {e c child f z : Evm fork Meter} {msg k} (live : e.running = true)
      (hs : EthLib.Execution.Evm.step fork e = .ok (.child c msg k)) (body : ChildRun c msg child)
      (back : k child = .ok f) (tail : Reach f z) : Reach e z

theorem Reach.trans {e f z : Evm fork Meter} (h : Reach e f) (g : Reach f z) : Reach e z := by
  induction h with
  | refl => exact g
  | next live hs _ ih => exact .next live hs (ih g)
  | child live hs body back _ ih => exact .child live hs body back (ih g)

theorem Quiet.reach {e f : Evm fork Meter} (h : Quiet e f) : Reach e f := by
  induction h with
  | refl => exact .refl
  | next live hs _ ih => exact .next live hs ih
  | child live hs _ _ body back _ ih => exact .child live hs body back ih

theorem Reach.sent {e f c : Evm fork Meter} {msg : Message fork} (h : Reach e f)
    (s : Sent f c msg) : Sent e c msg := by
  induction h with
  | refl => exact s
  | next live hs _ ih => exact .next live hs (ih s)
  | child live hs body back _ ih => exact .later live hs body back (ih s)

theorem Reach.keeps {e f : Evm fork Meter} {b : Address} (h : Reach e f) :
    f.message = e.message ∧ (Occupied b e.state → Occupied b f.state) := by
  induction h with
  | refl => exact ⟨rfl,id⟩
  | next _ hs _ ih =>
    rcases step_cases hs with ⟨_,_,eq,m,_⟩ | ⟨_,_,_,eq,_⟩ <;> cases eq
    exact ⟨ih.1.trans m.msg,ih.2 ∘ m.state.occupied⟩
  | child _ hs body back _ ih =>
    rcases step_cases hs with ⟨_,_,eq,_⟩ | ⟨_,_,_,eq,m⟩ <;> cases eq
    obtain ⟨st,hm,_⟩ := m.returns back
    exact ⟨ih.1.trans (hm.trans m.moves.msg),fun o => ih.2 (st ▸ child_occupied body (m.spares o))⟩

private theorem Went.reach {kind : CallKind} {e f : Evm fork Meter} {o : Operands} {w : Option (Evm fork Meter)}
    (live : e.running = true) (g : Went kind e f o w) : Reach e f := by
  cases g with
  | refused hs => exact .next live hs .refl
  | ran hs _ body back => exact .child live hs body back .refl

private theorem Made.reach {e f : Evm fork Meter} {o : Making} {w} (live : e.running = true)
    (g : Made e f o w) : Reach e f := by
  cases g with
  | refused hs => exact .next live hs .refl
  | ran hs _ body back => exact .child live hs body back .refl

theorem Answered.reach {s : Own} {e f : Evm fork Meter} {q : Question} {ans : q.Answer}
    (h : Answered s e f q ans) : Reach e f := by
  obtain ⟨live,h⟩ := h
  cases q <;> try contradiction
  case gas => exact .next live h.2.1 .refl
  case balance => exact .next live h.2.1 .refl
  case codeSize => exact .next live h.2.1 .refl
  case codeHash => exact .next live h.2.1 .refl
  case code => exact .next live h.2.1 .refl
  case create => obtain ⟨_,⟨_,_,_,g,_⟩,_⟩ := h; exact g.reach live
  all_goals
    obtain ⟨w,⟨_,o,g,_⟩,_⟩ := h
    exact g.reach live

/-- The postcondition holds where the frame ends, if every answer it got is
    allowed. An answer comes with a frame that the run passes. -/
theorem Agree.wp_along {e z : Evm fork Meter} {r : Run} {allowed : Allowed} {post : Resolved → Prop}
    (ag : Agree e z r) (h : r.wp allowed post)
    (env : ∀ a f q ans s, Reach e a → World e.message.currentTarget s a.state a.substate →
      Answered s a f q ans → allowed q s ans) : Holds post z := by
  induction r generalizing e with
  | ask q s k ih =>
    obtain ⟨a,f,ans,path,w,answered,msg,rest⟩ := ag
    refine ih ans rest (h ans (env a f q ans s path.reach w answered)) ?_
    intro a' f' q' ans' s' reach w'
    exact env a' f' q' ans' s' (path.reach.trans (answered.reach.trans reach)) (msg ▸ w')
  | pure ws s => exact ⟨_,h,ag.2.1,ag.2.2.2 ▸ ag.2.2.1⟩
  | raw bs s => exact ⟨_,h,ag.2.1,ag.2.2.2 ▸ ag.2.2.1⟩
  | reverts bs => exact ⟨_,h,ag.2⟩
  | halts => exact ⟨_,h,ag.2⟩
  | destroys to s => exact ⟨_,h,ag.2.2 ▸ ag.2.1⟩

theorem Agree.wp {e z : Evm fork Meter} {r : Run} {allowed : Allowed} {post : Resolved → Prop}
    (ag : Agree e z r) (h : r.wp allowed post)
    (env : ∀ (a f : Evm fork Meter) q ans s, Answered s a f q ans → allowed q s ans) : Holds post z :=
  ag.wp_along h fun a f q ans s _ _ answered => env a f q ans s answered

/-- The gas that a frame holds never rises along it, calls that return some
    included. From Glamsterdam it is the gas left with the state gas paid from
    it, so the gas left can rise where such a payment comes back. -/
theorem Reach.gas {e f : Evm fork Meter} (h : Reach e f) :
    GasMeter.gasHeld f.gas ≤ GasMeter.gasHeld e.gas := by
  induction h with
  | refl => exact Nat.le_refl _
  | next live hs _ ih => exact Nat.le_trans ih (next_gas live hs)
  | child live hs body back _ ih => exact Nat.le_trans ih (back_gas live hs body back)

/-- `Agree.wp_along` with a ghost state. `I` ties it to the frame, along the
    steps between two questions as well. -/
theorem Agree.wp_tracked {σ : Type} {T : Tracked σ} {g : σ} (I : σ → Evm fork Meter → Prop)
    {e z : Evm fork Meter} {r : Run}
    {post : Resolved → Prop} (ag : Agree e z r) (h : Run.wpAlong T g r post) (start : I g e)
    (along : ∀ {g a b}, I g a → Reach a b → I g b)
    (env : ∀ g a f q ans s, Reach e a → World e.message.currentTarget s a.state a.substate →
      I g a → Answered s a f q ans → T.allowed g q s ans ∧ I (T.next g q ans) f) : Holds post z := by
  induction r generalizing e g with
  | ask q s k ih =>
    obtain ⟨a,f,ans,path,w,answered,msg,rest⟩ := ag
    have ok := env g a f q ans s path.reach w (along start path.reach) answered
    refine ih ans rest (h ans ok.1) ok.2 ?_
    intro g' a' f' q' ans' s' reach w'
    exact env g' a' f' q' ans' s' (path.reach.trans (answered.reach.trans reach)) (msg ▸ w')
  | pure ws s => exact ⟨_,h,ag.2.1,ag.2.2.2 ▸ ag.2.2.1⟩
  | raw bs s => exact ⟨_,h,ag.2.1,ag.2.2.2 ▸ ag.2.2.1⟩
  | reverts bs => exact ⟨_,h,ag.2⟩
  | halts => exact ⟨_,h,ag.2⟩
  | destroys to s => exact ⟨_,h,ag.2.2 ▸ ag.2.1⟩

/-- The frame has no more gas than the reading that the ghost state keeps. -/
private def Under (g : Unit × Option Nat) (e : Evm fork Meter) : Prop :=
  GasMeter.gasHeld e.gas < W ∧ ∀ last, g.2 = some last → GasMeter.gasHeld e.gas ≤ last

private theorem Under.along {g : Unit × Option Nat} {a b : Evm fork Meter} (h : Under g a)
    (r : Reach a b) : Under g b :=
  ⟨Nat.lt_of_le_of_lt r.gas h.1,fun last e => Nat.le_trans r.gas (h.2 last e)⟩

variable {allowed : Allowed} {post : Resolved → Prop}

/-- A reading of GAS is a word, and at most `n`. -/
def Reads (n : Nat) : Allowed
  | .gas, _, a => a < W ∧ a ≤ n
  | _, _, _ => True

/-- No reading of GAS is above the gas that the frame started with. -/
theorem Agree.wp_gas {e z : Evm fork Meter} {r : Run} {n : Nat} (ag : Agree e z r)
    (small : GasMeter.gasHeld e.gas < W) (most : GasMeter.gasHeld e.gas ≤ n)
    (h : r.wp (fun q s a => allowed q s a ∧ Reads n q s a) post)
    (env : ∀ a f q ans s, Reach e a → World e.message.currentTarget s a.state a.substate →
      Answered s a f q ans → allowed q s ans) : Holds post z := by
  refine ag.wp_along h fun a f q ans s reach w answered => ⟨env a f q ans s reach w answered,?_⟩
  cases q <;> try trivial
  have low := (reach.trans answered.reach).gas
  cases answered.2.2.2
  have left := LawfulGasMeter.gasLeft_le_gasHeld f.gas
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_trans left low) small,Nat.le_trans (Nat.le_trans left low) most⟩

/-- A frame that starts with a word of gas answers as `GasFalls` says, beside
    what else its answers are known to keep. From Glamsterdam that needs a run
    that pays no state gas from its execution gas (`unspilt`). -/
theorem Agree.wp_falls {e z : Evm fork Meter} {r : Run} (ag : Agree e z r)
    (small : GasMeter.gasHeld e.gas < W)
    (h : Run.wpAlong ((Tracked.of allowed).both GasFalls) ((),none) r post)
    (env : ∀ a f q ans s, Reach e a → World e.message.currentTarget s a.state a.substate →
      Answered s a f q ans → allowed q s ans)
    (unspilt : ∀ a, Reach e a → GasMeter.gasHeld a.gas = GasMeter.gasLeft a.gas := by
      exact fun _ _ => rfl) : Holds post z := by
  refine ag.wp_tracked Under h ⟨small,fun _ e => nomatch e⟩ Under.along ?_
  intro g a f q ans s reach w under answered
  have after := under.along answered.reach
  have ok := env a f q ans s reach w answered
  cases q
  case gas =>
    have same := unspilt f (reach.trans answered.reach)
    cases answered.2.2.2
    exact ⟨⟨ok,same ▸ after⟩,after.1,fun _ e => Nat.le_of_eq (same.trans (Option.some.inj e))⟩
  all_goals exact ⟨⟨ok,trivial⟩,after⟩

/-- The same for `GasBound`. -/
theorem Agree.wp_bound {e z : Evm fork Meter} {r : Run} (ag : Agree e z r)
    (small : GasMeter.gasHeld e.gas < W)
    (h : Run.wpAlong ((Tracked.of allowed).both GasBound) ((),none) r post)
    (env : ∀ a f q ans s, Reach e a → World e.message.currentTarget s a.state a.substate →
      Answered s a f q ans → allowed q s ans)
    (unspilt : ∀ a, Reach e a → GasMeter.gasHeld a.gas = GasMeter.gasLeft a.gas := by
      exact fun _ _ => rfl) : Holds post z := by
  refine ag.wp_tracked Under h ⟨small,fun _ e => nomatch e⟩ Under.along ?_
  intro g a f q ans s reach w under answered
  have after := under.along answered.reach
  have ok := env a f q ans s reach w answered
  cases q
  case gas =>
    have same := unspilt f (reach.trans answered.reach)
    cases answered.2.2.2
    refine ⟨⟨ok,same ▸ after⟩,after.1,fun first e => ?_⟩
    cases known : g.2 with
    | none =>
      simp only [Tracked.both,GasBound,known,Option.getD_none,Option.some.injEq] at e
      exact Nat.le_of_eq (same.trans e)
    | some b =>
      simp only [Tracked.both,GasBound,known,Option.getD_some,Option.some.injEq] at e
      exact e ▸ after.2 b known
  all_goals exact ⟨⟨ok,trivial⟩,after⟩

theorem Unmoved.same {a : Address} {t p : TransactionState} (h : Unmoved a t p) :
    Own.Same (seen a t) (seen a p) := by
  constructor <;> intro k _
  · change (p.getStorage a _).toNat % W = (t.getStorage a _).toNat % W; rw [h.slot]
  · change (p.getTransientStorage a _).toNat % W = (t.getTransientStorage a _).toNat % W; rw [h.temp]

/-- A run cut at its questions, with `P` at each. No other open call is in it. -/
inductive Cut (P : Evm fork Meter → Prop) : Evm fork Meter → Evm fork Meter → Prop where
  | last {e z : Evm fork Meter} (path : Quiet e z) : Cut P e z
  | ask {e a f z : Evm fork Meter} {s q ans} (path : Quiet e a) (here : P a) (answered : Answered s a f q ans)
      (tail : Cut P f z) : Cut P e z

theorem Agree.cut {I : Own → Prop} (same : ∀ {s t}, Own.Same s t → I s → I t) {e z : Evm fork Meter} {r : Run}
    (ag : Agree e z r) (asks : r.allAsks fun _ s => I s) :
    Cut (fun a => I (seen e.message.currentTarget a.state)) e z := by
  induction r generalizing e with
  | ask q s k ih =>
    obtain ⟨a,f,ans,path,w,answered,msg,rest⟩ := ag
    exact .ask path (same w.same asks.1) answered (msg ▸ ih ans rest (asks.2 ans))
  | _ => exact .last ag.1

theorem unmoved_of_same {a : Address} {t p : TransactionState}
    (h : Own.Same (seen a t) (seen a p)) : Unmoved a t p := by
  have key (q : Bytes32) : ∃ n, n < W ∧ U256.toBeBytes (BitVec.ofNat 256 n) = q := by
    obtain ⟨n,hn⟩ := topic q
    refine ⟨n % W,Nat.mod_lt _ (by decide),?_⟩
    rw [← hn]; congr 1
    exact BitVec.eq_of_toNat_eq (by simp [W])
  have word {x y : U256} (h : x.toNat % W = y.toNat % W) : x = y := by
    rw [Nat.mod_eq_of_lt (show _ < W from x.isLt),Nat.mod_eq_of_lt (show _ < W from y.isLt)] at h
    exact BitVec.eq_of_toNat_eq h
  constructor <;> intro q <;> obtain ⟨n,lt,rfl⟩ := key q
  · exact word (h.slot n lt)
  · exact word (h.temp n lt)

/-- A family of facts about the storage of an account, and one about the
    logs it adds. A lock needs a family, one member for each state. -/
structure Lasting {ι : Type} (J : ι → Own → Prop) (L : List Tarn.Tx.Log → Prop) : Prop where
  same : ∀ {i s t}, Own.Same s t → J i s → J i t
  none : L []
  both : ∀ {l m}, L l → L m → L (l ++ m)
  alike : ∀ {a l m}, l.map (emitted a) = m.map (emitted a) → L l → L m

/-- A call that starts with `J i` comes back with it. The two calls that
    share storage may do anything. -/
def Honours {ι : Type} (J : ι → Own → Prop) (L : List Tarn.Tx.Log → Prop) : Allowed := fun q s a =>
  q.sharesStorage = true ∨ ∀ i, J i s → ∀ st added, q.brings a = some (st,added) →
    J i (s.afterCall st added) ∧ L added

/-- A message runs `code`, in an environment that the model can state, that
    the bytecode theorem covers (`fits`) and that has the assumptions of
    `no_oog_forgery`. A contract with immutables reads
    its own code, and its theorem holds where `codeAt` has that code. -/
def Faithful (fits : TxCall → Prop) (code : List Nat) (c : Evm fork Meter) (msg : Message fork) : Prop :=
  precompileAddress fork msg = none ∧ code = bytes msg.code ∧ ∀ s, Enters c msg s →
    ∃ cd : TxCall, Env cd s ∧ fits cd ∧ ∀ z, RunsFrame s z →
      Matches cd.chain s z false ∧ Discipline s z ∧ SmallInit s z

variable {ι : Type} {b : Address} {J : ι → Own → Prop} {L : List Tarn.Tx.Log → Prop}
  {code : List Nat} {entry : TxCall → Own → Run} {fits : TxCall → Prop}

private def Held' (b : Address) (J : ι → Own → Prop) (i : ι) (t : TransactionState) : Prop := J i (seen b t)
private def Adds (b : Address) (L : List Tarn.Tx.Log → Prop) (l : List EthLib.Execution.Blocks.Log) : Prop :=
  ∃ added, added.map (emitted b) = l.map observed ∧ L added

private theorem Lasting.rule (h : Lasting J L) : Rule b (Held' b J) (Adds b L) where
  same un := h.same un.same
  none := ⟨[],rfl,h.none⟩
  both := fun ⟨a,ha,la⟩ ⟨c,hc,lc⟩ => ⟨a ++ c,by rw [List.map_append,List.map_append,ha,hc],h.both la lc⟩

/-- If each message below keeps `J`, so does the answer to a question. -/
private theorem honoured (lasting : Lasting J L) {s : Own} {a f : Evm fork Meter} {q : Question} {ans : q.Answer}
    (self : a.message.currentTarget = b) (alive : Occupied b a.state)
    (w : World b s a.state a.substate) (answered : Answered s a f q ans)
    (below : ∀ {c msg child}, Sent a c msg → ChildRun c msg child →
      (Aimed b c msg ∨ msg.currentTarget ≠ b) → Fixes b (Held' b J) (Adds b L) c msg child) :
    Honours J L q s ans := by
  have after := answered.reach.keeps (b := b)
  obtain ⟨live,answered⟩ := answered
  cases q <;> try contradiction
  case callcode => exact .inl rfl
  case delegate => exact .inl rfl
  case gas => exact .inr fun _ _ _ _ h => by cases h
  case balance => exact .inr fun _ _ _ _ h => by cases h
  case codeSize => exact .inr fun _ _ _ _ h => by cases h
  case codeHash => exact .inr fun _ _ _ _ h => by cases h
  case code => exact .inr fun _ _ _ _ h => by cases h
  case static => exact .inr fun _ _ _ _ h => by cases h
  case create =>
    refine .inr fun i hi st added h => ?_
    cases ans with
    | failed => cases h
    | ok addr st' added' =>
      cases h
      obtain ⟨child,⟨_,_,o,went,_⟩,replied⟩ := answered
      cases went with
      | refused => cases replied
      | @ran c msg k child hs starts body back =>
        obtain ⟨good,_,w'⟩ := replied
        rw [after.1,self] at w'
        have other : msg.currentTarget ≠ b := fun eq => starts.free (eq ▸ alive)
        have kept := starts.state.kept alive
        have first : Held' b J i c.state := lasting.same (w.same.trans kept.toUnmoved.same) hi
        obtain ⟨kept,logs⟩ := below (.here live hs) body (.inr other) ⟨kept.occupied,fun _ => other⟩ i first
        obtain ⟨more,hm,lm⟩ := logs good
        obtain ⟨state,_,_,logs,_⟩ := starts.returns back
        refine ⟨lasting.same w'.same.symm (state ▸ kept),lasting.alike (a := b) ?_ lm⟩
        have all := w'.logs
        have old := w.logs
        unfold own at all old hm
        rw [logs,good] at all
        simp only [Own.afterCall,Option.isNone_none,ite_true,Array.toList_append,List.filter_append,
          List.map_append,starts.logs,old] at all
        exact hm.trans (List.append_cancel_left all).symm
  case call =>
    refine .inr fun i hi st added h => ?_
    cases ans with
    | failed => cases h
    | ok d st' added' =>
      cases h
      obtain ⟨child,⟨_,o,went,_⟩,replied⟩ := answered
      cases went with
      | refused => cases replied
      | @ran c msg k child hs launch body back =>
        obtain ⟨good,_,w'⟩ := replied
        rw [after.1,self] at w'
        have aim : Aimed b c msg ∨ msg.currentTarget ≠ b := by
          by_cases eq : msg.currentTarget = b
          · exact .inl ⟨eq,.call,a,k,o,launch,.inl rfl⟩
          · exact .inr eq
        have spares : Spares b msg c.state := ⟨alive.of_world launch.held.state,fun none => by
          rw [launch.target] at none; cases none⟩
        have first : Held' b J i c.state :=
          lasting.same (w.same.trans (Unmoved.of_world launch.held.state).same) hi
        obtain ⟨kept,logs⟩ := below (.here live hs) body aim spares i first
        obtain ⟨more,hm,lm⟩ := logs good
        obtain ⟨state,_,_,logs,_⟩ := launch.returns back
        refine ⟨lasting.same w'.same.symm (state ▸ kept),lasting.alike (a := b) ?_ lm⟩
        have all := w'.logs
        have old := w.logs
        unfold own at all old hm
        rw [logs,good] at all
        simp only [Own.afterCall,Option.isNone_none,ite_true,Array.toList_append,List.filter_append,
          List.map_append,launch.held.logs,old] at all
        exact hm.trans (List.append_cancel_left all).symm

/-- A message to the contract itself, given the messages below it. -/
private theorem self_fixes [Apart fork b] (lasting : Lasting J L)
    (runs : ∀ cd s, fits cd → Tarn.Tx.Runs cd s code (entry cd s))
    (obeys : ∀ cd s i, J i s → s.logs = [] →
      (entry cd s).wp (Honours J L) (Leaves fun t => J i t ∧ L t.logs))
    {c child : Evm fork Meter} {msg : Message fork} (run : ChildRun c msg child) (aim : Aimed b c msg)
    (faithful : Faithful fits code c msg)
    (below : ∀ {s c' msg' child'}, Enters c msg s → Sent s c' msg' → ChildRun c' msg' child' →
      (Aimed b c' msg' ∨ msg'.currentTarget ≠ b) → Fixes b (Held' b J) (Adds b L) c' msg' child') :
    Fixes b (Held' b J) (Adds b L) c msg child := by
  intro spares i hi
  obtain ⟨self,kind,e,k,o,launch,_⟩ := aim
  obtain ⟨ordinary,same,env⟩ := faithful
  cases child_ends run with
  | failed bad state => exact ⟨lasting.rule.same (.of_world state) hi,fun ok => absurd ok bad⟩
  | create none => rw [launch.target] at none; cases none
  | @call p v z target opens serves good eq =>
    subst eq
    rcases serves with ⟨_,ex⟩ | ⟨_,_,_,bad⟩
    case inr => exact absurd ordinary bad
    have enters : Enters c msg (start msg p v msg.gas) := .call target ordinary opens
    have loop : RunsFrame (start msg p v msg.gas) child := ⟨msg.gas,start_held ..,ex⟩
    obtain ⟨cd,env,fit,rest⟩ := env _ enters
    obtain ⟨matching,guarded,small⟩ := rest _ loop
    have : Apart fork msg.currentTarget := self ▸ inferInstance
    obtain ⟨alive,un⟩ := opens.all.2 spares.1
    have quiet : own msg.currentTarget v = [] := fresh_logs opens
    have world : World msg.currentTarget (seen b p) p v := by
      rw [← self]; exact World.of_seen (l := []) (by rw [quiet]; rfl)
    have agree := no_oog_forgery
      (⟨same,env,world,ex,matching,self ▸ alive⟩ : Execution cd (seen b p) code msg p v msg.gas child false)
      (runs cd (seen b p) fit) small guarded good
    obtain ⟨x,hx,ended⟩ := agree.wp_along (obeys cd _ i (lasting.rule.same un hi) rfl) (by
      intro a f q ans s reach w answered
      have keep := reach.keeps (b := b)
      exact honoured lasting ((congrArg (·.currentTarget) keep.1).trans self) (keep.2 alive)
        (self ▸ w) answered fun sent => below enters (reach.sent sent))
    rw [run_message loop] at ended
    change Ended msg.currentTarget child x at ended
    rw [self] at ended
    cases x with
    | returns ws s | raw bs s =>
      exact ⟨lasting.same ended.2.same hx.1,fun _ => ⟨s.logs,ended.2.logs,hx.2⟩⟩
    | reverts bs => have bad := ended.error; rw [good] at bad; cases bad
    | halts => exact absurd good ended
    | destroys to s => exact ⟨lasting.same ended.same hx.1,fun _ => ⟨s.logs,ended.logs,hx.2⟩⟩

/-- Whoever sends the message, and however deep it calls back, `J` lasts.
    Every message to the contract inside of it runs the proved code. -/
theorem lasts [Apart fork b] (lasting : Lasting J L) (runs : ∀ cd s, fits cd → Tarn.Tx.Runs cd s code (entry cd s))
    (obeys : ∀ cd s i, J i s → s.logs = [] →
      (entry cd s).wp (Honours J L) (Leaves fun t => J i t ∧ L t.logs))
    {c child : Evm fork Meter} {msg : Message fork} (run : ChildRun c msg child)
    (faithful : ∀ {c' msg'}, Inner c msg c' msg' → Aimed b c' msg' → Faithful fits code c' msg')
    (aim : Aimed b c msg ∨ msg.currentTarget ≠ b) (spares : Spares b msg c.state) :
    ∀ i, J i (seen b c.state) → J i (seen b child.state) ∧ (child.error = none →
      ∃ added : List Tarn.Tx.Log, added.map (emitted b) = (own b child.substate).map observed ∧ L added) :=
  all_fix lasting.rule (fun run aim gen below => self_fixes lasting runs obeys run aim gen below)
    run faithful aim spares

/-- The states of a contract whose lock is taken. -/
private abbrev Taken (lock : Nat) := {s : Own // s.temp lock % W = 1}

private theorem locked_lasting (lock : Nat) :
    Lasting (fun (i : Taken lock) s => Own.Same i.1 s) (· = []) where
  same h k := k.trans h
  none := rfl
  both := fun h k => by rw [h,k]; rfl
  alike := fun {_ l m} h eq => by subst eq; exact List.map_eq_nil_iff.mp h.symm

private theorem honours_locked {lock : Nat} {q : Question} {s : Own} {a : q.Answer}
    (plain : q.sharesStorage = false)
    (h : Honours (fun (i : Taken lock) s => Own.Same i.1 s) (· = []) q s a) : Locked lock q s a := by
  intro held st added eq
  rcases h with bad | h
  · rw [plain] at bad; cases bad
  · exact h ⟨s,held⟩ .refl st added eq

/-- The contract's side of a lock: entered while the word `lock` is 1, it
    changes nothing and logs nothing. It may assume the same of its calls,
    and it makes no DELEGATECALL or CALLCODE. -/
structure Locks (lock : Nat) (entry : TxCall → Own → Run) : Prop where
  plain : ∀ cd s, (entry cd s).allAsks fun q _ => q.sharesStorage = false
  held : ∀ cd s, s.temp lock % W = 1 → s.logs = [] →
    (entry cd s).wp (Locked lock) (Leaves fun t => Own.Same s t ∧ t.logs = [])

private theorem Locks.obeys {lock : Nat} (h : Locks lock entry) (small : lock < W) (cd : TxCall)
    (s : Own) (i : Taken lock) (same : Own.Same i.1 s) (logs : s.logs = []) :
    (entry cd s).wp (Honours (fun (i : Taken lock) s => Own.Same i.1 s) (· = []))
      (Leaves fun t => Own.Same i.1 t ∧ t.logs = []) := by
  have held : s.temp lock % W = 1 := (same.temp lock small).trans i.2
  refine Run.wp_mono (fun q s a h plain => honours_locked plain h) (fun x hx => ?_)
    (Run.wp_asks (h.plain cd s) (h.held cd s held logs))
  cases x <;> first | exact ⟨same.trans hx.1,hx.2⟩ | trivial

/-- While the lock is taken, no message changes the storage of the contract
    or logs in its name: not a call of the contract, and not a call of
    anyone who calls it back, at any depth. -/
theorem locked_sound [Apart fork b] {lock : Nat} (small : lock < W)
    (runs : ∀ cd s, fits cd → Tarn.Tx.Runs cd s code (entry cd s)) (locks : Locks lock entry)
    {c child : Evm fork Meter} {msg : Message fork} (run : ChildRun c msg child)
    (faithful : ∀ {c' msg'}, Inner c msg c' msg' → Aimed b c' msg' → Faithful fits code c' msg')
    (aim : Aimed b c msg ∨ msg.currentTarget ≠ b) (spares : Spares b msg c.state)
    (taken : (seen b c.state).temp lock % W = 1) :
    Unmoved b c.state child.state ∧ (child.error = none → own b child.substate = []) := by
  obtain ⟨same,logs⟩ := lasts (locked_lasting lock) runs (fun cd s i => locks.obeys small cd s i) run
    faithful aim spares ⟨_,taken⟩ .refl
  refine ⟨unmoved_of_same same,fun ok => ?_⟩
  obtain ⟨added,eq,none⟩ := logs ok
  subst none
  exact List.map_eq_nil_iff.mp eq.symm

/-- The frame of the contract itself, after EthLib set up its message. Its
    messages run the proved code when they come back to it. -/
structure Outer (fits : TxCall → Prop) (code : List Nat) (cd : TxCall) (s : Own) (msg : Message fork)
    (t : TransactionState)
    (u : Substate) (g : Nat) (z : Evm fork Meter) : Prop extends Execution cd s code msg t u g z false where
  guarded : Discipline (start (Meter := Meter) msg t u g) z
  covered : fits cd
  faithful : ∀ {c m c' m'}, Sent (start (Meter := Meter) msg t u g) c m → Inner c m c' m' →
    Aimed msg.currentTarget c' m' → Faithful fits code c' m'
  small : SmallInit (start (Meter := Meter) msg t u g) z := by exact SmallInit.osaka

private theorem outer_holds (lasting : Lasting J L)
    (runs : ∀ cd s, fits cd → Tarn.Tx.Runs cd s code (entry cd s))
    (obeys : ∀ cd s i, J i s → s.logs = [] →
      (entry cd s).wp (Honours J L) (Leaves fun t => J i t ∧ L t.logs))
    {cd : TxCall} {s : Own} {msg : Message fork} {t : TransactionState} {u : Substate} {g : Nat} {z : Evm fork Meter}
    [Apart fork msg.currentTarget]
    (ex : Outer fits code cd s msg t u g z) (good : z.error = none) {post : Resolved → Prop}
    (h : (entry cd s).wp (Honours J L) post) : Holds post z := by
  refine (no_oog_forgery ex.toExecution (runs cd s ex.covered) ex.small ex.guarded good).wp_along h ?_
  intro a f q ans s' reach w answered
  have keep := reach.keeps (b := msg.currentTarget)
  exact honoured lasting (congrArg (·.currentTarget) keep.1) (keep.2 ex.alive) w answered
    fun {c m child} sent body aim spares => lasts lasting runs obeys body
      (fun inner => ex.faithful (reach.sent sent) inner) aim spares

/-- What a source proves of a call under `Locked` holds of the EthLib frame
    that ran it, whoever it called. No assumption about a callee is left. -/
theorem locked_run {lock : Nat} (small : lock < W)
    (runs : ∀ cd s, fits cd → Tarn.Tx.Runs cd s code (entry cd s)) (locks : Locks lock entry)
    {cd : TxCall} {s : Own} {msg : Message fork} {t : TransactionState} {u : Substate} {g : Nat} {z : Evm fork Meter}
    [Apart fork msg.currentTarget]
    (ex : Outer fits code cd s msg t u g z) (good : z.error = none) {post : Resolved → Prop}
    (h : (entry cd s).wp (Locked lock) post) : Holds post z :=
  outer_holds (locked_lasting lock) runs (fun cd s i => locks.obeys small cd s i) ex good
    (Run.wp_mono (fun _ _ _ h plain => honours_locked plain h) (fun _ h => h)
      (Run.wp_asks (locks.plain cd s) h))

/-- An invariant of storage: every call that starts with it and does not fail
    ends with it, given that its own calls come back with it. -/
structure Keeps (I : Own → Prop) (entry : TxCall → Own → Run) : Prop where
  same : ∀ {s t}, Own.Same s t → I s → I t
  plain : ∀ cd s, (entry cd s).allAsks fun q _ => q.sharesStorage = false
  ends : ∀ cd s, I s → (entry cd s).wp (Preserves I) (Leaves I)

/-- One that also holds wherever the contract asks, so that a callee that
    comes in then finds it. -/
structure Invariant (I : Own → Prop) (entry : TxCall → Own → Run) : Prop extends Keeps I entry where
  asks : ∀ cd s, I s → (entry cd s).allAsks fun _ s => I s

private theorem keeps_lasting {I : Own → Prop} (h : Keeps I entry) :
    Lasting (fun (_ : Unit) => I) (fun _ => True) :=
  ⟨h.same,trivial,fun _ _ => trivial,fun _ _ => trivial⟩

private theorem honours_preserves {I : Own → Prop} {q : Question} {s : Own} {a : q.Answer}
    (plain : q.sharesStorage = false) (h : Honours (fun (_ : Unit) => I) (fun _ => True) q s a) :
    Preserves I q s a := by
  intro hi
  rcases h with bad | h
  · rw [plain] at bad; cases bad
  · unfold Own.after
    split
    · rename_i st added eq; exact (h () hi st added eq).1
    · exact hi

private theorem Keeps.weaken {I : Own → Prop} (h : Keeps I entry) {cd : TxCall} {s : Own}
    {post : Resolved → Prop} (w : (entry cd s).wp (Preserves I) post) :
    (entry cd s).wp (Honours (fun (_ : Unit) => I) (fun _ => True)) post :=
  Run.wp_mono (fun _ _ _ h plain => honours_preserves plain h) (fun _ h => h)
    (Run.wp_asks (h.plain cd s) w)

private theorem Keeps.obeys {I : Own → Prop} (h : Keeps I entry) (cd : TxCall) (s : Own)
    (_ : Unit) (hi : I s) (_ : s.logs = []) :
    (entry cd s).wp (Honours (fun (_ : Unit) => I) (fun _ => True)) (Leaves fun t => I t ∧ True) :=
  Run.wp_mono (fun _ _ _ h => h) (fun x hx => by cases x <;> first | exact ⟨hx,trivial⟩ | trivial)
    (h.weaken (h.ends cd s hi))

/-- Every message keeps the invariant, whoever sends it and at any depth. A
    message that fails puts back the state it started from. -/
theorem invariant_sound [Apart fork b] {I : Own → Prop} (runs : ∀ cd s, fits cd → Tarn.Tx.Runs cd s code (entry cd s))
    (inv : Keeps I entry) {c child : Evm fork Meter} {msg : Message fork} (run : ChildRun c msg child)
    (faithful : ∀ {c' msg'}, Inner c msg c' msg' → Aimed b c' msg' → Faithful fits code c' msg')
    (aim : Aimed b c msg ∨ msg.currentTarget ≠ b) (spares : Spares b msg c.state)
    (hi : I (seen b c.state)) : I (seen b child.state) :=
  (lasts (keeps_lasting inv) runs (fun cd s i => inv.obeys cd s i) run faithful aim spares () hi).1

/-- The invariant may be assumed of every answer in the contract's own frame. -/
theorem keeps_run {I : Own → Prop} (runs : ∀ cd s, fits cd → Tarn.Tx.Runs cd s code (entry cd s))
    (inv : Keeps I entry) {cd : TxCall} {s : Own} {msg : Message fork} {t : TransactionState}
    {u : Substate} {g : Nat} {z : Evm fork Meter} [Apart fork msg.currentTarget]
    (ex : Outer fits code cd s msg t u g z) (good : z.error = none)
    {post : Resolved → Prop} (h : (entry cd s).wp (Preserves I) post) : Holds post z :=
  outer_holds (keeps_lasting inv) runs (fun cd s i => inv.obeys cd s i) ex good (inv.weaken h)

/-- The invariant also holds in the frame of the contract wherever it asks,
    so a callee that enters the contract finds it. Only a run that commits is
    covered: one that fails may do so between two writes. -/
theorem invariant_run {I : Own → Prop} (runs : ∀ cd s, fits cd → Tarn.Tx.Runs cd s code (entry cd s))
    (inv : Invariant I entry) {cd : TxCall} {s : Own} {msg : Message fork} {t : TransactionState}
    {u : Substate} {g : Nat} {z : Evm fork Meter} [Apart fork msg.currentTarget]
    (ex : Outer fits code cd s msg t u g z) (good : z.error = none)
    (hi : I s) {post : Resolved → Prop} (h : (entry cd s).wp (Preserves I) post) :
    Holds post z ∧ Cut (fun a => I (seen msg.currentTarget a.state)) (start msg t u g) z :=
  ⟨keeps_run runs inv.toKeeps ex good h,
    (no_oog_forgery ex.toExecution (runs cd s ex.covered) ex.small ex.guarded good).cut inv.same
      (inv.asks cd s hi)⟩

/-- In a static frame an open call brings nothing: the account reads the same
    where the frame goes on, its balance included, and the call logged
    nothing. -/
theorem static_answer {s : Own} {a f : Evm fork Meter} {q : Question} {ans : q.Answer}
    (static : a.message.isStatic = true) (alive : Occupied a.message.currentTarget a.state)
    (w : World a.message.currentTarget s a.state a.substate) (answered : Answered s a f q ans) :
    World a.message.currentTarget s f.state f.substate := by
  obtain ⟨live,answered⟩ := answered
  have local_ {f} (hs : EthLib.Execution.Evm.step fork a = .ok (.next f)) :
      World a.message.currentTarget s f.state f.substate := by
    rcases step_cases hs with ⟨_,_,eq,_,held⟩ | ⟨_,_,_,eq,_⟩ <;> cases eq
    exact w.still (.of_world (held static).state) (held static).logs
  have call_ {kind o r} (g : Went kind a f o r) : World a.message.currentTarget s f.state f.substate := by
    cases g with
    | refused hs => exact local_ hs
    | @ran c m k child hs launch body back =>
      obtain ⟨st,_,_,logs,_⟩ := launch.returns back
      obtain ⟨still,none⟩ := call_static launch body (.inr static) alive
      refine w.still (st ▸ still) (logs.trans ?_)
      split
      · rename_i ok
        rw [none (by simpa using ok),launch.held.logs]; simp
      · exact launch.held.logs
  cases q <;> try contradiction
  case gas => exact local_ answered.2.1
  case balance => exact local_ answered.2.1
  case codeSize => exact local_ answered.2.1
  case codeHash => exact local_ answered.2.1
  case code => exact local_ answered.2.1
  case create => obtain ⟨_,⟨_,_,_,g,_⟩,_⟩ := answered; rw [g.dynamic] at static; cases static
  all_goals
    obtain ⟨_,⟨_,_,g,_⟩,_⟩ := answered
    exact call_ g

end Osaka.Tx
