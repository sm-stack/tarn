/- Theorems to instantiate for a contract, from facts about its source. The
   first four take what a lock or an invariant asks of each method of the
   dispatch table, of `receive` and of `fallback`, and state the result of
   any call as bytes of output and EthLib state. The last two are for a
   factory that makes a child with CREATE2 and no value.

   What stays a premise, besides those facts, the source's own claim and the
   bytecode theorems (`runs`, `constructs`):

   - `ex` (`Started`): the frame is set up from the call and runs this code.
     `good`: it did not fail.
   - `back`, `carries`: a message to the contract runs its code (`Carries`).
   - `scanned`, `child`: the code passes the scan. One with a closed
     STATICCALL of anything but ecrecover does not, and then `Matches` and
     `Discipline` have to be given to `locked_run` of `Reentry` itself.
   - `native`, `signs`, `natives`: only for code that calls ecrecover
     (`calls`). The frame, and each one that comes back to the contract, finds
     the precompile at address 1 (`Native`), and the chain function answers as
     it does (`Signs`). From Glamsterdam on such code has to be `Modest` too,
     which only the scan without closed calls proves.
   - `blank`: where the scan lets an EXTCODECOPY pass (`copies`), the chain
     function of the call has no code at any address.
   - `covered`: the call meets the condition `fits` of the bytecode theorem,
     such as the account's code for immutables. `fit` gives it for the calls
     that come back.
   - `aim`, `spares` of the two `_sound` theorems: the message calls the
     contract or runs as another account (`Aimed`). The contract is there
     and the message does not create one at its address (`Spares`).
   - `makes`: what the child's constructor returns and stores when it is
     called without value on empty storage.
   - `real`: `keccak256 b ≠ EMPTY_CODE_HASH` for the bytes `b` of the child's
     runtime. EthLib takes an account with that hash for one without code.

   `create2_installs` and `factory_run` state the child's code and storage at
   `f.state`, right after CREATE2. They do not say that either is still so in
   `z.state`, where the call of the factory ends: the factory may call the
   child in between. The ether of the contract is not covered, and neither is
   what happens after the message, as the deletion of a contract at the end of
   its transaction. -/
import Bridge.Scan
import Tarn.Tx.Cases

namespace Osaka.Tx.Template
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx
open EthLib.Cryptography.Hash.Keccak (keccak256)
open Tarn hiding Address U256 Bytes32

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

variable {ms : List External.Method} {receive : Option External.Entry} {miss : External.Entry}
  {lock : Nat} {I : Own → Prop} {copies calls : Bool} {fits : TxCall → Prop} {code : List Nat}
  {cd : TxCall} {s : Own} {msg : Message fork} {t : TransactionState} {u : Substate} {g : Nat} {z : Evm fork Meter}

/-! ### From the methods to the entry

An entry without `receive` and `fallback` is one of these too, by
`External.dispatch_route`. -/

theorem locks (methods : ∀ m ∈ ms, ∀ xs, Locks lock fun cd => External.run (m.handler cd.toCall xs) cd)
    (empty : ∀ f, receive = some f → Locks lock f) (other : Locks lock miss) :
    Locks lock (External.route ms receive miss) where
  plain cd s := External.route_all (P := fun r => r.allAsks fun q _ => q.sharesStorage = false) (fun _ => trivial)
    (fun m mem xs => (methods m mem xs).plain cd s) (fun f h => (empty f h).plain cd s) (other.plain cd s)
  held cd s taken none := External.route_all
    (P := fun r => r.wp (Locked lock) (Leaves fun t => Own.Same s t ∧ t.logs = [])) (fun _ => trivial)
    (fun m mem xs => (methods m mem xs).held cd s taken none) (fun f h => (empty f h).held cd s taken none)
    (other.held cd s taken none)

theorem keeps (same : ∀ {s t}, Own.Same s t → I s → I t)
    (methods : ∀ m ∈ ms, ∀ xs, Keeps I fun cd => External.run (m.handler cd.toCall xs) cd)
    (empty : ∀ f, receive = some f → Keeps I f) (other : Keeps I miss) :
    Keeps I (External.route ms receive miss) where
  same := same
  plain cd s := External.route_all (P := fun r => r.allAsks fun q _ => q.sharesStorage = false) (fun _ => trivial)
    (fun m mem xs => (methods m mem xs).plain cd s) (fun f h => (empty f h).plain cd s) (other.plain cd s)
  ends cd s hi := External.route_all (P := fun r => r.wp (Preserves I) (Leaves I)) (fun _ => trivial)
    (fun m mem xs => (methods m mem xs).ends cd s hi) (fun f h => (empty f h).ends cd s hi) (other.ends cd s hi)

/-! ### A frame of the contract, and any message at all -/

/-- What `Holds` says where the source shows that a call can only return. -/
theorem returned {post : List Nat → Own → Prop} (ex : Started cd s code msg t u g z) (good : z.error = none)
    (h : Holds (fun | .returns out p => post out p | .raw .. | .destroys .. => False | .reverts _ | .halts => True) z) :
    ∃ out p, post out p ∧ SameOutcome (.returns out) z ∧ World msg.currentTarget p z.state z.substate := by
  obtain ⟨x,hx,ended⟩ := h
  rw [run_message ⟨g,start_held ..,ex.eth⟩] at ended
  cases x with
  | returns out p => exact ⟨out,p,hx,ended.1,ended.2⟩
  | reverts bs => have bad := ended.error; rw [good] at bad; cases bad
  | halts => exact absurd good ended
  | raw | destroys => cases hx

/-- A contract with a transient lock. What its source proves of a call under
    `Locked` holds where EthLib ends the call, whoever it called and however
    deep they called back. -/
theorem locked_run {post : List Nat → Own → Prop} [Modest fork Meter code] [Apart fork msg.currentTarget]
    (small : lock < W)
    (methods : ∀ m ∈ ms, ∀ xs, Locks lock fun cd => External.run (m.handler cd.toCall xs) cd)
    (empty : ∀ f, receive = some f → Locks lock f) (other : Locks lock miss)
    (runs : ∀ cd s, fits cd → Runs cd s code (External.route ms receive miss cd s))
    (fit : ∀ cd : TxCall, (copies = false → cd.chain.codeAt (cd.self % 2^160) = code) → fits cd)
    (scanned : Scanned copies code fork (calls := calls)) (blank : copies = true → ∀ a, cd.chain.codeAt a = [])
    (ex : Started cd s code msg t u g z) (covered : fits cd) (good : z.error = none)
    (back : ∀ {c m c' m'}, Sent (start (Meter := Meter) msg t u g) c m → Inner c m c' m' →
      Aimed msg.currentTarget c' m' → Carries code m')
    (source : Run.wp (Locked lock) (External.route ms receive miss cd s) fun
      | .returns out p => post out p | .raw .. | .destroys .. => False | .reverts _ | .halts => True)
    (native : calls = true → Native (start msg t u g) z := by nofun)
    (signs : calls = true → Signs cd.chain := by nofun)
    (natives : calls = true → ∀ {c m c' m'}, Sent (start (Meter := Meter) msg t u g) c m → Inner c m c' m' →
      Aimed msg.currentTarget c' m' → Natives c' m' := by nofun) :
    ∃ out p, post out p ∧ SameOutcome (.returns out) z ∧ World msg.currentTarget p z.state z.substate :=
  returned ex good (Tx.locked_run small runs (locks methods empty other)
    (ex.outer scanned blank fit covered back native signs natives) good source)

/-- While the lock is taken, no message changes the storage of the contract
    or logs in its name, whoever sends it. -/
theorem locked_sound {b : Address} {c child : Evm fork Meter} [Modest fork Meter code] [Apart fork b]
    (small : lock < W)
    (methods : ∀ m ∈ ms, ∀ xs, Locks lock fun cd => External.run (m.handler cd.toCall xs) cd)
    (empty : ∀ f, receive = some f → Locks lock f) (other : Locks lock miss)
    (runs : ∀ cd s, fits cd → Runs cd s code (External.route ms receive miss cd s))
    (fit : ∀ cd : TxCall, (copies = false → cd.chain.codeAt (cd.self % 2^160) = code) → fits cd)
    (scanned : Scanned copies code fork (calls := calls)) (run : ChildRun c msg child)
    (carries : ∀ {c' msg'}, Inner c msg c' msg' → Aimed b c' msg' → Carries code msg')
    (aim : Aimed b c msg ∨ msg.currentTarget ≠ b) (spares : Spares b msg c.state)
    (taken : (c.state.getTransientStorage b (U256.toBeBytes (BitVec.ofNat 256 lock))).toNat = 1)
    (natives : calls = true → ∀ {c' msg'}, Inner c msg c' msg' → Aimed b c' msg' → Natives c' msg' := by nofun) :
    (∀ k, child.state.getStorage b k = c.state.getStorage b k) ∧
    (∀ k, child.state.getTransientStorage b k = c.state.getTransientStorage b k) ∧
    (child.error = none → own b child.substate = []) := by
  obtain ⟨still,logs⟩ := Tx.locked_sound small runs (locks methods empty other) run
    (fun inner aim => plain_faithful scanned fit (carries inner aim) fun on => natives on inner aim) aim spares
    (by change (c.state.getTransientStorage b _).toNat % W = 1; rw [taken]; rfl)
  exact ⟨still.slot,still.temp,logs⟩

/-- A contract with an invariant of its storage. The source may assume it of
    every answer, and it holds where the call ends. -/
theorem invariant_run {post : List Nat → Own → Prop} [Modest fork Meter code] [Apart fork msg.currentTarget]
    (same : ∀ {s t}, Own.Same s t → I s → I t)
    (methods : ∀ m ∈ ms, ∀ xs, Keeps I fun cd => External.run (m.handler cd.toCall xs) cd)
    (empty : ∀ f, receive = some f → Keeps I f) (other : Keeps I miss)
    (runs : ∀ cd s, fits cd → Runs cd s code (External.route ms receive miss cd s))
    (fit : ∀ cd : TxCall, (copies = false → cd.chain.codeAt (cd.self % 2^160) = code) → fits cd)
    (scanned : Scanned copies code fork (calls := calls)) (blank : copies = true → ∀ a, cd.chain.codeAt a = [])
    (ex : Started cd s code msg t u g z) (covered : fits cd) (good : z.error = none)
    (back : ∀ {c m c' m'}, Sent (start (Meter := Meter) msg t u g) c m → Inner c m c' m' →
      Aimed msg.currentTarget c' m' → Carries code m')
    (before : I s)
    (source : Run.wp (Preserves I) (External.route ms receive miss cd s) fun
      | .returns out p => post out p | .raw .. | .destroys .. => False | .reverts _ | .halts => True)
    (native : calls = true → Native (start msg t u g) z := by nofun)
    (signs : calls = true → Signs cd.chain := by nofun)
    (natives : calls = true → ∀ {c m c' m'}, Sent (start (Meter := Meter) msg t u g) c m → Inner c m c' m' →
      Aimed msg.currentTarget c' m' → Natives c' m' := by nofun) :
    (∃ out p, post out p ∧ SameOutcome (.returns out) z ∧ World msg.currentTarget p z.state z.substate) ∧
    I (seen msg.currentTarget z.state) := by
  have inv := keeps same methods empty other
  have outer := ex.outer scanned blank fit covered back native signs natives
  refine ⟨returned ex good (keeps_run runs inv outer good source),?_⟩
  obtain ⟨x,hx,ended⟩ := keeps_run runs inv outer good (inv.ends cd s before)
  rw [run_message ⟨g,start_held ..,ex.eth⟩] at ended
  cases x with
  | returns _ p | raw _ p => exact same ended.2.same hx
  | reverts bs => have bad := ended.error; rw [good] at bad; cases bad
  | halts => exact absurd good ended
  | destroys _ p => exact same ended.same hx

/-- Every message keeps the invariant, whoever sends it, and one that fails
    does too. -/
theorem invariant_sound {b : Address} {c child : Evm fork Meter} [Modest fork Meter code] [Apart fork b]
    (same : ∀ {s t}, Own.Same s t → I s → I t)
    (methods : ∀ m ∈ ms, ∀ xs, Keeps I fun cd => External.run (m.handler cd.toCall xs) cd)
    (empty : ∀ f, receive = some f → Keeps I f) (other : Keeps I miss)
    (runs : ∀ cd s, fits cd → Runs cd s code (External.route ms receive miss cd s))
    (fit : ∀ cd : TxCall, (copies = false → cd.chain.codeAt (cd.self % 2^160) = code) → fits cd)
    (scanned : Scanned copies code fork (calls := calls)) (run : ChildRun c msg child)
    (carries : ∀ {c' msg'}, Inner c msg c' msg' → Aimed b c' msg' → Carries code msg')
    (aim : Aimed b c msg ∨ msg.currentTarget ≠ b) (spares : Spares b msg c.state)
    (before : I (seen b c.state))
    (natives : calls = true → ∀ {c' msg'}, Inner c msg c' msg' → Aimed b c' msg' → Natives c' msg' := by nofun) :
    I (seen b child.state) :=
  Tx.invariant_sound runs (keeps same methods empty other) run
    (fun inner aim => plain_faithful scanned fit (carries inner aim) fun on => natives on inner aim) aim spares before

/-! ### A factory

`constructs` is the bytecode theorem of the child's initcode and `makes` what
it returns and stores when it is called without value on empty storage. The
address may also have been given ether before, which nothing here denies. -/

variable {init runtime : List Nat} {left : Nat → Nat} {out : TxCall → Own → Run} {kids : Bool}

/-- One CREATE2 without value that answered an address: it is the one of
    EIP-1014, no contract was there before, and right after it the account
    has the runtime and exactly the storage that the constructor left. -/
theorem create2_installs {e f : Evm fork Meter} {salt addr : Nat} {st : Store} {added : List Tarn.Tx.Log}
    [Modest fork Meter init] [Elsewhere fork addr]
    (constructs : ∀ cd s, Runs cd s init (out cd s))
    (makes : ∀ (cd' : TxCall) (s₀ : Own), cd'.value = 0 → cd'.static = false →
      cd'.sender % 2^160 = cd.self % 2^160 → (∀ k : U256, s₀.slot k.toNat % W = 0) →
      ∃ p, returnedBytes (out cd' s₀) = some (runtime,p) ∧ ∀ k : U256, p.slot k.toNat % W = left k.toNat)
    (real : ∀ b, bytes b = runtime → keccak256 b ≠ EMPTY_CODE_HASH)
    (scanned : Scanned kids init fork) (env : Env cd e)
    (h : Answered s e f (.create 0 (some salt) init) (.ok addr st added)) :
    addr = create2At cd.chain.hash (cd.self % 2^160) salt init ∧
    ∃ (a : Address) (code : ByteArray), addr = a.toU256.toNat ∧ ¬ Occupied a e.state ∧
      codeOf f.state a = .ok code ∧ bytes code = runtime ∧
      ∀ k : U256, (f.state.getStorage a (U256.toBeBytes k)).toNat = left k.toNat := by
  refine ⟨create2_answer env h,?_⟩
  obtain ⟨a,cd',s₀,u,eq,free,_,value,live,sender,zero,_,all⟩ := factory_installs constructs h
    fun _ _ _ _ _ same => by
      subst same; exact plain_builds scanned
  obtain ⟨p,ret,slots⟩ := makes cd' s₀ value live (sender.trans env.self.symm) zero
  obtain ⟨code,same,has,w⟩ := all _ _ ret real
  exact ⟨a,code,eq,free,has,same,fun k => (w.slot k).symm.trans (slots k)⟩

/-- `P salt addr` is known of each address that CREATE2 answers for `init`. -/
def Gives (init : List Nat) (P : Nat → Nat → Prop) : Allowed
  | .create 0 (some salt) given, _, .ok addr _ _ => given = init → P salt addr
  | _, _, _ => True

/-- A frame of a factory. `source` says that a call only returns if some
    CREATE2 of `init` answered, whose salt and address are then in `post`. -/
theorem factory_run {entry : TxCall → Own → Run} {post : Nat → Nat → List Nat → Own → Prop}
    [Modest fork Meter code] [Modest fork Meter init] [Apart fork msg.currentTarget]
    [∀ salt, Elsewhere fork (create2At cd.chain.hash (cd.self % 2^160) salt init)]
    (constructs : ∀ cd s, Runs cd s init (out cd s))
    (makes : ∀ (cd' : TxCall) (s₀ : Own), cd'.value = 0 → cd'.static = false →
      cd'.sender % 2^160 = cd.self % 2^160 → (∀ k : U256, s₀.slot k.toNat % W = 0) →
      ∃ p, returnedBytes (out cd' s₀) = some (runtime,p) ∧ ∀ k : U256, p.slot k.toNat % W = left k.toNat)
    (real : ∀ b, bytes b = runtime → keccak256 b ≠ EMPTY_CODE_HASH) (child : Scanned kids init fork)
    (runs : Runs cd s code (entry cd s)) (scanned : Scanned copies code fork (calls := calls))
    (blank : copies = true → ∀ a, cd.chain.codeAt a = [])
    (ex : Started cd s code msg t u g z) (good : z.error = none)
    (source : ∀ P : Nat → Nat → Prop, (entry cd s).wp (Gives init P) fun
      | .returns out p => ∃ salt addr, P salt addr ∧ post salt addr out p
      | .raw .. | .destroys .. => False | .reverts _ | .halts => True)
    (native : calls = true → Native (start msg t u g) z := by nofun)
    (signs : calls = true → Signs cd.chain := by nofun) :
    ∃ salt addr out p, post salt addr out p ∧
      SameOutcome (.returns out) z ∧ World msg.currentTarget p z.state z.substate ∧
      addr = create2At cd.chain.hash (cd.self % 2^160) salt init ∧
      ∃ (e f : Evm fork Meter) (a : Address) (code : ByteArray), Reach (start msg t u g) e ∧ Reach e f ∧
        addr = a.toU256.toNat ∧ ¬ Occupied a e.state ∧ codeOf f.state a = .ok code ∧ bytes code = runtime ∧
        ∀ k : U256, (f.state.getStorage a (U256.toBeBytes k)).toNat = left k.toNat := by
  have agree := no_oog_forgery (ex.execution scanned blank native signs) runs
    (Modest.small ex.bytesEq ⟨g,start_held ..,ex.eth⟩) (ex.guarded scanned native) good
  obtain ⟨out,p,⟨salt,addr,⟨at_,e,f,rest⟩,done⟩,output,world⟩ := returned ex good
    (agree.wp_along (source fun salt addr => addr = create2At cd.chain.hash (cd.self % 2^160) salt init ∧
      ∃ (e f : Evm fork Meter) (a : Address) (code : ByteArray), Reach (start msg t u g) e ∧ Reach e f ∧
        addr = a.toU256.toNat ∧ ¬ Occupied a e.state ∧ codeOf f.state a = .ok code ∧ bytes code = runtime ∧
        ∀ k : U256, (f.state.getStorage a (U256.toBeBytes k)).toNat = left k.toNat) (by
      intro e f q ans s path _ answered
      unfold Gives
      split
      · intro same
        subst same
        have moved := ex.env.move (path.keeps (b := msg.currentTarget)).1
        have := Elsewhere.of_eq (fork := fork) (create2_answer moved answered)
        obtain ⟨place,a,code,rest⟩ := create2_installs constructs makes real child moved answered
        exact ⟨place,e,f,a,code,path,answered.reach,rest⟩
      · trivial))
  exact ⟨salt,addr,out,p,done,output,world,at_,e,f,rest⟩

end Osaka.Tx.Template
