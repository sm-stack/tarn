/- Read BlockCtx on TxProto states as an explicit extension. These opcodes
   have no execution rule in the pinned TxProto decoder. -/
import Bridge.StateRun

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm Tarn.TxProto GasCosts
open Tarn hiding Address U256 Bytes32

-- The pinned TxProto decoder has no BlockCtx cases. Keep the extra transitions
-- separate so a proof about this extension cannot be mistaken for TxProto.Runs.
inductive Read where
  | origin | gasprice | blockhash | coinbase | timestamp | number
  | prevrandao | gaslimit | chainid | basefee | blobbasefee

def Read.byte : Read → UInt8
  | .origin => 0x32
  | .gasprice => 0x3a
  | .blockhash => 0x40
  | .coinbase => 0x41
  | .timestamp => 0x42
  | .number => 0x43
  | .prevrandao => 0x44
  | .gaslimit => 0x45
  | .chainid => 0x46
  | .basefee => 0x48
  | .blobbasefee => 0x4a

theorem block_unsupported (r : Read) (rest : List Nat) (pc : Nat) :
    decodeAt (r.byte.toNat :: rest) pc = none := by cases r <;> rfl

def Read.stack (b : BlockCtx) (st : List Nat) : Read → Option (List Nat)
  | .origin => some (b.origin :: st)
  | .gasprice => some (b.gasprice :: st)
  | .blockhash => st.head?.map fun n => b.blockhash n :: st.tail
  | .coinbase => some (b.coinbase :: st)
  | .timestamp => some (b.timestamp :: st)
  | .number => some (b.number :: st)
  | .prevrandao => some (b.prevrandao :: st)
  | .gaslimit => some (b.gaslimit :: st)
  | .chainid => some (b.chainid :: st)
  | .basefee => some (b.basefee :: st)
  | .blobbasefee => some (b.blobbasefee :: st)

private def Read.run (r : Read) : Frame → Except EvmError Frame :=
  match r with
  | .origin => readFrame OPCODE_ORIGIN fun e => e.message.txEnv.origin.toU256
  | .gasprice => readNumber OPCODE_GASPRICE fun e => e.message.txEnv.gasPrice
  | .blockhash => blockhashStep
  | .coinbase => readFrame OPCODE_COINBASE fun e => e.message.blockEnv.coinbase.toU256
  | .timestamp => readFrame OPCODE_TIMESTAMP fun e => e.message.blockEnv.timestamp
  | .number => readNumber OPCODE_NUMBER fun e => e.message.blockEnv.number
  | .prevrandao => readFrame OPCODE_PREVRANDAO fun e =>
      U256.fromBeBytes (e.message.blockEnv.prevRandao (by decide))
  | .gaslimit => readNumber OPCODE_GASLIMIT fun e => e.message.blockEnv.gasLimit
  | .chainid => readFrame OPCODE_CHAINID fun e => BitVec.ofNat 256 e.message.blockEnv.chainId.toNat
  | .basefee => readNumber OPCODE_BASEFEE fun e => e.message.blockEnv.baseFeePerGas (by decide)
  | .blobbasefee => readNumber OPCODE_BLOBBASEFEE fun e => e.message.blockEnv.blobBaseFee (by decide)

def Read.action (r : Read) (cd : TxCall) (m : TxProto.State) : Action :=
  match r.stack cd.blockCtx m.stack with
  | some st => .next {m with pc := m.pc+1, stack := st}
  | none => .stuck

variable {cd : TxCall} {e f : Frame} {s : Own}

private theorem read_dispatch (r : Read) {rest}
    (atPC : Tarn.drop e.pc (bytes e.code) = r.byte.toNat :: rest) :
    EthLib.Execution.Evm.step .fusaka e = (.next <$> r.run e) := by
  rw [drop_eq] at atPC
  by_cases hp : e.pc < e.code.size
  · rw [front _ hp] at atPC
    have eq := UInt8.toNat_inj.mp (List.cons.inj atPC).1
    simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,eq]
    cases r <;> rfl
  · rw [List.drop_eq_nil_of_le (by rw [length_bytes]; omega)] at atPC; cases atPC

set_option maxHeartbeats 1800000 in
theorem block_step (r : Read) {rest} {res : Result}
    (atPC : Tarn.drop e.pc (bytes e.code) = r.byte.toNat :: rest)
    (h : Rel cd (state e s) e) (hr : EthLib.Execution.Evm.step .fusaka e = .ok res) :
    ∃ f, res = .next f ∧ Advances cd e f (r.action cd (state e s)) := by
  rw [read_dispatch r atPC] at hr
  cases he : r.run e with
  | error => rw [he] at hr; cases hr
  | ok f =>
    rw [he] at hr; cases hr
    refine ⟨f,rfl,s,?_⟩
    have ctx := h.env.block
    rcases e with ⟨p,⟨st,hs⟩,m,k,j,g,live,msg,o,t,a,u,z⟩
    dsimp only at ctx
    cases r
    case blockhash =>
      cases st with
      | nil => cases he
      | cons x st =>
        simp only [Read.run,blockhashStep,popWord,Stack.pop,chargeGas,GasMeter.charge,
          pushWord,Stack.push,bindIf,bindDif,bindOk,bindErr,Pure.pure,Except.pure] at he
        repeat' first | (split at he) | (cases he; done)
        all_goals
          cases he
          exact ⟨by rw [Read.action,ctx]; rfl,
            ⟨⟨rfl,h.base.running,h.base.clean,h.base.aligned,h.base.flags⟩,
              h.env.move rfl,h.world,rfl⟩,rfl,rfl⟩
    all_goals
      simp only [Read.run,readNumber,readFrame,chargeGas,GasMeter.charge,pushWord,Stack.push,
        bindIf,bindDif,bindOk,bindErr,Pure.pure,Except.pure] at he
      repeat' first | (split at he) | (cases he; done)
      all_goals
        cases he
        refine ⟨?_, ⟨⟨rfl,h.base.running,h.base.clean,h.base.aligned,h.base.flags⟩,
          h.env.move rfl,h.world,rfl⟩,rfl,rfl⟩
        simp only [Read.action,ctx,Read.stack,context,state,view,advance,List.map_cons,
          BitVec.toNat_ofNat]
        all_goals first | rfl | (rw [Nat.mod_eq_of_lt (by assumption)]) |
          (rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le msg.blockEnv.chainId.toNat_lt (by decide))])

end Osaka.Tx

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm Tarn.TxProto
open Tarn hiding Address U256 Bytes32

-- Interleave block reads with non-call TxProto steps before any closed suffix,
-- including one which launches satellites. This extension lives only here.
inductive Prefix (cd : TxCall) (code : List Nat) (out : Run) : TxProto.State → Prop where
  | finish {m n} (run : segment cd code n m = some (.done out)) : Prefix cd code out m
  | read {m m' rest} (r : Read) (atPC : Tarn.drop m.pc code = r.byte.toNat :: rest)
      (action : r.action cd m = .next m') (tail : Prefix cd code out m') : Prefix cd code out m
  | next {m m'} (localOnly : decode (Tarn.drop m.pc code) ≠ some (.staticcall,1))
      (action : TxProto.step cd code m = .next m') (tail : Prefix cd code out m') :
      Prefix cd code out m

private theorem local_next {e : Frame} {cd : TxCall} {s : Own} {m' : TxProto.State} {res : Result}
    (h : Rel cd (state e s) e)
    (localOnly : ¬ AtCall e)
    (action : TxProto.step cd (bytes e.code) (state e s) = .next m')
    (hs : EthLib.Execution.Evm.step .fusaka e = .ok res)
    (fund : ∀ f, decode (Tarn.drop e.pc (bytes e.code)) = none → res = .next f → f.error = none)
    (acc : ∀ n, decode (Tarn.drop e.pc (bytes e.code)) = some (.extcodecopy,n) → Accounts cd.toCall e)
    (sup : ∀ op, extension (Tarn.drop e.pc (bytes e.code)) = some op →
      (∃ tag, localOp op = some tag) ∧ (op = .retSize → e.returnData.size < W)) :
    ∃ f, res = .next f ∧ Rel cd m' f ∧ f.code = e.code ∧ f.message = e.message := by
  cases dec : decode (Tarn.drop e.pc (bytes e.code)) with
  | none =>
    cases ext : extension (Tarn.drop e.pc (bytes e.code)) with
    | none => simp [TxProto.step,view,fetch,decodeAt,dec,ext] at action
    | some op =>
      obtain ⟨⟨tag,ht⟩,bound⟩ := sup op ext
      obtain ⟨run,sim,eq⟩ := extension_step ext ht
      rw [eq] at hs
      cases hr : run e with
      | error => rw [hr] at hs; cases hs
      | ok f =>
        rw [hr] at hs; cases hs
        obtain ⟨_,next,rel,code,msg⟩ := sim h hr bound (fun bad => bad.failed (fund f dec rfl))
        have pc : (view e).pc = e.pc := rfl
        simp only [TxProto.step,fetch,decodeAt,pc,dec,ext,Option.map_some,next] at action
        cases action
        exact ⟨_,rfl,rel,code,msg⟩
  | some pair =>
    obtain ⟨i,n⟩ := pair
    cases single_step (cd := cd.toCall) h.base h.env.toInputs (fun eq => acc n (eq ▸ dec)) dec hs with
    | call hi hn => subst i n; exact False.elim (localOnly dec)
    | @localStep f eq effect hi =>
      cases eq
      rw [base hi dec] at action
      generalize hx : execI cd.toCall (bytes e.code) i (e.pc+n) (view e) = x at effect action
      cases effect with
      | done => cases action
      | next rel code msg keep =>
        cases action
        have w := World.move (e := e) (f := f) h.world (congrArg Prod.fst keep)
        rw [← msg] at w
        exact ⟨_,rfl,⟨rel,h.env.move msg,w,congrArg bytes (congrArg Prod.snd keep).symm⟩,code,msg⟩

theorem prefix_agrees {root result e : Frame} {cd : TxCall} {code : List Nat}
    {out : Run} {m : TxProto.State}
    (matchingEnv : Matching cd.chain root result true)
    (supported : Supported root result) (paid : Funded root result)
    (path : Prefix cd code out m) (h : Rel cd m e) (hc : code = bytes e.code)
    (vis : Visit root result e result) (loop : RunsFrame e result) :
    Agree e.message.currentTarget result out := by
  induction path generalizing e with
  | @finish m n run =>
    have eq : m = state e m.own := by rw [state,← h.ret,← h.base.machine]
    rw [hc,eq] at run
    exact segment_agrees matchingEnv supported (fun _ => paid) (by intro; contradiction)
      (.inl rfl) _ (s := m.own) (eq ▸ h) vis loop run
  | @read m m' rest r atPC action tail ih | @next m m' _ action tail ih =>
    have eq : m = state e m.own := by rw [state,← h.ret,← h.base.machine]
    have live := h.base.running
    have tick : ∀ res, EthLib.Execution.Evm.step .fusaka e = .ok res →
        ∃ f, res = .next f ∧ Rel cd m' f ∧ f.code = e.code ∧ f.message = e.message := by
      intro res hs
      rw [eq] at action
      have rel : Rel cd (state e m.own) e := eq ▸ h
      first
      | rw [h.base.machine,hc] at atPC
        obtain ⟨f,he,_,next,hf,code,msg⟩ := block_step r atPC rel hs
        rw [next] at action; cases action
        exact ⟨f,he,hf,code,msg⟩
      | rename_i noCall
        rw [hc] at action
        rw [h.base.machine,hc] at noCall
        exact local_next rel noCall action hs
          (fun _ dec ok => paid.2 vis live dec (hs.trans (congrArg _ ok)))
          ((matchingEnv vis live (.inl rfl)).1 cd.toCall rfl) (supported vis live)
    cases unroll loop live with
    | error hs => exact False.elim ((paid.1 vis live).1 _ hs)
    | child hs | resumeError hs => obtain ⟨_,bad,_⟩ := tick _ hs; cases bad
    | next hs run =>
      obtain ⟨_,ok,hf,code,msg⟩ := tick _ hs
      cases ok
      rw [← msg]
      exact ih hf (by rw [code,hc]) (.next vis live hs run) run

end Osaka.Tx
