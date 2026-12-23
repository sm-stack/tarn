/- What a factory learns from its creations. The address that CREATE2 answers
   is the one of EIP-1014, and the account there has the code that a proved
   constructor returned. The Tx model says neither, since an answer is only
   an address, a store and logs. A creation that sends value is not covered
   by the second. A contract destroyed later in the transaction that made it
   loses its code when the transaction ends, which is outside of a message. -/
import Bridge.Create
import Bridge.Look

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx
open EthLib.Cryptography.Hash.Keccak (keccak256)
open Tarn hiding Address U256 Bytes32

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

/-- The address of EIP-1014 for a chain that hashes by `hash`. -/
def create2At (hash : List Nat → Nat) (self salt : Nat) (init : List Nat) : Nat :=
  hash (255 :: (bytesOf 20 self ++ bytesOf 32 salt ++ bytesOf 32 (hash init % W))) % 2^160

private theorem digest (h : Vector UInt8 32) :
    bytesOf 32 (U256.fromBeBytes h).toNat = h.toList.map UInt8.toNat := by
  have low : ∀ b ∈ h.toList.map UInt8.toNat, b < 256 := by
    intro b hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
    exact x.toNat_lt
  have small := Kernel.beNat_lt _ 0 0 low (by decide)
  rw [show (h.toList.map UInt8.toNat).length = 32 by simp] at small
  have word : (U256.fromBeBytes h).toNat = beNat (h.toList.map UInt8.toNat) 0 := by
    unfold U256.fromBeBytes
    rw [BitVec.toNat_ofNat,ofBE_eq,Nat.mod_eq_of_lt small]
  have round := bytesOf_beNat _ low
  rw [show (h.toList.map UInt8.toNat).length = 32 by simp,← word] at round
  exact round

theorem address_hash (h : Vector UInt8 32) :
    (addressOfHash h).toU256.toNat = (U256.fromBeBytes h).toNat % 2^160 := by
  have back : U256.toBeBytes (U256.fromBeBytes h) = h :=
    Vector.toList_inj.mp (List.map_inj_right (fun _ _ h => UInt8.toNat_inj.mp h) |>.mp
      (Eq.trans (word_eq (U256.fromBeBytes h)) (digest h)))
  have eq : addressOfHash h = toAddressMasked (U256.fromBeBytes h) := by
    unfold addressOfHash toAddressMasked
    rw [back]
  rw [eq,masked_word]

private theorem address_bytes (a : Address) : bytes ⟨a.toArray⟩ = bytesOf 20 a.toU256.toNat := by
  have low : ∀ b ∈ a.toList.map UInt8.toNat, b < 256 := by
    intro b hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
    exact x.toNat_lt
  have round := bytesOf_beNat _ low
  rw [show (a.toList.map UInt8.toNat).length = 20 by simp,← address_word] at round
  exact round.symm

theorem create2_word {hash : List Nat → Nat} (same : ∀ b, hash (bytes b) % W = (keccak b).toNat)
    (a : Address) (salt : U256) (init : ByteArray) :
    (create2Address a salt init).toU256.toNat = create2At hash a.toU256.toNat salt.toNat (bytes init) := by
  have pre : bytes (create2Preimage a salt (keccak256 init)) =
      255 :: (bytesOf 20 a.toU256.toNat ++ bytesOf 32 salt.toNat ++ bytesOf 32 (hash (bytes init) % W)) := by
    have h1 : bytes ⟨(U256.toBeBytes salt).toArray⟩ = bytesOf 32 salt.toNat := word_eq salt
    have h2 : bytes ⟨(keccak256 init).toArray⟩ = bytesOf 32 (hash (bytes init) % W) := by
      rw [same]; exact (digest (keccak256 init)).symm
    unfold create2Preimage
    rw [bytes_append,bytes_append,bytes_append,address_bytes,h1,h2]
    simp only [List.append_assoc]
    rfl
  have eq := same (create2Preimage a salt (keccak256 init))
  refine (address_hash (keccak256 (create2Preimage a salt (keccak256 init)))).trans ?_
  rw [create2At,← pre]
  exact (congrArg (· % 2^160) eq.symm).trans (Nat.mod_mod_of_dvd _ (by decide))

variable {cd : TxCall} {s : Own} {e f : Evm fork Meter}

/-- A contract that CREATE2 made is where EIP-1014 says: the address follows
    from the maker, the salt and the initcode, and from no nonce. -/
theorem create2_answer {value salt addr : Nat} {init : List Nat} {st : Store} {added : List Tarn.Tx.Log}
    (env : Env cd e) (h : Answered s e f (.create value (some salt) init) (.ok addr st added)) :
    addr = create2At cd.chain.hash (cd.self % 2^160) salt init := by
  obtain ⟨_,w,⟨_,aligned,o,g,_,hs,hi⟩,r⟩ := h
  cases g with
  | refused => cases r
  | @ran c msg k child _ starts =>
    obtain ⟨_,rfl,_⟩ := r
    cases ho : o.salt with
    | none => rw [ho] at hs; cases hs
    | some x =>
      rw [ho] at hs
      cases hs
      have place := starts.place
      rw [ho] at place
      have place : create2Address e.message.currentTarget x msg.code = msg.currentTarget := Except.ok.inj place
      rw [← place,create2_word env.hash,starts.init aligned,hi,env.self]

/-- CREATE names the account by the maker and its nonce, which the model does
    not have. -/
theorem create_answer {value addr : Nat} {init : List Nat} {st : Store} {added : List Tarn.Tx.Log}
    (h : Answered s e f (.create value none init) (.ok addr st added)) :
    ∃ a, createAddress e.message.currentTarget (e.state.getAccount e.message.currentTarget).nonce = .ok a ∧
      addr = a.toU256.toNat := by
  obtain ⟨_,w,⟨_,_,o,g,_,hs,_⟩,r⟩ := h
  cases g with
  | refused => cases r
  | @ran c msg k child _ starts =>
    obtain ⟨_,rfl,_⟩ := r
    cases ho : o.salt with
    | some => rw [ho] at hs; cases hs
    | none =>
      have place := starts.place
      rw [ho] at place
      have place : (createAddress e.message.currentTarget (e.state.getAccount e.message.currentTarget).nonce).mapError
          EvmError.encoding = .ok msg.currentTarget := place
      refine ⟨_,?_,rfl⟩
      revert place
      cases createAddress e.message.currentTarget (e.state.getAccount e.message.currentTarget).nonce with
      | error => exact fun h => by cases h
      | ok a => exact fun h => congrArg _ (Except.ok.inj h)

/-- Preparation gives the new account a nonce. -/
theorem prepared_alive {t p : TransactionState} {a : Address} (h : prepareCreation fork t a = .ok p) :
    Occupied a p := by
  unfold prepareCreation at h
  simp only [show fork ≥ .spuriousDragon from Late.spuriousDragon,ite_true] at h
  have h := mapped h
  left
  rw [changed (f := fun x => .ok {x with nonce := x.nonce + 1}) rfl (.inl (Nat.succ_ne_zero _)) h]
  exact Nat.succ_ne_zero _

/-- The initcode's first frame: its account is wiped, and has a nonce. -/
def Builds (c : Evm fork Meter) (msg : Message fork) : Prop := ∀ q,
  prepareCreation fork c.state msg.currentTarget = .ok q →
    ∃ cd : TxCall, Env cd (start (Meter := Meter) msg q c.substate.child msg.gas) ∧
      ∀ z, RunsFrame (start (Meter := Meter) msg q c.substate.child msg.gas) z →
        Matches cd.chain (start (Meter := Meter) msg q c.substate.child msg.gas) z false ∧
          Discipline (start (Meter := Meter) msg q c.substate.child msg.gas) z ∧
          SmallInit (start (Meter := Meter) msg q c.substate.child msg.gas) z

/-- From Glamsterdam the address is not that of the system. -/
class Elsewhere (fork : Fork) (addr : Nat) : Prop where
  apart : .glamsterdam ≤ fork → addr ≠ SYSTEM_ADDRESS.toU256.toNat

theorem Elsewhere.of_eq {a b : Nat} (h : a = b) [Elsewhere fork b] : Elsewhere fork a := h ▸ ‹_›

instance {addr : Nat} : Elsewhere .fusaka addr := ⟨fun late => absurd late (by decide)⟩

/-- A factory whose child has a proved constructor. Where the creation
    answers an address, the constructor ran there from empty storage, the
    account has the code it returned and the storage it left. -/
theorem factory_installs {addr : Nat} {salt : Option Nat} {init : List Nat} {st : Store}
    {added : List Tarn.Tx.Log} {out : TxCall → Own → Run} [away : Elsewhere fork addr]
    (runs : ∀ cd s, Tarn.Tx.Runs cd s init (out cd s))
    (h : Answered s e f (.create 0 salt init) (.ok addr st added))
    (builds : ∀ c msg k, EthLib.Execution.Evm.step fork e = .ok (.child c msg k) →
      msg.target = none → bytes msg.code = init → Builds c msg) :
    ∃ (a : Address) (cd' : TxCall) (s₀ : Own) (u : Substate), addr = a.toU256.toNat ∧
      ¬ Occupied a e.state ∧ cd'.self % 2^160 = addr ∧ cd'.value = 0 ∧ cd'.static = false ∧
      cd'.sender % 2^160 = e.message.currentTarget.toU256.toNat ∧
      (∀ k : U256, s₀.slot k.toNat % W = 0) ∧ s₀.logs = [] ∧
      ∀ code s', returnedBytes (out cd' s₀) = some (code,s') →
        (∀ b, bytes b = code → keccak256 b ≠ EMPTY_CODE_HASH) →
        ∃ runtime, bytes runtime = code ∧ codeOf f.state a = .ok runtime ∧ World a s' f.state u := by
  obtain ⟨_,w,⟨_,aligned,o,g,hv,_,hi⟩,r⟩ := h
  cases g with
  | refused => cases r
  | @ran c msg k child hs starts body back =>
    obtain ⟨good,rfl,_⟩ := r
    have : Apart fork msg.currentTarget := ⟨fun late eq => away.apart late (by rw [eq])⟩
    have value : msg.value = 0 := by rw [starts.value]; exact BitVec.eq_of_toNat_eq hv
    have ordinary : precompileAddress fork msg = none := by
      unfold precompileAddress; rw [starts.plain]; rfl
    obtain ⟨state,_⟩ := starts.returns back
    cases ChildRun.parts body with
    | call target => rw [starts.target] at target; cases target
    | @create q p v z _ prep opens serves ends =>
      cases opens with
      | moved move => exact absurd value move.2
      | kept _ hp hv' =>
        subst hp; subst hv'
        rcases serves with ⟨_,ex⟩ | ⟨_,_,_,bad⟩
        case inr => exact absurd ordinary bad
        obtain ⟨cd',env,rest⟩ := builds _ _ _ hs starts.target ((starts.init aligned).trans hi) _ prep
        obtain ⟨matching,guarded,small⟩ := rest z ⟨msg.gas,start_held ..,ex⟩
        have world : World msg.currentTarget ⟨(seen msg.currentTarget p).store,[]⟩ p c.substate.child :=
          World.of_seen rfl
        have started : Occupied msg.currentTarget p := prepared_alive prep
        have held := creation_runs value ordinary prep ex ends
        obtain ⟨_,run⟩ := held
        have ran := creation_ran value ordinary run good prep ex
        have agree := no_oog_forgery
          (⟨hi.symm.trans (starts.init aligned).symm,env,world,ex,matching,started⟩ :
            Execution cd' _ init msg p c.substate.child msg.gas z false) (runs cd' _) small guarded ran
        refine ⟨msg.currentTarget,cd',⟨(seen msg.currentTarget p).store,[]⟩,child.substate,rfl,starts.free,env.self,?_,env.static.trans starts.calm,?_,?_,rfl,?_⟩
        · rw [env.value]; exact (congrArg BitVec.toNat value)
        · rw [env.sender]; exact congrArg (·.toU256.toNat) starts.sender
        · intro k
          rw [world.slot,prepared_storage prep]; rfl
        · intro code s' ret real
          obtain ⟨_,output,_⟩ := agree.returned ret
          obtain ⟨runtime,eq,code_,w⟩ := creation_installs value ordinary run good prep ex agree ret (real _ output)
          exact ⟨runtime,eq,state ▸ code_,state ▸ w⟩

end Osaka.Tx
