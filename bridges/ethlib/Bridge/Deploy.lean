/- The factory of `tests/factory` in EthLib. A `deploy` that returns answers
   the address of EIP-1014, and right after its CREATE2 the account there has
   the proved runtime of the wallet and the owner in slot 0. Whether it still
   does when the transaction ends is not said here: a wallet that its owner
   closes in the same transaction is deleted then. Success is a premise, and
   so is what `Builds` asks of the constructor's own frame. `builds` proves
   that for an owner whose bytes, read as code, have neither 0xfa nor 0x3c:
   they stand behind the initcode, and the scan does not know that nothing
   jumps there. -/
import Bridge.Scan
import Bridge.WalletRun
import WalletSpec
import FactorySpec

namespace Osaka.Tx.Deploy
open Tarn hiding dispatch Address U256
open Tarn.Tx EthLib.Base
open EthLib.Execution.Evm (Substate)
open EthLib.Execution.State (TransactionState EMPTY_CODE_HASH)
open EthLib.Cryptography.Hash.Keccak (keccak256)

/-- What the factory's initcode does, for every owner. -/
theorem constructor (owner : Tarn.Address) (cd : TxCall) (s : Own) :
    Runs cd s (Factory.initOf owner.val) (Wallet.create WalletRun.code (wordsBytes [owner.val]) cd s) := by
  have bytes : ∀ b ∈ Wallet.initcode, b < 256 := by
    rw [FactoryRun.initcode]
    intro b h
    exact (List.mem_append.mp h).elim (WalletMade.codeBytes b) (WalletRun.codeBytes b)
  have run := WalletMade.bytecode (wordsBytes [owner.val]) cd s
  rw [← List.append_assoc,← FactoryRun.initcode,← embed_eq bytes] at run
  exact run

private def installed : ByteArray := ⟨(WalletRun.code.map UInt8.ofNat).toArray⟩
private theorem installed_bytes : bytes installed = WalletRun.code := by decide +kernel
private theorem installed_real : keccak256 installed ≠ EMPTY_CODE_HASH :=
  fun h => absurd (congrArg Vector.toList h) (by decide +kernel)

/-- The factory makes no STATICCALL. It copies code in `inspect`. -/
theorem plain : plainCode true (FactoryRun.code ++ Wallet.initcode) = true := by decide +kernel

theorem builds {owner : Nat} {c : Frame} {msg : Msg} (same : bytes msg.code = Factory.initOf owner)
    (ok : bareCode (wordsBytes [owner]) 0 = true) : Builds c msg := by
  have real : ∀ b ∈ Wallet.initcode, b < 256 := by decide +kernel
  refine plain_builds (bare_plain ?_)
  rw [same,Factory.initOf,embed_eq real]
  exact bare_append (by decide +kernel) (by decide +kernel) ok

/-- Between two frames of the run from `root`, `addr` became a wallet of
    `owner`. It was no contract before. -/
def Born (root : Frame) (owner addr : Nat) : Prop :=
  ∃ (a : Address) (e f : Frame) (code : ByteArray), addr = a.toU256.toNat ∧ Reach root e ∧ Reach e f ∧
    ¬ Occupied a e.state ∧ codeOf f.state a = .ok code ∧ bytes code = WalletRun.code ∧
    (seen a f.state).slot 0 % W = owner ∧ ∀ k, k < W → k ≠ 0 → (seen a f.state).slot k % W = 0

theorem born {root e f : Frame} {s : Own} {owner : Tarn.Address} {salt : Option Nat} {addr : Nat} {st added}
    (path : Reach root e)
    (h : Answered s e f (.create 0 salt (Factory.initOf owner.val)) (.ok addr st added))
    (builds : ∀ c msg k, EthLib.Execution.Evm.step .fusaka e = .ok (.child c msg k) → msg.target = none →
      bytes msg.code = Factory.initOf owner.val → Builds c msg) : Born root owner.val addr := by
  obtain ⟨a,cd,s₀,u,eq,free,_,value,live,_,zero,_,all⟩ := factory_installs (constructor owner) h builds
  obtain ⟨code,same,has,w⟩ := all _ _ (Wallet.created WalletRun.codeBytes owner cd s₀ (by
      show cd.value % W = 0; rw [value]; rfl) live) fun b eq => by
    have : b = installed := ByteArray.ext (Array.toList_inj.mp
      ((List.map_inj_right fun _ _ h => UInt8.toNat_inj.mp h).mp (eq.trans installed_bytes.symm)))
    exact this ▸ installed_real
  refine ⟨a,e,f,code,eq,path,h.reach,free,has,same,?_,fun k lt ne => ?_⟩
  · refine (w.same.slot 0 (by decide)).trans ?_
    simp only [Own.sstore,Own.slot,put,ite_true]
    exact Nat.mod_eq_of_lt (Nat.lt_trans owner.bound (by decide))
  · refine (w.same.slot k lt).trans ?_
    simp only [Own.sstore,Own.slot,put,ite_eq_right ne]
    have := zero (BitVec.ofNat 256 k)
    rwa [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k < 2^256 from lt)] at this

/-- A frame of the factory that ran `deploy` and did not fail. -/
theorem deployed {cd : TxCall} {s : Own} {msg : Msg} {t : TransactionState} {u : Substate} {g : Nat} {z : Frame}
    (ex : Started cd s (FactoryRun.code ++ Wallet.initcode) msg t u g z)
    (blank : ∀ a, cd.chain.codeAt a = []) (good : z.error = none) (call : Factory.DeployCall cd)
    (builds : ∀ e c m k, Reach (start msg t u g) e → EthLib.Execution.Evm.step .fusaka e = .ok (.child c m k) →
      m.target = none → bytes m.code = Factory.initOf (cd.toCall 36) → Builds c m) :
    ∃ addr p, SameOutcome (.returns [addr]) z ∧ World z.message.currentTarget p z.state z.substate ∧
      addr = create2At cd.chain.hash (cd.self % 2^160) (cd.toCall 4) (Factory.initOf (cd.toCall 36)) ∧
      p.slot (Factory.ownerKey cd addr) = cd.toCall 36 ∧
      Born (start msg t u g) (cd.toCall 36) addr := by
  have owner : (Tarn.Address.ofWord (cd.toCall 36)).val = cd.toCall 36 := and_mask 160 _ call.owner
  have agree := no_oog_forgery_under_arbitrary_gas (ex.execution plain fun _ => blank) (FactoryRun.bytecode cd s)
    (ex.guarded plain) good
  have env (e f : Frame) (q : Question) (ans : q.Answer) (s : Own) (path : Reach (start msg t u g) e)
      (h : Answered s e f q ans) : Factory.Gives (fun value salt init addr =>
        addr = create2At cd.chain.hash (cd.self % 2^160) salt init ∧
          (value = 0 → init = Factory.initOf (Tarn.Address.ofWord (cd.toCall 36)).val →
            Born (start msg t u g) (Tarn.Address.ofWord (cd.toCall 36)).val addr)) q s ans := by
    cases q <;> try trivial
    rename_i value salt init
    cases salt with
    | none => trivial
    | some salt =>
      cases ans with
      | failed => trivial
      | ok addr st added =>
        refine ⟨create2_answer (ex.env.move (path.keeps (b := msg.currentTarget)).1) h,fun zero same => ?_⟩
        subst zero
        subst same
        exact born path h fun c m k step none code => builds e c m k path step none (owner ▸ code)
  obtain ⟨x,hx,ended⟩ := agree.wp_along (Factory.deploy_entry _ cd s call)
    fun e f q ans s path _ h => env e f q ans s path h
  cases x with
  | returns out p =>
    obtain ⟨_,a,⟨place,live⟩,rfl,_,slot,_⟩ := hx
    rw [owner] at place slot live
    have low : a % 2^160 = a := by rw [place,create2At,Nat.mod_mod]
    rw [low] at slot ended
    exact ⟨a,p,ended.1,ended.2,place,slot,live rfl rfl⟩
  | reverts bs => have bad := ended.error; rw [good] at bad; cases bad
  | halts => exact absurd good ended
  | raw | destroys => cases hx

end Osaka.Tx.Deploy
