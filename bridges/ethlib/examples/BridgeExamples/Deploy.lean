/- The factory of `tests/factory` in EthLib. A `deploy` that returns answers
   the address of EIP-1014, and right after its CREATE2 the account there has
   the proved runtime of the wallet and the owner in slot 0. Whether it still
   does when the transaction ends is not said here: a wallet that its owner
   closes in the same transaction is deleted then. Success is a premise. The
   owner's bytes stand behind the initcode, and any owner is covered: no jump
   of the constructor leaves its own code (`tight`). -/
import Bridge.Template
import BridgeExamples.WalletRun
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
theorem plain : tightCode true FactoryRun.code = true := by decide +kernel

/-- No run of the wallet's constructor gets past its own 66 bytes. -/
theorem tight : tightCode false WalletMade.code = true := by decide +kernel

private theorem initOf_eq (owner : Nat) :
    Factory.initOf owner = WalletMade.code ++ (WalletRun.code ++ wordsBytes [owner]) := by
  have real : ∀ b ∈ Wallet.initcode, b < 256 := by
    rw [FactoryRun.initcode]
    intro b h
    exact (List.mem_append.mp h).elim (WalletMade.codeBytes b) (WalletRun.codeBytes b)
  rw [Factory.initOf,embed_eq real,FactoryRun.initcode,List.append_assoc]

/-- The initcode with any owner behind it, whatever its bytes are. -/
theorem scanned (owner : Nat) : Scanned false (Factory.initOf owner) := by
  rw [initOf_eq]; exact .front tight _

theorem builds {owner : Nat} {c : Frame} {msg : Msg} (same : bytes msg.code = Factory.initOf owner) :
    Builds c msg := plain_builds (same ▸ scanned owner)

/-- Between two frames of the run from `root`, `addr` became a wallet of
    `owner`. It was no contract before. -/
def Born (root : Frame) (owner addr : Nat) : Prop :=
  ∃ (a : Address) (e f : Frame) (code : ByteArray), addr = a.toU256.toNat ∧ Reach root e ∧ Reach e f ∧
    ¬ Occupied a e.state ∧ codeOf f.state a = .ok code ∧ bytes code = WalletRun.code ∧
    (seen a f.state).slot 0 % W = owner ∧ ∀ k, k < W → k ≠ 0 → (seen a f.state).slot k % W = 0

/-- What the constructor returns and stores, on empty storage. -/
private theorem makes (owner : Tarn.Address) (cd : TxCall) (s : Own) (free : cd.value = 0) (live : cd.static = false)
    (zero : ∀ k : U256, s.slot k.toNat % W = 0) :
    ∃ p, returnedBytes (Wallet.create WalletRun.code (wordsBytes [owner.val]) cd s) = some (WalletRun.code,p) ∧
      ∀ k : U256, p.slot k.toNat % W = if k.toNat = 0 then owner.val else 0 := by
  refine ⟨_,Wallet.created WalletRun.codeBytes owner cd s (by show cd.value % W = 0; rw [free]; rfl) live,fun k => ?_⟩
  simp only [Own.sstore,Own.slot,put]
  split
  · exact Nat.mod_eq_of_lt (Nat.lt_trans owner.bound (by decide))
  · exact zero k

/-- A frame of the factory that ran `deploy` and did not fail. -/
theorem deployed {cd : TxCall} {s : Own} {msg : Msg} {t : TransactionState} {u : Substate} {g : Nat} {z : Frame}
    (ex : Started cd s (FactoryRun.code ++ Wallet.initcode) msg t u g z)
    (blank : ∀ a, cd.chain.codeAt a = []) (good : z.error = none) (call : Factory.DeployCall cd) :
    ∃ addr p, SameOutcome (.returns [addr]) z ∧ World z.message.currentTarget p z.state z.substate ∧
      addr = create2At cd.chain.hash (cd.self % 2^160) (cd.toCall 4) (Factory.initOf (cd.toCall 36)) ∧
      p.slot (Factory.ownerKey cd addr) = cd.toCall 36 ∧
      Born (start msg t u g) (cd.toCall 36) addr := by
  have owner : (Tarn.Address.ofWord (cd.toCall 36)).val = cd.toCall 36 := and_mask 160 _ call.owner
  obtain ⟨salt,addr,_,p,⟨rfl,rfl,slot⟩,output,world,place,e,f,a,code,path,step,eq,free,has,same,left⟩ :=
    Template.factory_run (entry := Factory.dispatch)
      (left := fun k => if k = 0 then (Tarn.Address.ofWord (cd.toCall 36)).val else 0)
      (post := fun salt addr out p => salt = cd.toCall 4 ∧ out = [addr % 2^160] ∧
        p.slot (Factory.ownerKey cd (addr % 2^160)) = cd.toCall 36)
      (constructor (Tarn.Address.ofWord (cd.toCall 36))) (fun cd' s₀ value live _ => makes _ cd' s₀ value live)
      (fun b eq => by
        have : b = installed := ByteArray.ext (Array.toList_inj.mp
          ((List.map_inj_right fun _ _ h => UInt8.toNat_inj.mp h).mp (eq.trans installed_bytes.symm)))
        exact this ▸ installed_real)
      (scanned _) (FactoryRun.bytecode cd s) (.front plain _) (fun _ => blank) ex good fun P => by
        refine Run.wp_mono (fun q s ans given => ?_) (fun x hx => ?_)
          (Factory.deploy_entry (fun value salt init addr => value = 0 →
            init = Factory.initOf (Tarn.Address.ofWord (cd.toCall 36)).val → P salt addr) cd s call)
        · cases q <;> try trivial
          rename_i value salt init
          cases salt <;> cases ans <;> try trivial
          intro zero
          subst zero
          exact given
        · cases x with
          | returns out p =>
            obtain ⟨_,a,known,rfl,_,slot,_⟩ := hx
            exact ⟨_,a,known rfl rfl,rfl,rfl,owner ▸ slot⟩
          | reverts | halts => trivial
          | raw | destroys => cases hx
  have low : addr % 2^160 = addr := by rw [place,create2At,Nat.mod_mod]
  rw [low] at slot output
  rw [owner] at place left
  refine ⟨addr,p,output,?_,place,slot,a,e,f,code,eq,path,step,free,has,same,?_,fun k lt ne => ?_⟩
  · rw [run_message ⟨g,Nat.le_refl _,ex.eth⟩]; exact world
  · have := left 0
    exact (Nat.mod_eq_of_lt (BitVec.isLt _)).trans this
  · have := left (BitVec.ofNat 256 k)
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k < 2^256 from lt),ite_eq_right ne] at this
    exact (Nat.mod_eq_of_lt (BitVec.isLt _)).trans this

end Osaka.Tx.Deploy
