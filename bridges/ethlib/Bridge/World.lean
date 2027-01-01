/- Relate a frame to Tx, including slot lookup after writes. Only the
   current account and the logs it emitted, in order, are observable here.
   Logs of other addresses, and their order among these, are not. -/
import Bridge.Refinement
import Tarn.Tx.Lift
import Tarn.Surface.Types

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx
open Tarn hiding Address U256 Bytes32

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

-- SLOTNUM starts at Glamsterdam. Fusaka has no value for it.
def context (m : Message fork) : BlockCtx :=
  let b := m.blockEnv
  ⟨b.timestamp.toNat, b.number, b.chainId.toNat, b.coinbase.toU256.toNat,
   b.baseFeePerGas Late.london, (U256.fromBeBytes (b.prevRandao Late.paris)).toNat,
   m.txEnv.gasPrice, m.txEnv.origin.toU256.toNat, b.gasLimit, b.blobBaseFee Late.dencun,
   fun n => (blockHash b.blockHashes b.number n).toNat,
   fun n => (blobHash (m.txEnv.blobVersionedHashes Late.dencun) (BitVec.ofNat 256 n)).toNat, 0⟩

/-- BLOBHASH at the index of a blob of the transaction. -/
theorem blob_inside {m : Message fork} {i : Nat} (small : i < W)
    (lt : i < (m.txEnv.blobVersionedHashes Late.dencun).length) :
    (context m).blobhash i = (U256.fromBeBytes ((m.txEnv.blobVersionedHashes Late.dencun)[i]).bytes).toNat := by
  unfold context blobHash
  dsimp only
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^256 from small),List.getElem?_eq_getElem lt]

/-- At any other word it is 0. -/
theorem blob_outside {m : Message fork} {i : Nat} (small : i < W)
    (past : (m.txEnv.blobVersionedHashes Late.dencun).length ≤ i) : (context m).blobhash i = 0 := by
  unfold context blobHash
  dsimp only
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^256 from small),List.getElem?_eq_none past]
  rfl

structure Env (cd : TxCall) (e : Evm fork Meter) : Prop extends Inputs cd.toCall e where
  self : cd.self % 2^160 = e.message.currentTarget.toU256.toNat
  sender : cd.sender % 2^160 = e.message.caller.toU256.toNat
  static : cd.static = e.message.isStatic
  block : cd.blockCtx = context e.message

theorem Env.move {cd : TxCall} {e f : Evm fork Meter} (h : Env cd e) (eq : f.message = e.message) :
    Env cd f := ⟨h.toInputs.move eq, by rw [eq,h.self], by rw [eq,h.sender],
      by rw [eq,h.static], by rw [eq,h.block]⟩

def observed (l : EthLib.Execution.Blocks.Log) := (l.address,l.topics,bytes l.data)
def emitted (a : Address) (l : Tarn.Tx.Log) :=
  (a,l.topics.map fun n => U256.toBeBytes (BitVec.ofNat 256 n),l.data)

/-- The logs that `a` emitted. `Own` holds no log of another address. -/
def own (a : Address) (u : Substate) := u.logs.toList.filter fun l => l.address = a

structure World (a : Address) (s : Own) (t : TransactionState) (u : Substate) : Prop where
  slot : ∀ k : U256, s.slot k.toNat % W = (t.getStorage a (U256.toBeBytes k)).toNat
  temp : ∀ k : U256, s.temp k.toNat % W = (t.getTransientStorage a (U256.toBeBytes k)).toNat
  balance : s.store.balance = (t.getAccount a).balance.toNat
  logs : s.logs.map (emitted a) = (own a u).map observed

structure Rel (cd : TxCall) (m : EVM.State) (e : Evm fork Meter) : Prop where
  base : StateRel ⟨m.pc,m.stack,m.mem⟩ e
  env : Env cd e
  world : World e.message.currentTarget m.own e.state e.substate
  ret : m.ret = bytes e.returnData

private theorem encode_inj {k q : U256} (h : U256.toBeBytes k = U256.toBeBytes q) :
    k.toNat = q.toNat := by
  have back (n v : Nat) (lt : v < 256^n) : beNat (bytesOf n v) 0 = v := by
    induction n generalizing v with
    | zero => simp only [Nat.pow_zero] at lt; exact (show v = 0 by omega).symm
    | succ n ih =>
      rw [Nat.pow_succ] at lt
      simp only [bytesOf, bytesRev, List.reverse_cons, beNat_append]
      unfold bytesOf at ih
      rw [ih _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr lt)]
      omega
  rw [← back 32 _ k.isLt, ← back 32 q.toNat q.isLt, ← word_eq, ← word_eq]
  unfold EthLib.Execution.Evm.wordBytes
  rw [h]

private theorem lookup (m : StorageMap) (a : Address) (q : Bytes32) :
    ((m.getD a ∅)[q]?) = m.slot a q := by
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?, StorageMap.slot]
  cases m[a]? <;> simp

variable {a : Address} {s : Own} {t t' : TransactionState} {u : Substate}

theorem World.sstore (w : World a s t u) (k v : U256)
    (write : t.setStorage a (U256.toBeBytes k) v = .ok t') :
    World a (s.sstore k.toNat v.toNat) t' u := by
  unfold TransactionState.setStorage at write
  split at write
  · cases write
  cases write
  refine ⟨fun q => ?_, w.temp, w.balance, w.logs⟩
  have old := w.slot q
  simp only [Own.sstore, Own.slot, put, TransactionState.getStorage, StorageMap.slot,
    TransactionState.recordAccountRead, Std.ExtTreeMap.getElem?_insert_self, Option.bind_some,
    Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq] at old ⊢
  by_cases eq : q = k
  · subst q; simp [W,Nat.mod_eq_of_lt v.isLt]
  rw [ite_eq_right (fun h => eq (BitVec.eq_of_toNat_eq h)),
      ite_eq_right (fun h => eq (BitVec.eq_of_toNat_eq (encode_inj h).symm)), lookup]
  exact old

theorem World.tstore (w : World a s t u) (k v : U256) :
    World a (s.tstore k.toNat v.toNat) (t.setTransientStorage a (U256.toBeBytes k) v) u := by
  refine ⟨w.slot, fun q => ?_, w.balance, w.logs⟩
  have old := w.temp q
  simp only [Own.tstore, Own.temp, put, TransactionState.getTransientStorage,
    TransactionState.setTransientStorage, StorageMap.slot, Std.ExtTreeMap.getElem?_insert_self,
    Option.bind_some] at old ⊢
  by_cases eq : q = k
  · subst q; rw [ite_eq_left rfl]; split
    · subst v; simp
    · rw [Std.ExtTreeMap.getElem?_insert_self, W, Nat.mod_eq_of_lt v.isLt]; rfl
  have ne : U256.toBeBytes k ≠ U256.toBeBytes q :=
    fun h => eq (BitVec.eq_of_toNat_eq (encode_inj h).symm)
  rw [ite_eq_right (fun h => eq (BitVec.eq_of_toNat_eq h))]
  split <;>
    simp only [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert,
      Std.compare_eq_iff_eq, ne, ite_false, lookup] <;> exact old

/-- After a callee that succeeds, the frame holds its own logs followed by
    those the callee tree emitted from the same address. -/
theorem World.returned {caller child : Evm fork Meter} (ok : child.error = none) {l : List Tarn.Tx.Log}
    (w : World a s child.state caller.substate)
    (emits : l.map (emitted a) = (own a child.substate).map observed) :
    World a {s with logs := s.logs ++ l} (incorporateChild fork caller child).state
      (incorporateChild fork caller child).substate := by
  have st : (incorporateChild fork caller child).state = child.state := by
    unfold incorporateChild; split <;> rfl
  have lg : (incorporateChild fork caller child).substate.logs =
      caller.substate.logs ++ child.substate.logs := by
    unfold incorporateChild; rw [ok]; rfl
  rw [st]
  refine ⟨w.slot,w.temp,w.balance,?_⟩
  have old := w.logs
  unfold own at old emits ⊢
  rw [lg,Array.toList_append,List.filter_append,List.map_append,List.map_append,old,emits]

/-- Logs of other addresses change nothing, whether the callee succeeds,
    reverts or halts. -/
theorem World.foreign {caller child : Evm fork Meter} (w : World a s child.state caller.substate)
    (other : ∀ l ∈ child.substate.logs.toList, l.address ≠ a) :
    World a s (incorporateChild fork caller child).state
      (incorporateChild fork caller child).substate := by
  by_cases ok : child.error = none
  · have none : own a child.substate = [] :=
      List.filter_eq_nil_iff.mpr fun l hl => by simpa using other l hl
    have h := w.returned ok (l := []) (by rw [none]; rfl)
    rwa [List.append_nil] at h
  · have bad : child.error.isNone = false := by
      cases h : child.error <;> first | exact absurd h ok | rfl
    unfold incorporateChild
    rw [bad]
    exact ⟨w.slot,w.temp,w.balance,w.logs⟩

end Osaka.Tx
