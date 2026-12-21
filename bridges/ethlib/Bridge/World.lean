/- Relate a frame to Tx, including slot lookup after writes. Only the
   current account and the frame log sequence are observable here. -/
import Bridge.Refinement
import Tarn.Tx.Lift

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx
open Tarn hiding Address U256 Bytes32

def context (m : Msg) : BlockCtx :=
  let b := m.blockEnv
  ⟨b.timestamp.toNat, b.number, b.chainId.toNat, b.coinbase.toU256.toNat,
   b.baseFeePerGas (by decide), (U256.fromBeBytes (b.prevRandao (by decide))).toNat,
   m.txEnv.gasPrice, m.txEnv.origin.toU256.toNat, b.gasLimit, b.blobBaseFee (by decide),
   fun n => (blockHash b.blockHashes b.number n).toNat,
   fun n => (blobHash (m.txEnv.blobVersionedHashes (by decide)) (BitVec.ofNat 256 n)).toNat⟩

structure Env (cd : TxCall) (e : Frame) : Prop extends Inputs cd.toCall e where
  self : cd.self % 2^160 = e.message.currentTarget.toU256.toNat
  sender : cd.sender % 2^160 = e.message.caller.toU256.toNat
  static : cd.static = e.message.isStatic
  block : cd.blockCtx = context e.message

theorem Env.move {cd : TxCall} {e f : Frame} (h : Env cd e) (eq : f.message = e.message) :
    Env cd f := ⟨h.toInputs.move eq, by rw [eq,h.self], by rw [eq,h.sender],
      by rw [eq,h.static], by rw [eq,h.block]⟩

def observed (l : EthLib.Execution.Blocks.Log) := (l.address,l.topics,bytes l.data)
def emitted (a : Address) (l : Tarn.Tx.Log) :=
  (a,l.topics.map fun n => U256.toBeBytes (BitVec.ofNat 256 n),l.data)

structure World (a : Address) (s : Own) (t : TransactionState) (u : Substate) : Prop where
  slot : ∀ k : U256, s.slot k.toNat % W = (t.getStorage a (U256.toBeBytes k)).toNat
  temp : ∀ k : U256, s.temp k.toNat % W = (t.getTransientStorage a (U256.toBeBytes k)).toNat
  balance : s.store.balance = (t.getAccount a).balance.toNat
  logs : s.logs.map (emitted a) = u.logs.toList.map observed

structure Rel (cd : TxCall) (m : Tarn.Tx.State) (e : Frame) : Prop where
  base : StateRel m.toMachine e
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

end Osaka.Tx
