/- What `--invariant Spec.MorphoSpec.solid_upheld` proves on
   benchmarks/morpho-blue, in words of EthLib's own storage: no message leaves
   the watched market owing more than it was supplied with, the totals apart
   from the sums of the shares, or its fee above 25%.
   Of the tokens, the oracle, the rate model and whoever calls Morpho back
   nothing is assumed. What is asked is of the messages to Morpho itself:
   `Meets w` holds of the hashes of their calldata, they run the deployed code
   and find ecrecover at address 1. -/
import EthlibInvariant

open Osaka Osaka.Tx Tarn.Tx MorphoSpec
open EthLib.Base
open EthLib.Execution.Evm (Message Evm Substate StateGasMeter SYSTEM_ADDRESS)
open EthLib.Execution.State (TransactionState)

variable {data : List Nat}

/-- The amounts that EthLib has at a slot: the low and the high 128 bits. -/
def amounts (t : TransactionState) (b : Address) (slot : Nat) : Nat × Nat :=
  let word := (t.getStorage b (U256.toBeBytes (BitVec.ofNat 256 slot))).toNat
  (word % 2^128,word / 2^128)

example (w : Site) (ap : w.Apart) (size : data.length = 32*1)
    {b : Address} {c child : Evm .glamsterdam StateGasMeter} {msg : Message .glamsterdam} (apart : b ≠ SYSTEM_ADDRESS)
    (run : ChildRun c msg child)
    (aim : Aimed b c msg ∨ msg.currentTarget ≠ b) (spares : Spares b msg c.state)
    (picked : ∀ {c' msg'}, Inner c msg c' msg' → Aimed b c' msg' →
      Carries (Verified.code ++ data) msg' ∧ w.Meets (heldOf msg') ∧ Natives c' msg')
    (before : Solid w (seen b c.state)) :
    Solid w (seen b child.state) :=
  EthlibInvariant.invariant_message w ap size apart run aim spares
    (fun inner aim => have ⟨code,meets,native⟩ := picked inner aim; ⟨code,meets,fun _ => native⟩) before

example (w : Site) (ap : w.Apart) (size : data.length = 32*1)
    {cd : TxCall} {s : Own} {msg : Message .glamsterdam} {t : TransactionState} {u : Substate} {g : Nat} {z : Evm .glamsterdam StateGasMeter}
    (own : cd.chain.codeAt (cd.self % 2^160) = Verified.code ++ data)
    (h : Started cd s (Verified.code ++ data) msg t u g z)
    (apart : msg.currentTarget ≠ SYSTEM_ADDRESS)
    (native : Native (start msg t u g) z) (signs : Signs cd.chain) (good : z.error = none) (mine : w.Meets cd)
    (picked : ∀ {c m c' m'}, Sent (start msg t u g) c m → Inner c m c' m' → Aimed msg.currentTarget c' m' →
      Carries (Verified.code ++ data) m' ∧ w.Meets (heldOf m') ∧ Natives c' m')
    (before : Solid w s) :
    Solid w (seen msg.currentTarget z.state) :=
  EthlibInvariant.invariant_frame w ap size own h apart native signs good mine
    (fun sent inner aim => have ⟨code,meets,native⟩ := picked sent inner aim; ⟨code,meets,fun _ => native⟩) before

theorem low_bits (w : Nat) : fieldOf 0 (2^128-1) w = w % 2^128 := by
  unfold fieldOf Tarn.wand Tarn.wshr
  rw [ite_eq_left (by decide)]
  rw [Nat.pow_zero,Nat.div_one]
  exact Nat.and_two_pow_sub_one_eq_mod w 128

theorem high_bits {w : Nat} (h : w < 2^256) : fieldOf 128 (2^128-1) w = w / 2^128 := by
  unfold fieldOf Tarn.wand Tarn.wshr
  rw [ite_eq_left (by decide)]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 128).trans <| Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul h)

/-- `Solid` read off EthLib's storage: `totalBorrowAssets <= totalSupplyAssets`
    and the fee. The slots are those of the market from `w.market` on. -/
example {w : Site} {b : Address} {t : TransactionState} (h : Solid w (seen b t)) :
    (amounts t b (Tarn.wadd w.market 1)).1 ≤ (amounts t b w.market).1 ∧
    (amounts t b (Tarn.wadd w.market 2)).2 ≤ 250000000000000000 := by
  have to (q : Nat) : (seen b t).slot q % Tarn.W = (t.getStorage b (U256.toBeBytes (BitVec.ofNat 256 q))).toNat :=
    Nat.mod_eq_of_lt (BitVec.isLt _)
  have covered := h.covered.assets
  have fee := h.fair.fee
  unfold borrowAssets supplyAssets at covered
  unfold feeOf at fee
  rw [to,to] at covered
  rw [to] at fee
  exact ⟨Nat.le_trans (Nat.le_of_eq (low_bits _).symm) (Nat.le_trans covered (Nat.le_of_eq (low_bits _))),
    Nat.le_trans (Nat.le_of_eq (high_bits (BitVec.isLt _)).symm) fee⟩
