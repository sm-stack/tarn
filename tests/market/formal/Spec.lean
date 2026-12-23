/- What `supplyCollateral` leaves of the storage: one field of a struct in a
   mapping rises, and the field in the same slot, the other slot of the struct
   and the market keep their words. About the source of `Verified.bytecode`. -/
import Statements
import Tarn.Tx.Rules
import Tarn.Tx.Frame

namespace MarketSpec
open Tarn hiding dispatch
open Tarn.Tx

/-- The market's name: the hash of the five words. -/
def idOf (cd : TxCall) (p : MarketParams) : Nat :=
  keccakOf cd.toCall [(p.loanToken.val,0,32), (p.collateralToken.val,0,32), (p.oracle.val,0,32), (p.irm.val,0,32),
    (p.lltv.val,0,32)]

private theorem named (cd : TxCall) (p : MarketParams) :
    keccakOf cd.toCall [(p.loanToken.val,0,32), (p.collateralToken.val,0,32), (p.oracle.val,0,32), (p.irm.val,0,32),
      (p.lltv.val,0,32)] = idOf cd p := rfl

/-- Where the structs of a market and of an account in it start. -/
def marketAt (cd : TxCall) (id : Nat) : Nat := hashPair cd id 3
def positionAt (cd : TxCall) (id who : Nat) : Nat := hashPair cd who (hashPair cd id 2)

private theorem word (cd : TxCall) (p : MarketParams) : (Word256.ofNat (idOf cd p) : Bytes32).val = idOf cd p :=
  Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

/-- The words of a struct's fields, where the struct starts at `base`. -/
def collateral (s : Own) (base : Nat) := Position.collateral.of (s.slot (Position.collateral base) % W)
def borrowShares (s : Own) (base : Nat) := Position.borrowShares.of (s.slot (Position.borrowShares base) % W)
def lastUpdate (s : Own) (base : Nat) := Market.lastUpdate.of (s.slot (Market.lastUpdate base) % W)

/-- The slots that a call of `supplyCollateral` could mix up. That they differ
    is a hypothesis: the hash is a parameter of the model. The slots of one
    struct differ without it. -/
def Apart (market position : Nat) : Prop :=
  [market, wadd market 1, wadd market 2, wadd position 1].Pairwise (· ≠ ·)

theorem supplyCollateral_ends (allowed : Allowed) (cd : TxCall) (s : Own) (p : MarketParams) (assets : U256) (who : Address)
    (apart : Apart (marketAt cd (idOf cd p)) (positionAt cd (idOf cd p) who.val)) :
    let market := marketAt cd (idOf cd p)
    let position := positionAt cd (idOf cd p) who.val
    let next := collateral s position + assets.val
    Run.wp allowed (supplyCollateral p assets who cd s) fun
      | .returns out t => out = [] ∧ collateral t position = next ∧ borrowShares t position = borrowShares s position ∧
          t.slot (Position.supplyShares position) = s.slot (Position.supplyShares position) ∧
          t.slot (Market.totalSupplyAssets market) = s.slot (Market.totalSupplyAssets market) ∧
          t.slot (Market.totalBorrowAssets market) = s.slot (Market.totalBorrowAssets market) ∧
          t.slot (Market.lastUpdate market) = s.slot (Market.lastUpdate market)
      | .reverts e => e = NotCreated (Word256.ofNat (idOf cd p)) ∧ lastUpdate s market = 0 ∨
          e = Surface.panicPayload 0x11 ∧ W ≤ next ∨ e = [] ∧ 2^128 ≤ next
      | .halts => cd.static = true
      | _ => False := by
  simp only [Apart, marketAt, positionAt, tx_apart] at apart
  simp +contextual only [supplyCollateral, MarketParams.id, Morpho.market.lastUpdate.get, Market.lastUpdate.getAt,
    Morpho.position.collateral.get, Morpho.position.collateral.set, Position.collateral.getAt, Position.collateral.setAt,
    collateral, borrowShares, lastUpdate, Market.lastUpdate.of, Position.collateral.of, Position.borrowShares.of,
    Position.collateral, Position.borrowShares, Position.supplyShares, Market.totalSupplyAssets, Market.totalBorrowAssets,
    Market.lastUpdate, marketAt, positionAt, named, word, apart, tx_wp, tx_frame]
  exact ⟨fun _ _ more => .inr more,fun zero => .inl (Decidable.not_not.mp zero)⟩

/-- info: 'MarketSpec.supplyCollateral_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms supplyCollateral_ends

end MarketSpec
