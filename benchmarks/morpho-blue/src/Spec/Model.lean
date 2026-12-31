-- SPDX-License-Identifier: GPL-2.0-or-later
import Statements
import Tarn.Tx.Spec.Backed
import Tarn.Tx.Spec.Apart
import Tarn.Tx.Spec.Spans

set_option maxRecDepth 16000

namespace MorphoSpec
open Tarn hiding dispatch
open Tarn.Tx
open Tarn.Surface hiding CallBytes

/-- The name of a market: the hash of its five words. -/
def idOf (cd : TxCall) (p : MarketParams) : Nat :=
  keccakOf cd.toCall [(p.loanToken.val,0,32), (p.collateralToken.val,0,32), (p.oracle.val,0,32), (p.irm.val,0,32),
    (p.lltv.val,0,32)]

/-- Where the structs of a market and of an account in it start. -/
def marketAt (cd : TxCall) (id : Nat) : Nat := hashPair cd id 3

def positionAt (cd : TxCall) (id who : Nat) : Nat := hashPair cd who (hashPair cd id 2)

/-- The fields of a market in slots from `m` on. -/
def supplyAssets (s : Own) (m : Nat) : Nat := Market.totalSupplyAssets.of (s.slot (Market.totalSupplyAssets m) % W)

def supplyTotal (s : Own) (m : Nat) : Nat := Market.totalSupplyShares.of (s.slot (Market.totalSupplyShares m) % W)

def borrowAssets (s : Own) (m : Nat) : Nat := Market.totalBorrowAssets.of (s.slot (Market.totalBorrowAssets m) % W)

def borrowTotal (s : Own) (m : Nat) : Nat := Market.totalBorrowShares.of (s.slot (Market.totalBorrowShares m) % W)

def lastUpdate (s : Own) (m : Nat) : Nat := Market.lastUpdate.of (s.slot (Market.lastUpdate m) % W)

/-- The fields of a position in slots from `p` on. -/
def supplyShares (s : Own) (p : Nat) : Nat := s.slot (Position.supplyShares p) % W

def borrowShares (s : Own) (p : Nat) : Nat := Position.borrowShares.of (s.slot (Position.borrowShares p) % W)

def collateral (s : Own) (p : Nat) : Nat := Position.collateral.of (s.slot (Position.collateral p) % W)

def ownerOf (s : Own) : Address := Address.ofWord (s.slot 0 % W)

def nonceAt (cd : TxCall) (who : Nat) : Nat := hashPair cd who 7

def allowedAt (cd : TxCall) (who by_ : Nat) : Nat := hashPair cd by_ (hashPair cd who 6)

/-- One market, one account's nonce and the owner, all of which the theorem
    below is about. -/
structure Watch where
  /-- The first slot of the market. -/
  market : Nat
  /-- The slot of the nonce, and a number that it has reached. -/
  nonce : Nat
  least : Nat
  /-- An owner who makes none of the calls, if that is assumed. -/
  owner : Option Address

/-- A slot that holds none of the watched words. -/
def Watch.Free (w : Watch) (q : Nat) : Prop := q ≠ w.market ∧ q ≠ wadd w.market 1 ∧ q ≠ w.nonce ∧ q ≠ 0

/-- What the watched slots need so that one write moves one word. -/
structure Watch.Apart (w : Watch) : Prop where
  market : w.market < W
  nonce : w.nonce < W ∧ w.nonce ≠ 0 ∧ ∀ i, i < 3 → w.nonce ≠ wadd w.market i
  owner : ∀ i, i < 3 → wadd w.market i ≠ 0
  recipient : w.Free 1

/-- The market that a method works on is the watched one or has none of its
    slots. -/
def Watch.Spot (w : Watch) (m : Nat) : Prop := m < W ∧ (m = w.market ∨ ∀ i, i < 3 → w.Free (wadd m i))

/-- The market owes no more than it was supplied with, the nonce never falls,
    and the owner stays. -/
structure Sound (w : Watch) (s : Own) : Prop where
  covered : borrowAssets s w.market ≤ supplyAssets s w.market
  used : w.least ≤ s.slot w.nonce % W
  owned : ∀ o, w.owner = some o → ownerOf s = o

/-- The market that the first five words of the calldata name, as each method
    on a market takes it. -/
def paramsOf (cd : TxCall) : MarketParams :=
  ⟨Address.ofWord (cd.toCall 4),Address.ofWord (cd.toCall 36),Address.ofWord (cd.toCall 68),
      Address.ofWord (cd.toCall 100),
    Word256.read cd.toCall 132⟩

/-- What the theorem asks of a call. The slots that its own calldata names are
    the watched ones or none of them, and the watched owner did not send it.
    Nothing is asked of its arguments, its value or the state. The slots are a
    few hashes of the calldata but for `positions`: that one is asked of every
    account, 2^160 of them, and not only of those that the call names. It says
    that no position of the market lies on a watched slot. -/
structure Clean (w : Watch) (cd : TxCall) : Prop where
  market : w.Spot (marketAt cd (idOf cd (paramsOf cd)))
  positions : ∀ who : Address, ∀ i, i < 2 → w.Free (wadd (positionAt cd (idOf cd (paramsOf cd)) who.val) i)
  params : ∀ i, i < 5 → w.Free (wadd (hashPair cd (idOf cd (paramsOf cd)) 8) i)
  irm : w.Free (hashPair cd (Address.ofWord (cd.toCall 4)).val 4)
  lltv : w.Free (hashPair cd (cd.toCall 4) 5)
  own : w.Free (allowedAt cd (Address.ofWord cd.sender).val (Address.ofWord (cd.toCall 4)).val)
  signed : w.Free (allowedAt cd (Address.ofWord (cd.toCall 4)).val (Address.ofWord (cd.toCall 36)).val)
  nonce : nonceAt cd (Address.ofWord (cd.toCall 4)).val = w.nonce ∨
      w.Free (nonceAt cd (Address.ofWord (cd.toCall 4)).val)
  owner : ∀ o, w.owner = some o → Address.ofWord cd.sender ≠ o

/-- The entry, for the calls that `ok` picks. The others do nothing. -/
def calls (ok : TxCall → Bool) (cd : TxCall) (s : Own) : Run := cond (ok cd) (dispatch cd s) .halts

/-- The caller is `who`, or `who` lets it act for it. -/
def Trusted (cd : TxCall) (s : Own) (who : Address) : Prop :=
  Address.ofWord cd.sender = who ∨ s.slot (allowedAt cd who.val (Address.ofWord cd.sender).val) % W = 1

/-- `P` holds of the state that a call leaves, if it returns. -/
def Returned (P : Own → Prop) : Resolved → Prop
  | .returns _ t => P t
  | _ => True

/-- What an account owes, rounded up. -/
def debt (s : Own) (m q : Nat) : Nat :=
  (borrowShares s q * (borrowAssets s m + 1) + (borrowTotal s m + 1000000 - 1)) / (borrowTotal s m + 1000000)

/-- What its collateral lets an account owe, at a price with 36 decimals and a
    limit with 18. -/
def limit (s : Own) (q price lltv : Nat) : Nat :=
  collateral s q * price / 1000000000000000000000000000000000000 * lltv / 1000000000000000000

/-- `_isHealthy` of the original. -/
def Healthy (s : Own) (m q price lltv : Nat) : Prop := borrowShares s q = 0 ∨ debt s m q ≤ limit s q price lltv

/-- Callees that leave the storage of Morpho as it is, and an oracle that
    answers `price` where it answers. -/
def Quoted (oracle : Address) (price : Nat) : Allowed := fun q s a => (s.after q a).slot = s.slot ∧
  match q, a with
  | .static to _ _, r => to = oracle.val → r.1 = true → replyAt r.2 0 = price
  | _, _ => True

/-- Interest was accrued in this block already. -/
def Current (cd : TxCall) (s : Own) (m : Nat) : Prop := lastUpdate s m = cd.blockCtx.timestamp % W

def Pays (oracle : Address) (price : Nat) : Allowed := fun q s a => (s.after q a).slot = s.slot ∧
  match q, a with
  | .codeSize _, n => n % W ≠ 0
  | .call .., .ok data _ _ => data.length = 32 ∧ replyAt data 0 = 1
  | .call .., .failed _ => False
  | .static to _ _, r => to = oracle.val → r.1 = true ∧ r.2.length = 32 ∧ replyAt r.2 0 = price
  | _, _ => True

/-- The largest `uint128`. -/
abbrev TOP : Nat := 340282366920938463463374607431768211455

/-- The market exists. -/
def Exists (s : Own) (m : Nat) : Prop := lastUpdate s m ≠ 0

/-- The slots that a call on the market at `m` and the account at `q` moves. -/
def Apart (m q : Nat) : Prop := [m, wadd m 1, wadd m 2, q, wadd q 1].Pairwise (· ≠ ·)

/-- The shares that `assets` buy: rounded down. -/
def sharesFor (s : Own) (m assets : Nat) : Nat := assets * (supplyTotal s m + 1000000) / (supplyAssets s m + 1)

/-- The shares that `assets` cost: rounded up. -/
def sharesOf (total shares assets : Nat) : Nat := (assets * (shares + 1000000) + (total + 1 - 1)) / (total + 1)

/-- The runtime with the domain separator that its constructor wrote after it. -/
def Deployed (cd : TxCall) (separator : Bytes32) : Prop :=
  cd.chain.codeAt (cd.self % 2^160) = Verified.code ++ wordsBytes [separator.val]

/-- What an authorization is signed as (EIP-712). -/
def signedAs (cd : TxCall) (separator : Bytes32) (a : Authorization) : Nat :=
  keccakOf cd.toCall [(0x1901,30,2), (separator.val,0,32), (keccakOf cd.toCall [(AUTHORIZATION_TYPEHASH,0,32),
    (a.authorizer.val,0,32), (a.authorized.val,0,32), (boolWord a.isAuthorized,0,32), (a.nonce.val,0,32),
    (a.deadline.val,0,32)],0,32)]

def feeOf (s : Own) (m : Nat) : Nat := Market.fee.of (s.slot (Market.fee m) % W)

def recipientOf (s : Own) : Address := Address.ofWord (s.slot 1 % W)

/-- The words of a market and of one position in it. -/
structure Book where
  supplyAssets : Nat
  supplyTotal : Nat
  borrowAssets : Nat
  borrowTotal : Nat
  lastUpdate : Nat
  fee : Nat
  supplyShares : Nat
  borrowShares : Nat
  collateral : Nat

def bookOf (s : Own) (m q : Nat) : Book :=
  ⟨supplyAssets s m,supplyTotal s m,borrowAssets s m,borrowTotal s m,lastUpdate s m,feeOf s m,
    supplyShares s q,borrowShares s q,collateral s q⟩

/-- The account that a call names, for the seven methods that name one beside a
    market. -/
def accountOf (cd : TxCall) : Option Address :=
  let method := Prelude.selector cd.toCall
  if method = 0xa99aad89 ∨ method = 0x5c2bea49 ∨ method = 0x50d8cd4b ∨ method = 0x20b76e81 then
    some (Address.ofWord (cd.toCall 228))
  else if method = 0x238d6579 ∨ method = 0x8720316d then some (Address.ofWord (cd.toCall 196))
  else if method = 0xd8eabcb8 then some (Address.ofWord (cd.toCall 164))
  else none

/-- What `setAuthorizationWithSig` takes, and the separator that it hashes: the
    word after the runtime in the account. -/
def authorizationOf (cd : TxCall) : Authorization :=
  ⟨Address.ofWord (cd.toCall 4),Address.ofWord (cd.toCall 36),decide (cd.toCall 68 = 1),Word256.read cd.toCall 100,
    Word256.read cd.toCall 132⟩

def separatorOf (cd : TxCall) : Bytes32 := ⟨wordAt (ownData 1 cd) 0,Kernel.loadWord_lt _ _⟩

/-- The call carries a signature of the account whose authorization it sets. -/
def Signed (cd : TxCall) : Prop :=
  precompileWord cd.toCall .ecRecover ([signedAs cd (separatorOf cd) (authorizationOf cd),cd.toCall 164,cd.toCall 196,
    cd.toCall 228].flatMap wordBytes) = some (authorizationOf cd).authorizer.val

/-- What interest does to the books of a market and of the fee recipient. -/
structure Accrued (b b' : Book) : Prop where
  assets : b'.supplyAssets + b.borrowAssets = b.supplyAssets + b'.borrowAssets ∧ b.borrowAssets ≤ b'.borrowAssets
  shares : b'.supplyTotal + b.supplyShares = b.supplyTotal + b'.supplyShares ∧ b.supplyShares ≤ b'.supplyShares
  same : b'.borrowTotal = b.borrowTotal ∧ b'.fee = b.fee ∧ b'.borrowShares = b.borrowShares
      ∧ b'.collateral = b.collateral

/-- What a method does to the books of a market and of the account `who`, after
    interest. `seen` is the state when the method checked who calls it: a rate
    model is asked after that. A sum of shares moves with those of `who`. -/
inductive Change (cd : TxCall) (seen : Own) (who : Address) (b b' : Book) : Prop
  | supplied (more : b.supplyAssets ≤ b'.supplyAssets ∧ b.supplyShares ≤ b'.supplyShares)
      (sum : b'.supplyTotal + b.supplyShares = b.supplyTotal + b'.supplyShares)
      (same : b'.borrowAssets = b.borrowAssets ∧ b'.borrowTotal = b.borrowTotal ∧ b'.fee = b.fee ∧
        b'.borrowShares = b.borrowShares ∧ b'.collateral = b.collateral)
  | withdrawn (may : Trusted cd seen who) (left : b.borrowAssets ≤ b'.supplyAssets)
      (sum : b'.supplyTotal + b.supplyShares = b.supplyTotal + b'.supplyShares)
      (same : b'.borrowAssets = b.borrowAssets ∧ b'.borrowTotal = b.borrowTotal ∧ b'.fee = b.fee ∧
        b'.borrowShares = b.borrowShares ∧ b'.collateral = b.collateral)
  | borrowed (may : Trusted cd seen who) (left : b'.borrowAssets ≤ b.supplyAssets)
      (sum : b'.borrowTotal + b.borrowShares = b.borrowTotal + b'.borrowShares)
      (same : b'.supplyAssets = b.supplyAssets ∧ b'.supplyTotal = b.supplyTotal ∧ b'.fee = b.fee ∧
        b'.supplyShares = b.supplyShares ∧ b'.collateral = b.collateral)
  | repaid (less : b'.borrowAssets ≤ b.borrowAssets ∧ b'.borrowShares ≤ b.borrowShares)
      (sum : b'.borrowTotal + b.borrowShares = b.borrowTotal + b'.borrowShares)
      (same : b'.supplyAssets = b.supplyAssets ∧ b'.supplyTotal = b.supplyTotal ∧ b'.fee = b.fee ∧
        b'.supplyShares = b.supplyShares ∧ b'.collateral = b.collateral)
  | pledged (more : b.collateral ≤ b'.collateral) (same : {b with collateral := b'.collateral} = b')
  | released (may : Trusted cd seen who) (same : {b with collateral := b'.collateral} = b')
  /-- Of an account that owes something. What is written off is lost to those
      who supplied. -/
  | liquidated (called : Prelude.selector cd.toCall = 0xd8eabcb8) (owes : b.borrowShares ≠ 0)
      (less : b'.borrowShares ≤ b.borrowShares)
      (lost : b'.borrowAssets + b.supplyAssets ≤ b.borrowAssets + b'.supplyAssets)
      (sum : b'.borrowTotal + b.borrowShares = b.borrowTotal + b'.borrowShares)
      (same : b'.supplyTotal = b.supplyTotal ∧ b'.fee = b.fee ∧ b'.supplyShares = b.supplyShares)

/-- `t` is `s` but for the market at `m` and the position at `q`. -/
def Elsewhere (m q : Nat) (s t : Own) : Prop :=
  ∀ k, k ≠ m → k ≠ wadd m 1 → k ≠ wadd m 2 → k ≠ q → k ≠ wadd q 1 → t.slot k = s.slot k

/-- One step of a call, from `s` to `t`. A method makes at most two of them, the
    first for interest, and none after it has called anyone but the rate model. -/
inductive Effect (cd : TxCall) (seen s t : Own) : Prop
  | accrued (rest : Elsewhere (marketAt cd (idOf cd (paramsOf cd)))
        (positionAt cd (idOf cd (paramsOf cd)) (recipientOf s).val) s t)
      (change : let m := marketAt cd (idOf cd (paramsOf cd))
        let q := positionAt cd (idOf cd (paramsOf cd)) (recipientOf s).val
        Apart m q → Accrued (bookOf s m q) (bookOf t m q))
  | changed (who : Address) (named : accountOf cd = some who)
      (rest : Elsewhere (marketAt cd (idOf cd (paramsOf cd))) (positionAt cd (idOf cd (paramsOf cd)) who.val) s t)
      (change : let m := marketAt cd (idOf cd (paramsOf cd))
        let q := positionAt cd (idOf cd (paramsOf cd)) who.val
        Apart m q → Change cd seen who (bookOf s m q) (bookOf t m q))
  /-- `setFee`. -/
  | priced (rest : ∀ k, k ≠ wadd (marketAt cd (idOf cd (paramsOf cd))) 2 → t.slot k = s.slot k)
      (low : feeOf t (marketAt cd (idOf cd (paramsOf cd))) ≤ MAX_FEE.val)
  /-- `createMarket`. -/
  | created (rest : ∀ k, k ≠ wadd (marketAt cd (idOf cd (paramsOf cd))) 2 →
        (∀ i, i < 5 → k ≠ wadd (hashPair cd (idOf cd (paramsOf cd)) 8) i) → t.slot k = s.slot k)
      (same : (∀ i, i < 5 → wadd (marketAt cd (idOf cd (paramsOf cd))) 2 ≠ wadd (hashPair cd (idOf cd
          (paramsOf cd)) 8) i) →
        feeOf t (marketAt cd (idOf cd (paramsOf cd))) = feeOf s (marketAt cd (idOf cd (paramsOf cd))))
  | owner (new : Address) (is : t.slot = (s.sstore 0 new.val).slot)
  | recipient (called : Prelude.selector cd.toCall = 0xe74b981b)
      (is : t.slot = (s.sstore 1 (Address.ofWord (cd.toCall 4)).val).slot)
  | model (is : t.slot = (s.sstore (hashPair cd (Address.ofWord (cd.toCall 4)).val 4) 1).slot)
  | ratio (low : cd.toCall 4 < WAD.val) (is : t.slot = (s.sstore (hashPair cd (cd.toCall 4) 5) 1).slot)
  | allowed (on : Bool) (is : t.slot = (s.sstore (allowedAt cd (Address.ofWord cd.sender).val
      (Address.ofWord (cd.toCall 4)).val) (boolWord on)).slot)
  | signed (ok : Signed cd) (next : Nat) (on : Bool)
      (is : t.slot = ((s.sstore (nonceAt cd (Address.ofWord (cd.toCall 4)).val) next).sstore (allowedAt cd
        (Address.ofWord (cd.toCall 4)).val (Address.ofWord (cd.toCall 36)).val) (boolWord on)).slot)

/-- An invariant that each step keeps. -/
def Closed (I : Own → Prop) (cd : TxCall) : Prop := ∀ seen s t, I seen → I s → Effect cd seen s t → I t

/-- The slot of the fee recipient is none of those that interest writes. -/
def Low (I : Own → Prop) (cd : TxCall) : Prop := (∀ i, i < 3 → wadd (marketAt cd (idOf cd (paramsOf cd))) i ≠ 1) ∧
  ∀ s, I s → ∀ i, i < 2 → wadd (positionAt cd (idOf cd (paramsOf cd)) (recipientOf s).val) i ≠ 1

/-- What is watched: the market in slots from `market` on, the positions in it
    of `accounts`, each from `seat` of the account on, and more slots by
    themselves. -/
structure Site where
  market : Nat
  seat : Nat → Nat
  accounts : List Nat
  extra : List Nat

namespace Site

/-- A watched slot. Slot 1 has the fee recipient, whose shares interest adds to. -/
def Slot (w : Site) (k : Nat) : Prop := k ∈ 1 :: w.market :: wadd w.market 1 :: wadd w.market 2 :: w.extra ∨
  ∃ a ∈ w.accounts, k = w.seat a ∨ k = wadd (w.seat a) 1

/-- No two of the watched slots are the same, and the owner is in none. -/
structure Apart (w : Site) : Prop where
  market : w.market < W ∧ ∀ i, i < 3 → wadd w.market i ≠ 1
  seats : ∀ a ∈ w.accounts, w.seat a < W
  extra : ∀ q ∈ w.extra, q < W ∧ q ≠ 1 ∧ ∀ i, i < 3 → q ≠ wadd w.market i
  accounts : ApartOn w.seat 2 w.accounts (1 :: w.market :: wadd w.market 1 :: wadd w.market 2 :: w.extra)
  owner : ¬ w.Slot 0

/-- What is asked of a call. It works on the watched market, or on one with
    none of the watched slots, and the account that it names in the watched one
    is on the list. What else it can write is not watched. Each is about a few
    hashes of the calldata and of the accounts on the list. Nothing is asked of
    amounts, the value, the caller or the state. -/
structure Meets (w : Site) (cd : TxCall) : Prop where
  market : let m := marketAt cd (idOf cd (paramsOf cd)); let at_ := positionAt cd (idOf cd (paramsOf cd))
    (m = w.market ∧ (∀ a ∈ w.accounts, at_ a = w.seat a) ∧ ∀ who, accountOf cd = some who → who.val ∈ w.accounts) ∨
    (∀ i, i < 3 → ¬ w.Slot (wadd m i)) ∧
      ∀ who : Address, who.val ∈ w.accounts ∨ accountOf cd = some who → ∀ i, i < 2 → ¬ w.Slot (wadd (at_ who.val) i)
  recipient : Prelude.selector cd.toCall = 0xe74b981b → (Address.ofWord (cd.toCall 4)).val ∈ w.accounts
  params : ∀ i, i < 5 → ¬ w.Slot (wadd (hashPair cd (idOf cd (paramsOf cd)) 8) i)
  irm : ¬ w.Slot (hashPair cd (Address.ofWord (cd.toCall 4)).val 4)
  /-- A limit of 100% or more is refused. -/
  lltv : cd.toCall 4 < WAD.val → ¬ w.Slot (hashPair cd (cd.toCall 4) 5)
  own : ¬ w.Slot (allowedAt cd (Address.ofWord cd.sender).val (Address.ofWord (cd.toCall 4)).val)
  /-- An authorization without a signature is refused. -/
  signed : Signed cd → ¬ w.Slot (nonceAt cd (Address.ofWord (cd.toCall 4)).val) ∧
    ¬ w.Slot (allowedAt cd (Address.ofWord (cd.toCall 4)).val (Address.ofWord (cd.toCall 36)).val)

/-- The words that the invariants are about. -/
def words (w : Site) (s : Own) (a : Nat) : Nat × Nat × Nat :=
  (supplyShares s (w.seat a),borrowShares s (w.seat a),collateral s (w.seat a))

/-- What `t` still has of `s` when no market changed: all but the fee, which is
    in its range, and the recipient, who is on the list. -/
structure Still (w : Site) (s t : Own) : Prop where
  recipient : recipientOf t = recipientOf s ∨ (recipientOf t).val ∈ w.accounts
  extra : ∀ q ∈ w.extra, t.slot q % W = s.slot q % W
  words : ∀ a ∈ w.accounts, w.words t a = w.words s a
  totals : supplyTotal t w.market = supplyTotal s w.market ∧ borrowTotal t w.market = borrowTotal s w.market
  assets : supplyAssets t w.market = supplyAssets s w.market ∧ borrowAssets t w.market = borrowAssets s w.market
  fee : feeOf t w.market = feeOf s w.market ∨ feeOf t w.market ≤ MAX_FEE.val

/-- A step on the watched market and one account in it. -/
structure Moved (w : Site) (who : Address) (s t : Own) : Prop where
  listed : who.val ∈ w.accounts
  recipient : recipientOf t = recipientOf s
  extra : ∀ q ∈ w.extra, t.slot q % W = s.slot q % W
  others : ∀ a ∈ w.accounts, a ≠ who.val → w.words t a = w.words s a

end Site

/-- Each total is the sum of what the accounts have. -/
structure Books (w : Site) (s : Own) : Prop where
  recipient : (recipientOf s).val ∈ w.accounts
  supply : BackedOn (supplyTotal · w.market) (fun s a => supplyShares s (w.seat a)) w.accounts s
  borrow : BackedOn (borrowTotal · w.market) (fun s a => borrowShares s (w.seat a)) w.accounts s

/-- The market owes no more than it was supplied with. -/
structure Covered (w : Site) (s : Own) : Prop where
  recipient : (recipientOf s).val ∈ w.accounts
  assets : borrowAssets s w.market ≤ supplyAssets s w.market

/-- The fee is in its range. -/
structure Fair (w : Site) (s : Own) : Prop where
  recipient : (recipientOf s).val ∈ w.accounts
  fee : feeOf s w.market ≤ MAX_FEE.val

/-- `K` holds of the supply shares, the borrow shares and the collateral of
    `who`, and none of the flags in `extra` is set. -/
structure Holds (w : Site) (who : Address) (K : Nat → Nat → Nat → Prop) (s : Own) : Prop where
  recipient : (recipientOf s).val ∈ w.accounts
  flags : ∀ q ∈ w.extra, s.slot q % W ≠ 1
  words : K (supplyShares s (w.seat who.val)) (borrowShares s (w.seat who.val)) (collateral s (w.seat who.val))

/-- A single watched slot keeps its word. -/
structure Stays (w : Site) (q v : Nat) (s : Own) : Prop where
  recipient : (recipientOf s).val ∈ w.accounts
  word : s.slot q % W = v

/-- Somebody else calls, whom `who` has not authorized: the flag is one of
    those that `Holds` says are not set. -/
def Stranger (w : Site) (who : Address) (cd : TxCall) : Prop :=
  Address.ofWord cd.sender ≠ who ∧ allowedAt cd who.val (Address.ofWord cd.sender).val ∈ w.extra

/-- What is kept of a market at once: the totals are the sums of the shares,
    the market owes no more than it was supplied with, the fee is at most 25%
    and no watched flag is set, such as that of a limit of 100% or more. -/
structure Solid (w : Site) (s : Own) : Prop where
  books : Books w s
  fair : Fair w s
  covered : Covered w s
  flags : ∀ q ∈ w.extra, s.slot q % W ≠ 1

/-- The method reverts with this message. Nothing that it did stays. -/
def Refuses (cd : TxCall) (s : Own) {α : Type} (x : Tx α) (message : String) : Prop :=
  x cd s = .reverts (stringPayload message)

/-- One of the two amounts is given and the other is zero. -/
def OneOf (assets shares : U256) : Prop := ¬ (assets.val = 0 ↔ shares.val = 0)

/-- What a call of a method has to look like: its selector, no ether and at
    least the words of its arguments. Bytes after them are allowed. -/
structure CallOf (cd : TxCall) (selector words : Nat) : Prop where
  selected : wshr 224 (cd.toCall 0) = selector
  free : callValue cd.toCall = 0
  size : 4 + 32 * words ≤ dataSize cd.toCall

/-- The first five words of the calldata are a market. -/
def Named (cd : TxCall) : Prop :=
  cd.toCall 4 < 2^160 ∧ cd.toCall 36 < 2^160 ∧ cd.toCall 68 < 2^160 ∧ cd.toCall 100 < 2^160

/-- The deployed code reverts with this message. -/
def CodeRefuses (cd : TxCall) (s : Own) (separator : Bytes32) (message : String) : Prop :=
  Runs cd s (Verified.code ++ wordsBytes [separator.val]) (.reverts (stringPayload message))

/-- A hash for this check alone: of a pair it keeps the second word. -/
def toy (bs : List Nat) : Nat := 100 + 10 * beNat (bs.drop 32) 0

/-- Another hash for this check alone. Of a pair it keeps the second word, and
    of the first whether it is odd where an account or its flags are named and
    whether it is 100% or more where a limit is. -/
def parity (bs : List Nat) : Nat :=
  let b := beNat (bs.drop 32) 0
  let a := beNat (bs.take 32) 0
  100 + 10 * b + (if b = 120 then 2 * (a % 2) else if b = 6 then a % 2 else if b = 5 ∧ WAD.val ≤ a then 1 else 0)

def E18 : Nat := 1000000000000000000

def lent : Own where
  store.slot q :=
    if q = 130 then 100 * E18 + 100 * E18 * 1000000 * 2^128
    else if q = 131 then 50 * E18 + 50 * E18 * 1000000 * 2^128
    else if q = 132 then 1000
    else if q = 1301 then E18 * 1000000 + 10 * E18 * 2^128
    else 0
  store.temp _ := 0
  store.balance := 0
  logs := []

def borrower : TxCall where
  data _ := 0
  size := 0
  value := 0
  chain.hash := toy
  caller := 1
  static := false
  self := 2
  blockCtx := ⟨1000,1,1,0,0,0,0,1,0,0,fun _ => 0,fun _ => 0,0⟩

/-- The loan token, the collateral, the oracle and the rate model, and a limit
    of 80%. -/
def pair : MarketParams := ⟨⟨16,by decide⟩,⟨17,by decide⟩,⟨18,by decide⟩,⟨19,by decide⟩,
  ⟨800000000000000000,by decide⟩⟩

end MorphoSpec
