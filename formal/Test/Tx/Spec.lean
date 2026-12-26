/- The library for Specs under `Tx/Spec`, on a source of two methods: a total
   that is the sum of what the accounts hold, kept through a call in the middle
   of a method and through the calls that come back, and what a call with a
   given selector runs. `benchmarks/morpho-blue` uses the same at its size. -/
import Tarn.Tx.Spec.Apart
import Tarn.Tx.Spec.Backed
import Tarn.Tx.Spec.Invariant
import Tarn.Tx.Spec.Methods
import Tarn.Tx.Spec.Upholds
import Tarn.Tx.Dispatch

namespace Test.Spec
open Tarn hiding dispatch
open Tarn.Tx Tarn.Surface

storage! Bank { total : U256, held : Mapping Address U256 }

@[external "mint(address,uint256)"]
def mint (who : Address) (amount : U256) : Tx Unit := do
  Bank.total.set (← (← Bank.total.get) + amount)
  Bank.held.set who (← (← Bank.held.get who) + amount)
  let _ ← Tx.call who.val 0 (← gas) []

@[external "held(address)(uint256)"]
def held (who : Address) : View U256 := Bank.held.get who

tx_dispatch bank [mint, held]

/-! ### A total and its parts -/

def keyOf (cd : TxCall) (who : Nat) : Nat := hashPair cd who 1

/-- The accounts of `hs` hold the total. -/
def Full (cd : TxCall) (hs : List Nat) : Own → Prop :=
  BackedOn (·.slot 0 % W) (fun s a => s.slot (keyOf cd a) % W) hs

section
variable {cd : TxCall} {hs : List Nat} (apart : ApartOn (keyOf cd) 1 hs [0])
include apart

private theorem ne_total {a : Nat} (h : a ∈ hs) : keyOf cd a ≠ 0 := by
  have := apart.rest a h 0 (by decide)
  rw [first_slot (show keyOf cd a < W from Nat.mod_lt _ (by decide))] at this
  exact fun e => this (e ▸ List.mem_cons_self)
private theorem ne_other {a b : Nat} (ha : a ∈ hs) (hb : b ∈ hs) (ne : a ≠ b) : keyOf cd a ≠ keyOf cd b := by
  have := apart.ne ha hb ne (i := 0) (j := 0) (by decide) (by decide)
  rwa [first_slot (show keyOf cd a < W from Nat.mod_lt _ (by decide)),
    first_slot (show keyOf cd b < W from Nat.mod_lt _ (by decide))] at this

/-- The total and one account move together before anybody else is called. -/
theorem mint_keeps {who : Address} {n : U256} (mem : who.val ∈ hs) :
    Does (Full cd hs) cd (Full cd hs) (mint who n) fun _ => Full cd hs := by
  have t0 := ne_total apart mem
  refine .last (.enter (R := fun s t => t = s) (fun s i => ?_) fun _ _ => rfl)
  unfold mint Bank.total.set Bank.held.set
  dsimp only [tx_field]
  refine .assoc (.find (φ := (·.val = s.slot 0 % W)) (fun t e => ⟨⟨s.slot 0 % W,Nat.mod_lt _ (by decide)⟩,rfl,?_⟩)
    fun x hx => ?_)
  · subst e; rfl
  refine .assoc (.yields Yields.add fun y hy => .assoc (.write (P' := (· = s.sstore 0 y.val)) (fun _ e => e ▸ rfl) ?_))
  refine .assoc (.find (φ := (·.val = s.slot (keyOf cd who.val) % W)) (fun t e =>
    ⟨⟨s.slot (keyOf cd who.val) % W,Nat.mod_lt _ (by decide)⟩,rfl,?_⟩) fun u hu => ?_)
  · subst e
    refine Eq.trans (show _ = RunWith.pure (⟨(s.sstore 0 y.val).slot (keyOf cd who.val) % W,_⟩ : U256) _ from rfl) ?_
    simp only [t0, tx_frame]
  refine .assoc (.yields Yields.add fun z hz => .assoc (.assoc (.look (v := keyOf cd who.val) (fun _ => rfl) ?_)))
  refine .write (P' := Full cd hs) (fun t e => ?_) ?_
  · subst e
    have dy := Nat.mod_eq_of_lt y.bound
    have dz := Nat.mod_eq_of_lt z.bound
    refine i.step (apart.distinct (by decide)) mem (fun a ha ne => ?_) ?_
    · simp only [ne_other apart ha mem ne, ne_total apart ha, tx_frame]
    · simp only [t0, t0.symm, tx_frame]
      omega
  · tx_vc
    all_goals exact fun _ i => i

/-- Every call, if those that come back mint to the accounts of the list. -/
theorem bank_keeps {s : Own} (i : Full cd hs s) (listed : (Address.ofWord (cd.toCall 4)).val ∈ hs) :
    Run.wp (Preserves (Full cd hs)) (bank cd s) (Leaves (Full cd hs)) := by
  refine External.dispatch_all (P := (Run.wp _ · _)) (fun _ => trivial) ?_
  simp only [bank.methods, List.forall_mem_cons]
  refine ⟨fun _ xs dec => ?_,fun _ xs _ => ?_,nofun⟩
  · change Run.wp _ ((External.quiet (mint _ _)) cd s) _
    rw [dec.address_eq.1]
    exact (mint_keeps apart listed).quiet i
  · dsimp only [External.method, External.run]
    exact Does.reads i
end

/-- Two accounts, and a hash that keeps their slots apart from each other and
    from the total. -/
example : ApartOn (fun a => 100 + a) 1 [1,2] [0] := ⟨by decide,by decide⟩
/-- An account that is there twice shares its slot with itself. -/
example : ¬ ApartOn (fun a => 100 + a) 1 [1,1] [0] := fun h => absurd (h.distinct (by decide)) (by decide)
/-- Before anybody holds something, and no more than the total. -/
example (cd : TxCall) (s : Own) (none : ∀ q, s.slot q = 0) : Full cd [1,2] s :=
  .empty (by simp only [none]; rfl) fun _ _ => by simp only [none]; rfl
example {cd : TxCall} {s : Own} (h : Full cd [1,2] s) : s.slot (keyOf cd 2) % W ≤ s.slot 0 % W := h.le (by decide)

/-! ### A call by its selector -/

example (cd : TxCall) (s : Own) (sel : Prelude.selector cd.toCall = 0x40c10f19) (pay : callValue cd.toCall = 0)
    (size : 68 ≤ dataSize cd.toCall) (small : cd.toCall 4 < 2^160) :
    bank cd s = External.quiet (mint (Address.ofWord (cd.toCall 4)) (Word256.read cd.toCall 36)) cd s :=
  External.dispatch_method (m := bank.methods[0]) (xs := (Address.ofWord (cd.toCall 4),Word256.read cd.toCall 36,()))
    bank.distinct (List.getElem_mem _) sel (.inr pay) size (.address small (.word (.nil _)))

/-- A flag, a word of bytes and a number below a bound, as calldata has them. -/
example (cd : Call) (flag : cd 4 < 2) (small : cd 68 < 256) :
    ABI.Decodes cd 3 [.bool,.bytes32,.field 256] 0
      (decide (cd 4 = 1),Word256.read cd 36,⟨cd 68,small⟩,()) :=
  .flag flag (.digest (.field (p := 256) (i := 2) small (.nil _)))

/-! ### What the EthLib bridge takes -/

theorem mint_plain {who : Address} {n : U256} : (mint who n).Plain := by
  tx_plain [mint, Bank.total.set, Bank.held.set]

/-- An invariant for the calls that mint to somebody on the list, with the
    slots apart under the hash `h`. -/
example (h : List Nat → Nat) (hs : List Nat) (at_ : TxCall) (same : at_.chain.hash = h)
    (apart : ApartOn (keyOf at_) 1 hs [0]) :
    Upholds (fun cd => cd.chain.hash = h ∧ (Address.ofWord (cd.toCall 4)).val ∈ hs) (Full at_ hs) bank where
  same e i := i.kept (e.slot 0 (by decide)) fun a _ => e.slot (keyOf at_ a) (Nat.mod_lt _ (by decide))
  plain cd s _ := by
    refine External.dispatch_all (P := fun r => r.allAsks _) (fun _ => trivial) ?_
    simp only [bank.methods, List.forall_mem_cons]
    refine ⟨fun _ xs _ => (mint_plain.bind fun _ => .pure _).ofRun cd s,fun _ xs _ => ?_,nofun⟩
    dsimp only [External.run]
    exact (Tx.Plain.reads _).ofRun cd s
  ends cd s ok i := by
    have key : keyOf at_ = keyOf cd := by funext a; unfold keyOf hashPair; rw [same, ok.1]
    unfold Full at i ⊢
    rw [key] at i apart ⊢
    exact bank_keeps apart i ok.2

/-- A call that runs foreign code as the account is not plain, wherever it is. -/
example (cd : TxCall) (s : Own) : ¬ (Tx.delegate 7 0 [] >>= fun r => pure r.1).Plain := fun h => nomatch (h cd s).1
example : (Tx.static 7 0 [] >>= fun r => pure r.1).Plain := by unfold Tx.Plain; exact .bind Tx.Plain.static fun _ => .pure _

/-! ### Arithmetic -/

def down (a b c : U256) : Tx U256 := do (← a * b) / c

/-- What it gives where it gives something, and when it does. -/
example (a b c : U256) : Yields (down a b c) fun d => d.val = a.val * b.val / c.val := Yields.mulDivDown
example (a b c : U256) (cd : TxCall) (s : Own) (h : a.val * b.val < W) (d : c.val ≠ 0) :
    down a b c cd s = .pure ⟨a.val * b.val / c.val,Nat.lt_of_le_of_lt (Nat.div_le_self ..) h⟩ s := Ran.mulDivDown h d
example (a b c : U256) : OnlyReads (down a b c) := by unfold down; infer_instance

/-- A loop over an array of the call that answers with another. -/
def loads (slots : CallArray Bytes32) : Tx (List Nat) := tarn_do
  let mut out : List Nat := []
  for i in [0:slots.len] do
    let slot ← slots.item i
    let x ← readSlot slot.val
    if x.val = 0 then break
    out := out ++ [x.val]
  returnBytes (encoded [.ofWords out])

example (slots : CallArray Bytes32) : OnlyReads (loads slots) := by unfold loads; infer_instance

/-! ### Rules found by their mark -/

section
variable {β : Type} {I P : Own → Prop} {cd : TxCall} {T : β → Own → Prop}

@[tx_vc_rule] theorem seeTotal {f : U256 → Tx β}
    (g : ∀ x : U256, Does I cd (fun s => P s ∧ s.slot 0 % W = x.val) (f x) T) :
    Does I cd P (liftM Bank.total.get >>= f) T := .theSlot (fun _ => rfl) g
@[tx_vc_rule] theorem yields_down {a b c : U256} : Yields (down a b c) fun d => d.val * c.val ≤ a.val * b.val :=
  Yields.mulDivDown.mono fun _ e => e ▸ Nat.div_mul_le_self ..

def partOf (b c : U256) : Tx U256 := do down (← Bank.total.get) b c

example (b c : U256) : Does I cd P (partOf b c) fun y s => P s ∧ y.val * c.val ≤ s.slot 0 % W * b.val := by
  refine .last ?_
  unfold partOf
  tx_vc
  exact fun s h => ⟨h.1,by rw [h.2]; assumption⟩
end

/-- What was found under a premise, and claims about words one by one. -/
example (p : Prop) (h : p) (a b c : Nat) (e : p → a = b) : a + c = c + b ∧ b ≤ a := by
  tx_given h
  tx_sums

/-! ### Axioms -/

/-- info: 'Test.Spec.bank_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bank_keeps

/-! `Tx/Spec/Apart` -/

/-- info: 'Tarn.Tx.ApartOn.ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms ApartOn.ne

/-! `Tx/Spec/Backed` -/

/-- info: 'Tarn.Tx.BackedOn.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BackedOn.step

/-- info: 'Tarn.Tx.BackedOn.le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BackedOn.le

/-- info: 'Tarn.Tx.BackedOn.empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BackedOn.empty

/-! `Tx/Spec/May` -/

/-- info: 'Tarn.Tx.Yields.mulDivUp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Yields.mulDivUp

/-- info: 'Tarn.Tx.OnlyReads.view' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OnlyReads.view

/-- info: 'Tarn.Tx.OnlyReads.loop' depends on axioms: [propext] -/
#guard_msgs in #print axioms OnlyReads.loop

/-- info: 'Tarn.Tx.Ran.mulDivUp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ran.mulDivUp

/-! `Tx/Spec/Invariant` -/

/-- info: 'Tarn.Tx.Does.bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Does.bind

/-- info: 'Tarn.Tx.Does.call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Does.call

/-- info: 'Tarn.Tx.Does.query' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Does.query

/-- info: 'Tarn.Tx.Does.run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Does.run

/-! `Tx/Spec/Methods` -/

/-- info: 'Tarn.Tx.External.dispatch_decoded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms External.dispatch_decoded

/-- info: 'Tarn.Tx.External.dispatch_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms External.dispatch_all

/-- info: 'Tarn.Tx.External.dispatch_method' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms External.dispatch_method

open Lean in
/- All else in those five modules rests on no other axiom either. -/
run_cmd do
  let env ← getEnv
  let mut seen : Nat := 0
  for (name,_) in env.constants.map₁ do
    let some i := env.getModuleIdxFor? name | continue
    let of := env.header.moduleNames[i.toNat]!
    if name.isInternalDetail || !(`Tarn.Tx.Spec).isPrefixOf of then continue
    seen := seen + 1
    for ax in ← collectAxioms name do
      unless ax == ``propext || ax == ``Quot.sound do throwError "{name} of {of} depends on {ax}"
  unless 100 ≤ seen do throwError "only {seen} names of the five modules were found"

end Test.Spec
