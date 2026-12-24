/- The rules of `Tx/Rules`, `Tx/Frame` and `Tx/Triples` on small sources: each
   kind of field reads what was put in it and keeps its neighbours, mapping
   slots under a visible hypothesis, all five checked operations, a transient
   word, a SELFDESTRUCT in a postcondition, and `vcgen`. And a callee that
   calls back, by `Tx/Reenter`. -/
import Tarn.Tx.Triples
import Tarn.Tx.Frame
import Tarn.Tx.Reenter
import Tarn.Tx.Dispatch
import Tarn.Surface.StdDo

set_option experimental.vcgen true

namespace RulesTest
open Tarn hiding dispatch
open Tarn.Tx Std.WP

storage! Pot {
  owner : Address, shut : Bool, fee : U16, nonce : U64,
  total : U256, shares : U256,
  held : Mapping Address U256
}

variable {allowed : Allowed} (cd : TxCall) (s : Own)

/-! A field after a write of it, and its neighbours. -/

/-- What a write and a read of the same field end in: the word, unless the
    frame is static or the word does not fit. -/
def Reads (v : Nat) (fits : Prop) (kept : Own → Prop) (cd : TxCall) : Resolved → Prop
  | .returns out t => out = [v] ∧ kept t
  | .reverts e => e = [] ∧ ¬ fits
  | .halts => cd.static = true
  | _ => False

example (v : Address) :
    Run.wp allowed ((do Pot.owner.set v; let r ← Pot.owner.get; pure [r.val] : Tx (List Nat)) cd s)
      (Reads v.val True (fun t => Pot.shut.of (t.slot 0) = Pot.shut.of (s.slot 0 % W) ∧
        Pot.fee.of (t.slot 0) = Pot.fee.of (s.slot 0 % W) ∧ Pot.nonce.of (t.slot 0) = Pot.nonce.of (s.slot 0 % W) ∧
        t.slot 1 = s.slot 1) cd) := by
  simp +contextual only [Pot.owner.get, Pot.owner.set, Pot.shut.of, Pot.fee.of, Pot.nonce.of, Reads, tx_wp, tx_frame]

example (v : Bool) :
    Run.wp allowed ((do Pot.shut.set v; let r ← Pot.shut.get; pure [boolWord r] : Tx (List Nat)) cd s)
      (Reads (boolWord v) True (fun t => Pot.owner.of (t.slot 0) = Pot.owner.of (s.slot 0 % W) ∧
        Pot.fee.of (t.slot 0) = Pot.fee.of (s.slot 0 % W)) cd) := by
  simp +contextual only [Pot.shut.get, Pot.shut.set, Pot.owner.of, Pot.fee.of, Reads, tx_wp, tx_frame]

example (v : U256) :
    Run.wp allowed ((do Pot.fee.set v; let r ← Pot.fee.get; pure [r.val] : Tx (List Nat)) cd s)
      (Reads v.val (v.val < 2^16) (fun t => Pot.owner.of (t.slot 0) = Pot.owner.of (s.slot 0 % W) ∧
        Pot.shut.of (t.slot 0) = Pot.shut.of (s.slot 0 % W) ∧
        Pot.nonce.of (t.slot 0) = Pot.nonce.of (s.slot 0 % W)) cd) := by
  simp +contextual only [Pot.fee.get, Pot.fee.set, Pot.owner.of, Pot.shut.of, Pot.nonce.of, Reads, tx_wp, tx_frame]
  omega

example (v : U256) :
    Run.wp allowed ((do Pot.total.set v; let r ← Pot.total.get; pure [r.val] : Tx (List Nat)) cd s)
      (Reads v.val True (fun t => t.slot 0 = s.slot 0 ∧ t.slot 2 = s.slot 2) cd) := by
  simp +contextual only [Pot.total.get, Pot.total.set, Reads, tx_wp, tx_frame]

/-- Two entries of a mapping. That their slots differ is a hypothesis: the hash
    is a parameter of the model. -/
example (a b : Address) (v : U256)
    (apart : [Pot.total, hashPair cd a.val 3, hashPair cd b.val 3].Pairwise (· ≠ ·)) :
    Run.wp allowed ((do
        Pot.held.set a v; let r ← Pot.held.get a; let o ← Pot.held.get b; pure [r.val, o.val] : Tx (List Nat)) cd s)
      (fun
        | .returns out t => out = [v.val, s.slot (hashPair cd b.val 3) % W] ∧ t.slot Pot.total = s.slot Pot.total
        | .halts => cd.static = true
        | _ => False) := by
  simp only [tx_apart] at apart
  simp +contextual only [Pot.held.get, Pot.held.set, apart, tx_wp, tx_frame]

/-! A struct in a mapping: fields that share a slot, and slots of one struct. -/

struct! Loan { assets : U128, shares : U128, since : U64, open_ : Bool, borrower : Address, limit : U256 }
storage! Desk { count : U256, loan : Mapping Bytes32 Loan }

/-- A write of one field reads back, and leaves the one beside it, the slots
    after it and the rest of the storage. No hypothesis about the hash: they
    are slots of one struct. -/
example (id : Bytes32) (v : U256) :
    let base := hashPair cd id.val 1
    Run.wp allowed ((do
        let m ← Desk.loan.at id
        Loan.shares.setAt m v
        let r ← Loan.shares.getAt m; let o ← Loan.assets.getAt m; pure [r.val, o.val] : Tx (List Nat)) cd s)
      (fun
        | .returns out t => out = [v.val, Loan.assets.of (s.slot base % W)] ∧
            t.slot (Loan.since base) = s.slot (Loan.since base) ∧ t.slot (Loan.limit base) = s.slot (Loan.limit base)
        | .reverts e => e = [] ∧ 2^128 ≤ v.val
        | .halts => cd.static = true
        | _ => False) := by
  simp +contextual only [Desk.loan.at, Loan.shares.setAt, Loan.shares.getAt, Loan.assets.getAt, Loan.assets.of,
    Loan.since, Loan.limit, tx_wp, tx_frame]
  omega

/-- Three fields of one slot by their paths, and another loan. That the two
    loans lie apart is a hypothesis, as for any two entries. -/
example (a b : Bytes32) (who : Address)
    (apart : [hashPair cd a.val 1, wadd (hashPair cd a.val 1) 1, wadd (hashPair cd b.val 1) 1].Pairwise (· ≠ ·)) :
    let slot (id : Bytes32) := Loan.since (hashPair cd id.val 1)
    Run.wp allowed ((do
        Desk.loan.borrower.set a who; Desk.loan.open_.set a true
        let r ← Desk.loan.borrower.get a; let o ← Desk.loan.borrower.get b; pure [r.val, o.val] : Tx (List Nat)) cd s)
      (fun
        | .returns out t => out = [who.val, Loan.borrower.of (s.slot (slot b) % W)] ∧
            Loan.open_.of (t.slot (slot a)) = 1 ∧ Loan.since.of (t.slot (slot a)) = Loan.since.of (s.slot (slot a) % W)
        | .halts => cd.static = true
        | _ => False) := by
  simp only [tx_apart] at apart
  simp +contextual only [Desk.loan.borrower.set, Desk.loan.open_.set, Desk.loan.borrower.get, Loan.borrower.setAt,
    Loan.open_.setAt, Loan.borrower.getAt, Loan.borrower.of, Loan.open_.of, Loan.since.of, Loan.since, apart, tx_wp, tx_frame]

/-! A transient word and a write after it. -/

example (v : Nat) :
    Run.wp allowed ((do tstore 5 v; sstore 5 1; let r ← tload 5; pure [r] : Tx (List Nat)) cd s)
      (fun
        | .returns out t => out = [v % W] ∧ t.logs = s.logs ∧ t.slot 5 = 1
        | .halts => cd.static = true
        | _ => False) := by
  simp +contextual only [tx_wp, tx_frame]

/-! The five checked operations, whose values are those of `Nat`. -/

def quote (n : U256) : Tx (List Nat) := tarn_do
  let total ← Pot.total.get
  let shares ← Pot.shares.get
  let scaled ← n * shares
  let part ← scaled / total
  let rest ← scaled % total
  let left ← total - rest
  let next ← shares + part
  Pot.shares.set next
  return [part.val, left.val]

theorem quote_ends (n : U256) :
    let total := s.slot 1 % W
    let scaled := n.val * (s.slot 2 % W)
    Run.wp allowed (quote n cd s) fun
      | .returns out t => out = [scaled / total, total - scaled % total] ∧
          t.slot 2 = s.slot 2 % W + scaled / total ∧ total ≠ 0
      | .reverts e => e = Surface.panicPayload 0x12 ∧ total = 0 ∨
          e = Surface.panicPayload 0x11 ∧ (W ≤ scaled ∨ W ≤ s.slot 2 % W + scaled / total)
      | .halts => cd.static = true
      | _ => False := by
  simp +contextual only [quote, Pot.total.get, Pot.shares.get, Pot.shares.set, tx_wp, tx_frame]
  exact fun _ some less => absurd (Nat.mod_lt _ (Nat.pos_of_ne_zero some)) (Nat.lt_asymm less)

/-- info: 'RulesTest.quote_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms quote_ends

/-! Questions. `Locked` says what the store holds after a call, and nothing
is known of an answer that has no assumption. -/

/-- Pays under the lock. A payee that fails is noted, and the rest goes on. -/
def pay (dst : Address) (n : U256) : Tx (List Nat) := tarn_do
  tstore 0 1
  let before ← Pot.total.get
  Tx.tryCall (Tx.call dst.val n.val 50000 []) (fun _ => pure ()) fun _ => Pot.shut.set true
  let after ← Pot.total.get
  return [before.val, after.val]

example (dst : Address) (n : U256) :
    Run.wp (Locked 0) (pay dst n cd s) fun
      | .returns out _ => out = [s.slot 1 % W, s.slot 1 % W]
      | .halts => cd.static = true
      | _ => False := by
  simp +contextual only [pay, Pot.total.get, Pot.shut.set, Own.same_iff, tx_wp, tx_frame]

/-- One word that another account answers with, or its data in a revert. -/
def ask (other : Address) : Tx (List Nat) := tarn_do
  let r ← Tx.static other.val 50000 []
  succeed r
  let size ← replySize r.2
  return [size]

example (other : Address) (answer : Bool × List Nat → Prop) :
    Run.wp (fun q _ a => match q, a with | .static .., r => answer r | _, _ => True) (ask other cd s) fun
      | .returns out t => t = s ∧ ∃ d, answer (true,d) ∧ out = [d.length % W]
      | .reverts e => ∃ d, answer (false,d) ∧ e = replyBytes d
      | _ => False := by
  simp only [ask, tx_wp]
  intro ⟨done,d⟩ given
  cases done
  · exact ⟨nofun,fun _ => ⟨d,given,rfl⟩⟩
  · exact ⟨fun _ => ⟨d,given,rfl⟩,nofun⟩

/-- A child, or the length of what its initcode reverted with. -/
def make (init : List Nat) : Tx (List Nat) := tarn_do
  Tx.tryCreate (Tx.create 0 none init) (fun a => pure [a]) fun d => do
    let size ← replySize d
    pure [size]

example (init : List Nat) (long : 49152 < init.length) :
    Run.wp allowed (make init cd s) (· = .halts) := by
  simp +contextual only [make, long, tx_wp]

example (init : List Nat) (live : cd.static = false) (short : init.length ≤ 49152) :
    Run.wp (fun _ _ _ => True) (make init cd s) fun
      | .returns _ _ => True
      | _ => False := by
  simp +contextual only [make, live, short, tx_wp]

/-- The signer that precompile 1 answers, or a revert without data. -/
def signer (h v r t : Nat) : Tx (List Nat) := tarn_do
  let who ← Tx.recover h v r t
  return [who]

example (h v r t : Nat) :
    Run.wp allowed (signer h v r t cd s) fun
      | .returns out u => u = s ∧ ∃ w, out = [w] ∧
          precompileWord cd.toCall .ecRecover ([h,v,r,t].flatMap wordBytes) = some w
      | .reverts e => e = []
      | _ => False := by
  simp +contextual only [signer, tx_wp]
  exact fun w _ => ⟨w,rfl,rfl⟩

/-- An element of an array and a word of the block. -/
def pick (xs : CallArray Address) (i : Nat) : Tx (List Nat) := tarn_do
  let a ← xs.item i
  let now ← Tx.timestamp
  return [a.val, now]

example (xs : CallArray Address) (i : Nat) :
    Run.wp allowed (pick xs i cd s) fun
      | .returns out _ => i < xs.len ∧ out = [cd.toCall (wadd xs.off (wmul 32 i)) % 2^160, cd.blockCtx.timestamp % W]
      | .reverts e => e = [] ∧ (i < xs.len → 2^160 ≤ cd.toCall (wadd xs.off (wmul 32 i)))
      | _ => False := by
  simp +contextual only [pick, tx_wp, tx_frame]
  exact ⟨fun _ => id,fun h l => absurd l (Nat.not_lt.mpr h)⟩

/-! SELFDESTRUCT ends a run, and a postcondition can speak of it. -/

def close : Tx (List Nat) := tarn_do
  let sender ← caller
  let owner ← Pot.owner.get
  Core.req (sender = owner.val) []
  Pot.shut.set true
  Tx.destroy sender

example :
    Run.wp allowed (close cd s) fun
      | .destroys to t => to = cd.sender ∧ cd.sender = Pot.owner.of (s.slot 0 % W) ∧
          Pot.shut.of (t.slot 0) = 1 ∧ t.logs = s.logs
      | .reverts e => e = [] ∧ cd.sender ≠ Pot.owner.of (s.slot 0 % W)
      | .halts => cd.static = true
      | _ => False := by
  simp +contextual only [close, Pot.owner.get, Pot.shut.set, Pot.owner.of, Pot.shut.of, tx_wp, tx_frame]

/-! A contract that is called back in the middle of its call. -/

/-- Adds to the total and pays before it returns. -/
def join (n : U256) : Tx (List Nat) := tarn_do
  let old ← Pot.total.get
  let total ← old + n
  Pot.total.set total
  let r ← Tx.call 7 0 9 []
  succeed r
  return []

def Grown (n : Nat) (s : Own) : Prop := n ≤ s.slot 1 % W

theorem join_grows (n : Nat) (cd : TxCall) (s : Own) (before : Grown n s) :
    Run.wp (Preserves (Grown n)) (join (Word256.read cd.toCall 0) cd s) (Leaves (Grown n)) := by
  unfold Grown at before
  simp +contextual only [join, Pot.total.get, Pot.total.set, Grown, Nat.le_add_right_of_le before, tx_wp, tx_frame]

/-- Nothing is assumed of the total. The callee may call `join`, that call's
    callee may too, and nobody else writes. -/
theorem join_reentered (n : Nat) (before : Grown n s) :
    Run.wp (Reentered fun cd => join (Word256.read cd.toCall 0) cd) (join (Word256.read cd.toCall 0) cd s)
      (Leaves (Grown n)) :=
  Run.wp_reentered (fun {s t} same h => by unfold Grown; rwa [same.slot 1 (by decide)]) (join_grows n)
    (join_grows n cd s before)

/-- Such callees exist: this one calls back a contract that writes slot 1. -/
example : Reentered (fun _ s => .pure [] (s.sstore 1 5)) (.call 7 0 9 []) s (.ok [] (s.sstore 1 5).store []) :=
  .next (.call (cd := cd) .returns rfl) (.still ⟨fun _ _ => rfl,fun _ _ => rfl⟩)

/-! The same rules as triples. -/

def add (n : U256) : Tx (List Nat) := tarn_do
  let old ← Pot.total.get
  let total ← old + n
  Pot.total.set total
  return [total.val]

theorem add_triple [Answered] (n : U256) (before : Nat) :
    Triple (add n) (fun cd s => cd.static = false ∧ s.slot 1 % W = before)
      (fun out _ t => before + n.val < W ∧ out = [before + n.val] ∧ t.slot 1 = before + n.val)
      (fun r => r = .reverts (Surface.panicPayload 0x11) ∧ W ≤ before + n.val) := by
  unfold add
  simp only [Pot.total.get, Pot.total.set, tx_field]
  vcgen
  all_goals first | cases ‹_ = Except.ok _› | cases ‹_ = Except.error _›
  all_goals simp_all [tx_frame]

-- `Std.WP` brings choice, so only the route through `Triple` has it.
/-- info: 'RulesTest.add_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms add_triple

/-- A final claim is one in `Run.wp`. -/
example (n : U256) (live : cd.static = false) :
    Run.wp (Locked 0) (add n cd s) fun
      | .returns out _ => out = [s.slot 1 % W + n.val]
      | r => r = .reverts (Surface.panicPayload 0x11) := by
  letI : Answered := ⟨Locked 0⟩
  refine Run.wp_mono (fun _ _ _ ok => ok) ?_ (runTriple (add_triple n _) ⟨live,rfl⟩)
  intro r h
  cases r <;> first | exact h.2.1 | exact h.1

end RulesTest
