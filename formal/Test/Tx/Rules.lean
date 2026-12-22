/- The rules of `Tx/Rules`, `Tx/Frame` and `Tx/Triples` on small sources: each
   kind of field reads what was put in it and keeps its neighbours, mapping
   slots under a visible hypothesis, all five checked operations, a transient
   word, a SELFDESTRUCT in a postcondition, and `vcgen`. -/
import Tarn.Tx.Triples
import Tarn.Tx.Frame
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

example (n : U256) :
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
  unfold add Pot.total.get Pot.total.set
  vcgen
  all_goals first | cases ‹_ = Except.ok _› | cases ‹_ = Except.error _›
  all_goals simp_all [tx_frame]

/-- A triple of an entry is a claim in `Run.wp`. -/
example (n : U256) (live : cd.static = false) :
    Run.wp (Locked 0) (add n cd s) fun
      | .returns out _ => out = [s.slot 1 % W + n.val]
      | r => r = .reverts (Surface.panicPayload 0x11) := by
  letI : Answered := ⟨Locked 0⟩
  refine Run.wp_mono (fun _ _ _ ok => ok) ?_ (runTriple (add_triple n _) ⟨live,rfl⟩)
  intro r h
  cases r <;> first | exact h.2.1 | exact h.1

end RulesTest
