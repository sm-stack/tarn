/- A split that is wrong in one place each time, refused where it is wrong: a
   method that no facet can have, an arm of a facet, an arm of the router, what
   a facet is said to take, and the marks in its code. -/
import Statements
import Tarn.Tx.Patch

open Tarn Tarn.Tx Tarn.Tx.DAG Tarn.Tx.DAG.Split

set_option maxRecDepth 131072

namespace Facets
noncomputable section

private def source : Entry := dispatch.read
private abbrev router := Bundled.Router.source.read
private abbrev facet := Bundled.Facet0.source.read
private abbrev Pair := Nat × Flow × Flow

/-! ### What stays

The arms of the source in its order: total, deposit, setFeed, force,
price, balanceOf, shares, close, sweep, peek. -/

private def arms : List Flow := ((Asking.rows (bare source.nodes) 2 10 source.body).map fun (rs,_) => rs.map (·.2)).getD []

/-- The one that can end in SELFDESTRUCT and the one that returns all of a
    reply. -/
theorem stays : arms.map Flow.tame = [true,true,true,true,true,true,true,false,true,false] := by decide +kernel

/-! ### The router -/

private def routed (body : Flow) : List Pair := (Bundled.Router.routed.pairs Bundled.Router.beside source.body body).getD []
private def keptBy (to : List (Nat × List Nat)) (body : Flow := router.body) : Bool :=
  kept Bundled.Router.beside to (routed body) 0 Bundled.Router.moves0

theorem original : keptBy Bundled.Router.to = true := by decide +kernel

/-- A facet at the next address, one with a selector less, and none. -/
theorem rejectPlace : keptBy (Bundled.Router.to.map fun (a,ss) => (a+1,ss)) = false ∧
    keptBy (Bundled.Router.to.map fun (a,ss) => (a,ss.drop 1)) = false ∧ keptBy [] = false := by decide +kernel

/-- Each step that sends a call on, changed by `f`. -/
private def sent (f : Flow → Flow) : Flow → Flow
  | .method p => .method (sent f p)
  | .choose i a p => .choose i (sent f a) (sent f p)
  | .require i d p => .require i d (sent f p)
  | .ask (.delegate a g) x st p => f (.ask (.delegate a g) x st p)
  | p => p

private def changed (f : Flow → Flow) : Bool := keptBy Bundled.Router.to (sent f router.body)

theorem unchanged : changed id = true := by decide +kernel

/-- A part of the gas, a call that is no DELEGATECALL, and no calldata. -/
theorem rejectSend :
    changed (fun | .ask (.delegate a _) x st p => .ask (.delegate a a) x st p | p => p) = false ∧
    changed (fun | .ask (.delegate a g) x st p => .ask (.callcode g a a) x st p | p => p) = false ∧
    changed (fun | .ask q (.whole _) st p => .ask q (.words []) st p | p => p) = false := by decide +kernel

/-- What the router does with the reply, changed by `f`: its arm after a call
    that succeeded and after one that failed. -/
private def heard (f : Flow → Flow → Flow × Flow) : Bool := changed fun
  | .ask q x st (.read r z (.choose t a b)) => .ask q x st (.read r z (.choose t (f a b).1 (f a b).2))
  | p => p

theorem unheard : heard (·,·) = true := by decide +kernel

/-- One byte that is returned as it is, one that ends as the data of a revert,
    a success that reverts, a halt that reverts with no data, and the two arms
    in each other's place. -/
theorem rejectReply :
    heard (fun _ b => (.relay true,b)) = false ∧
    heard (fun a b => (match a with | .choose i _ q => .choose i (.relay false) q | a => a,b)) = false ∧
    heard (fun a b => (match a with | .choose i p _ => .choose i p (.relay false) | a => a,b)) = false ∧
    heard (fun a _ => (a,.relay false)) = false ∧ heard (fun a b => (b,a)) = false := by decide +kernel

/-! ### A facet -/

private def held (o : Split.Held) : List Pair := (o.pairs Bundled.Facet0.beside Bundled.Facet0.table facet.body).getD []
private def carriedBy (base words : Nat) (o : Split.Held := Bundled.Facet0.held) : Bool :=
  !(held o).isEmpty && carried Bundled.Facet0.beside base words (held o) 0 Bundled.Facet0.moves0

theorem originalFacet : carriedBy 436 2 = true := by decide +kernel

/-- An immutable word that is read a byte or a word further on, and one where
    the router has none. -/
theorem rejectWords : carriedBy 437 2 = false ∧ carriedBy 468 2 = false ∧ carriedBy 436 0 = false := by decide +kernel

/-- Selectors that it is said to take: one more, and one of another arm. -/
theorem rejectTakes : carriedBy 436 2 {Bundled.Facet0.held with takes := 0 :: Bundled.Facet0.held.takes} = false ∧
    carriedBy 436 2 {Bundled.Facet0.held with takes := Bundled.Facet0.held.takes.reverse} = false := by decide +kernel

/-- The body with the first fork changed: its sides in each other's place, and
    the methods below the pivot alone. -/
private def forked (f : Nat → Flow → Flow → Flow) : List Pair :=
  (Bundled.Facet0.held.pairs Bundled.Facet0.beside Bundled.Facet0.table (match facet.body with
    | .choose i a b => f i a b
    | p => p)).getD []

theorem rejectFork : (forked .choose).length = 6 ∧ forked (fun i a b => .choose i b a) = [] ∧ forked (fun _ a _ => a) = [] ∧
    forked (fun i a _ => .choose i a a) = [] := by decide +kernel

/-- `peek` of the source with another end in place of the reply that it
    returns, and the same steps in a facet that has all nodes of the source. -/
private def ending (e : Flow) : Flow → Flow
  | .method p => .method (ending e p)
  | .require i d p => .require i d (ending e p)
  | .ask q x st p => .ask q x st (ending e p)
  | .choose i a b => .choose i (ending e a) (ending e b)
  | .relay true => e
  | p => p

private def sentOff (e : Flow) : Bool :=
  let p := ending e (arms.getD 9 .pass)
  carried ⟨bare source.nodes,bare source.nodes,.nil,.nil⟩ 436 2 [(0,p,p)] 0 [[(0,0,source.nodes.length)]]

/-- An arm that no facet can have is refused for its end alone: with a revert
    there it is taken, and with all of a reply or SELFDESTRUCT it is not. -/
theorem rejectEnd : sentOff (.relay false) = true ∧ sentOff (.relay true) = false ∧ sentOff (.destroys 0) = false := by
  decide +kernel

/-! ### The marks -/

/-- Each REVERT needs its room, and CODECOPY would read the marks. The byte
    0xfd of a PUSH is no REVERT. -/
theorem rejectMarks : EVM.marks Bundled.Facet0.code 0 0 = true ∧ EVM.marks [0x5f,0x5f,0xfd] 0 0 = false ∧
    EVM.marks [0x5f,0x5f,0xfd,0,0,0x5b] 0 0 = false ∧ EVM.marks [0x5f,0x5f,0xfd,0,0,0] 0 0 = true ∧
    EVM.marks [0x39] 0 0 = false ∧ EVM.marks [0x60,0xfd,0] 0 0 = true := by decide +kernel

/-- The deployed code is the proved one with its marks and nothing else. -/
theorem rejectRuntime : EVM.mark 1 131 Bundled.Facet0.code 0 0 = Bundled.Facet0.runtime ∧
    Bundled.Facet0.code ≠ Bundled.Facet0.runtime ∧ EVM.mark 1 130 Bundled.Facet0.code 0 0 ≠ Bundled.Facet0.runtime := by decide +kernel

end
end Facets
