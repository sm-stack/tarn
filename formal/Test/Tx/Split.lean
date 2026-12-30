/- Tarn.Tx.Split and Tarn.Tx.Marking by small examples. The splits of a whole
   contract, and what is refused of them, are tests/facets.

   1. A code with marks runs as before, but for a revert with no data.
   2. A test of several selectors, a fork between them, and what is none.
   3. The arms that no facet can have.
   4. The mark of the last method of a table. -/
import Tarn.Tx.Splitting

namespace Tarn.Tx.SplitTest
open Tarn.Tx.DAG EVM

/-! ### 1. The marks -/

/-- Reverts with its calldata, or returns it where the first word is 0. -/
def code : List Nat :=
  [0x36,0x5f,0x5f,0x37, 0x5f,0x35,0x15,0x60,16,0x57, 0x36,0x5f,0xfd,0,0,0, 0x5b,0x36,0x5f,0xf3]
def marked : List Nat := mark 0 20 code 0 0

theorem marks_ok : marks code 0 0 = true := by decide +kernel

def block : BlockCtx := ⟨0,0,1,0,0,0,0,0,0,0,fun _ => 0,fun _ => 0,0⟩
def call (bytes : List Nat) : TxCall where
  data := fun i => bytes.getD i 0
  size := bytes.length
  value := 0
  chain := { hash := fun _ => 0, precompile := fun _ _ => none, codeAt := fun _ => [] }
  caller := 1
  static := false
  self := 2
  blockCtx := block

def own : Own := ⟨⟨fun _ => 0,fun _ => 0,0⟩,[]⟩

/-- What a run ends with, where it asks nothing. -/
def ended (code bytes : List Nat) : Option (Bool × List Nat) := match segment (call bytes) code 60 (start own) with
  | some (.done (.reverts d)) => some (false,d)
  | some (.done (.pure ws _)) => some (true,wordsBytes ws)
  | some (.done (.raw d _)) => some (true,d)
  | _ => none

theorem revert_is_the_same : ended code [7,8,9] = some (false,[7,8,9]) ∧ ended marked [7,8,9] = some (false,[7,8,9]) := by decide +kernel
theorem return_is_the_same : ended code [0,0] = some (true,[0,0]) ∧ ended marked [0,0] = some (true,[0,0]) := by decide +kernel

/-- Reverts with no data. With its marks it returns one byte. -/
def silent : List Nat := [0x5f,0x5f,0xfd,0,0,0]
theorem silence_is_told : ended silent [] = some (false,[]) ∧ ended (mark 0 6 silent 0 0) [] = some (true,[0]) := by decide +kernel

/-! ### 2. A test of several selectors -/

private def nodes : Nodes := [.word 0,.num 7,.op .eq [0,1],.num 8,.op .eq [0,3],.op .or [2,4],.num 9,.op .eq [0,6],.op .or [5,7],.op .and [2,4]]
private def arm : Flow := .finish []

/-- Of two and of three. What is no `or` of tests is none, nor is one that
    goes deeper than the table says. -/
theorem asks_of : Split.asks (bare nodes) 0 3 5 = some [7,8] ∧ Split.asks (bare nodes) 0 3 8 = some [7,8,9] ∧
    Split.asks (bare nodes) 0 3 9 = none ∧ Split.asks (bare nodes) 0 1 8 = none ∧ Split.asks (bare nodes) 1 3 5 = none := by decide +kernel

theorem shares_of : (Split.shares (bare nodes) 0 3 2 (.choose 5 arm (.method (.require 7 [] arm)))).map
    (fun (rs,q) => (rs.map (·.1),q)) = some ([7,8,9],Asking.fails) := by decide +kernel

/-- The table 7, 8 below the pivot 9 and 9 from it on, where node 1 has the
    pivot and `low` and `high` are the sides. -/
private def forked (pivot : Nat) (low high : Flow) : Option (List Nat × Flow) :=
  (Split.shares (bare ([.word 0,.num pivot,.op .lt [0,1]] ++ [.num 7,.op .eq [0,3],.num 8,.op .eq [0,5],.op .or [4,6],.num 9,.op .eq [0,8]])) 0 3 3
    (.choose 2 low high)).map fun (rs,q) => (rs.map (·.1),q)

private def only (i : Nat) : Flow := .method (.require i [] arm)

theorem fork_of : forked 9 (only 7) (only 9) = some ([7,8,9],Asking.fails) ∧
    forked 9 (.choose 4 arm (only 6)) (only 9) = some ([7,8,9],Asking.fails) := by decide +kernel

/-- A method on the side where no call for it comes, sides the wrong way
    round, and a side that ends in something else for the other selectors. -/
theorem fork_refused : forked 8 (only 7) (only 9) = none ∧ forked 10 (only 7) (only 9) = none ∧ forked 9 (only 9) (only 7) = none ∧
    forked 9 (.choose 4 arm (.choose 6 arm arm)) (only 9) = none ∧ forked 9 (only 7) (.choose 9 arm (.choose 9 arm arm)) = none := by decide +kernel

/-! ### 3. What no facet can have -/

theorem tame_of : (Flow.finish []).tame = true ∧ (Flow.revert (.words [])).tame = true ∧ (Flow.relay false).tame = true ∧
    (Flow.destroys 0).tame = false ∧ (Flow.relay true).tame = false ∧ (Flow.choose 0 (.finish []) (.destroys 0)).tame = false := by
  decide +kernel

/-- Bytes with a word before them are never one byte. Without it they can be. -/
theorem tame_built : (Flow.built 0 0 (.done 0) ⟨none,[1]⟩ .ret .pass).tame = true ∧
    (Flow.built 0 0 (.done 0) ⟨none,[]⟩ .ret .pass).tame = false ∧ (Flow.built 0 0 (.done 0) ⟨none,[]⟩ .revert .pass).tame = true := by
  decide +kernel

/-! ### 4. The last method of a table -/

/-- One mark, whether the lowering left it out or not. -/
theorem closed_of : Split.closed 2 (.choose 5 arm (.require 7 [] arm)) = .choose 5 arm (.method (.require 7 [] arm)) ∧
    Split.closed 2 (.choose 5 arm (.method (.require 7 [] arm))) = .choose 5 arm (.method (.require 7 [] arm)) := by decide +kernel

-- Only the method body contributes to its split cost. In particular,
-- CALLER and a call to another account have different costs.
private def armCost (op : String) : Option Nat := do
  let entry : DAG.Entry := ⟨[.word 0,.num 7,.op .eq [0,1],.wvar 3,.wvar 4,.wvar 5],.require 2 [] arm⟩
  let graph : Tarn.Graph := ⟨0,[],["W 0","U 7","E 0 1","effect Check - 2",s!"effect {op} -","effect Return 4"],[5],[]⟩
  let [m] ← (Split.methods entry graph false 1).toOption | none
  return m.cost

#guard armCost "Caller" == some 6 && armCost "SLoad" == some 103
#guard armCost "SStore" == some 2903 && armCost "LogWords(2)" == some 378
#guard ["Call(Words)", "StaticOver", "DelegateBytes(0,0,0)"].all fun op => armCost op == some 2603
#guard armCost "Create2(Words)" == some 32003

end Tarn.Tx.SplitTest
