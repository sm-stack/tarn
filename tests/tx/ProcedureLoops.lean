import Tarn
import Tarn.Tx.Sharing

open Tarn hiding dispatch
open Tarn.Tx
namespace TestLoop
storage! Book {
  stamp : Mapping U256 U256,
  count : U256
}

def stamp (x : U256) : Tx Unit := tarn_do
  let mut n : U256 := 0
  for _ in [0:4] do
    let a ← Book.stamp.get n
    Book.stamp.set n x
    n := a

def one (x : U256) : Tx Unit := tarn_do
  stamp x
  Book.count.set x

def two (x : U256) : Tx U256 := tarn_do
  stamp x
  return x

def three (x : U256) : Tx U256 := tarn_do
  stamp x
  Book.count.get

contract dispatch [one,two,three]
open Tarn.Tx.DAG

-- The shared body includes the complete counted loop, not its continuation.
private def checkProcedure : Except String Bool := do
  let (a,g) ← lowerMany dispatch.ap
  let some m ← Sharing.find a g.nodes.toArray | throw "no shared procedure"
  let s := m.split
  let bs := s.program.blocks
  unless recalls bs s.entry && bs.countP (·.exit.calls) == 3 do throw "wrong caller graph"
  let mutant := bs.map fun b => match b.exit with
    | .call _ r _ _ => {b with exit := .goto r}
    | _ => b
  if recalls mutant s.entry then throw "missing calls accepted"
  let tr ← Sharing.follow_ m.tidied.entry s.entry s.orig s.base
  let mat : Match := ⟨bare m.tidied.entry.nodes,bare s.entry.nodes,.nil,.nil⟩
  let check := mirror mat tr {} none [] m.tidied.entry.body
  let rec corrupt : Flow → Flow
    | .loop h b r => .loop {h with count := h.start} b r
    | .choose i a b => .choose i (corrupt a) b
    | .method p => .method (corrupt p)
    | .require i d p => .require i d (corrupt p)
    | .alias y j p => .alias y j (corrupt p)
    | p => p
  return s.enters.length == 3 && check s.entry.body && !check (corrupt s.entry.body)

#guard checkProcedure.toOption == some true

end TestLoop

namespace ProcedureTurn
open Tarn Tarn.Tx Tarn.Tx.DAG

private def graph : Nodes := [.num 2,.wvar 1,.wvar 2,.wvar 3,.wvar 4,.op .add [2,4],.num 0]
private def head : Head := ⟨1,6,0,0,0,[2],[6],false⟩
private def turn : List Block :=
  [⟨.pass,.call 2 3 [3,8] [1,0]⟩,⟨.pass,.back⟩,
   ⟨.pass,.call 0 1 [4] [3]⟩,⟨.pass,.back⟩,⟨.pass,.back⟩]

-- Every turn calls a helper that in turn calls a second helper.
-- Slot eight is a return PC and cannot affect the carried word.
example (cd : TxCall) (ex : Extra) (s : Own) :
    head.runProcedure graph cd ex turn 4 [5] (fun e => Run.returns [e.word 2])
      Kernel.noEnv s = Run.returns [1] s := by
  rw [Head.runProcedure_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rfl

example : returning [⟨.pass,.call 0 1 [] []⟩,⟨.pass,.back⟩,⟨.pass,.stop⟩] 2 = false := rfl
example : returning [⟨.pass,.call 1 0 [] []⟩,⟨.pass,.back⟩] 1 = false := rfl
example : returning [⟨.pass,.goto 0⟩] 0 = false := rfl
/-- info: 'Tarn.Tx.DAG.Head.runProcedure_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Head.runProcedure_eq
end ProcedureTurn
