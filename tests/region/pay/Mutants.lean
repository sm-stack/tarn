/- `forms` of what the generator says of a region: the addresses that a call
   after it needs, and whose bits a block does not know. Without one the
   simpler entry leaves out the mask, so its nodes are others: `sites` names
   none of them, or a region whose copies differ. Changed alone, as in
   ../Mutants.lean. Then `low` of a block, what it says is known where it
   starts: `tell` needs it for the length after the region.
   `make -C tests/region check` runs this file. -/
import Statements

open Tarn.Tx.DAG

namespace Mutant

def witness := Verified.witness

/-- The blocks with other words known below 2^160 where one starts that says so. -/
private def lows (f : List Nat → List Nat) : List (Exit × Info) :=
  Verified.blocks.map fun (x,i) => (x,if i.low.isEmpty then i else {i with low := f i.low})

open Lean Elab Command in
run_cmd
  let refuse (what : String) (reasons : List String) (r : Term) (blocks : Term := mkIdent `Verified.blocks) : CommandElabM Unit := do
    let env ← getEnv
    let kept := (← get).messages
    modify ({· with messages := {}})
    elabCommand (← `(def $(mkIdent `regions) : Sharing.Regions := $r))
    elabCommand (← `(def $(mkIdent `blocks) := $blocks))
    elabCommand (← `(tx_segments $(mkIdent `dispatch) $(mkIdent `Verified.code) $(mkIdent `witness) $(mkIdent `Verified.cuts) $(mkIdent `Verified.states)))
    let said ← ((← get).messages.toList.filter (·.severity == .error)).mapM (·.data.toString)
    setEnv env
    modify ({· with messages := kept})
    let words (s : String) := " ".intercalate (s.split Char.isWhitespace |>.toStringList.filter (· != ""))
    -- The first error is the reason, and the others come of it.
    let as := match said,reasons with
      | [],[] => true
      | x::_,_::_ => reasons.any fun r => ((words x).splitOn r).length > 1
      | _,_ => false
    unless as do throwError "a witness with {if what == "" then "nothing" else what} changed: {said}"
  let r := mkIdent `Verified.regions
  refuse "" [] (← `($r))
  refuse "forms, none of them," ["a place of the region is missing"] (← `({$r with forms := []}))
  refuse "forms, one too few," ["steps with other operands"] (← `({$r with forms := ($r).forms.drop 1}))
  refuse "forms, one of them," ["steps with other operands"] (← `({$r with forms := ($r).forms.set 1 0}))
  refuse "low, none of it," ["blockOk"] r (← `(lows fun _ => []))
  refuse "low, a node that no test is of," ["blockOk"] r (← `(lows (0 :: ·)))

end Mutant
