/- `forms` of what the generator says of a region: the addresses that a call
   after it needs, and whose bits a block does not know. Without one the
   simpler entry leaves out the mask, so its nodes are others: `sites` names
   none of them, or a region whose copies differ. Changed alone, as in ../Mutants.lean. `make -C tests/region check` runs this file. -/
import Statements

open Tarn.Tx.DAG

namespace Mutant

def witness := Verified.witness
def blocks := Verified.blocks

open Lean Elab Command in
run_cmd
  let refuse (what : String) (reasons : List String) (r : Term) : CommandElabM Unit := do
    let env ← getEnv
    let kept := (← get).messages
    modify ({· with messages := {}})
    elabCommand (← `(def $(mkIdent `regions) : Sharing.Regions := $r))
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

end Mutant
