/- What the generator says of a region, one field changed at a time.
   `tx_segments` makes the entries again from it and refuses one that is not
   said as it is, for the reason named here and no other. `forms` is empty in
   this project: pay/Mutants.lean changes it. `make check` runs this file. -/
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
  let kernel := "`decide` proved that the proposition upper shared.nodes witness = true is false"
  let r := mkIdent `Verified.regions
  refuse "" [] (← `($r))
  refuse "rets, two in each other's place," [kernel] (← `({$r with rets := ($r).rets.reverse}))
  refuse "rets, one of them," [kernel] (← `({$r with rets := ($r).rets.set 2 131}))
  refuse "rets, one too few," [kernel] (← `({$r with rets := ($r).rets.drop 1}))
  refuse "more, a number that no caller has," [kernel] (← `({$r with more := [.num 7]}))
  refuse "sites, one place too few," [kernel] (← `({$r with sites.starts := ($r).sites.starts.drop 1}))
  refuse "sites, one step too few," ["a word of the region is read after it"] (← `({$r with sites.steps := 2}))
  refuse "joins, none of them," ["a place of the region is missing"] (← `({$r with joins := []}))
  refuse "joins, one too few," ["a place of the region is missing"] (← `({$r with joins := ($r).joins.drop 1}))

end Mutant
