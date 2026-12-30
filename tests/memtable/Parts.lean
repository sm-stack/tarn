/- The same witness, checked as that of a large entry is: in parts of about
   twelve instructions, so that a place between two of them can lie before or
   after a read or a write of the array. tests/lists has the kernel refuse
   another state at such a place. `make check` runs this file. -/
import Main
import Witness
import Tarn.Tx.Segments

open Lean Elab Command Tarn.Tx

-- A declaration that the kernel refuses is an error where it is made.
set_option Elab.async false

namespace Parted

set_option tarn.parts 12 in
tx_segments Memtable.dispatch Verified.code Verified.witness Verified.cuts Verified.states

/-- info: 'Parted.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Parted.bytecode

example : ∀ (cd : TxCall) (pre : Own), Tarn.EVM.Runs cd pre Verified.code (Memtable.dispatch cd pre) := bytecode

end Parted

/-- Whether a read of the array, or a write, is among the steps that `ds` goes
    along. -/
def Along.has (read : Bool) : List Bool → DAG.Grow → Bool
  | [],_ => false
  | d::ds,p => (match p with
    | .peek .. => read
    | .poke .. => !read
    | _ => false) || has read ds (p.onto d)

-- Some part goes along each, and not only the last one, which has all the steps
-- that are left. The kernel computes it, since a large witness has no code.
run_cmd
  let env ← getEnv
  let ways := env.constants.map₂.toList.filterMap fun (n,c) => do
    guard (n.getRoot == `Parted)
    let (_,way,_) ← c.type.eq?
    guard (way.isAppOf ``DAG.Grow.walks)
    let xs := way.getAppArgs
    return (← xs[8]?,← xs[9]?)
  for read in [true,false] do
    let has (way : Expr × Expr) : CommandElabM Bool := do
      let e := mkApp3 (mkConst ``Along.has) (toExpr read) way.1 way.2
      return (← liftCoreM <| ofExceptKernelException (Kernel.whnf env {} e)).isConstOf ``true
    unless ← ways.anyM has do throwError "no part goes along a {if read then "read" else "write"} of the array"
