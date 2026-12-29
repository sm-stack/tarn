/- The same witness, checked as that of a large entry is: in parts of about
   twelve instructions. The steps that fill a list then go in parts too, up to a
   place, on both ways of an `if`, and in a turn of a loop and after the last.
   The last command says that each kind of part was there, and has the kernel
   refuse another state at each place. `make check` runs this file. -/
import Main
import Witness
import Tarn.Tx.Segments

open Lean Elab Command Tarn.Tx

-- A declaration that the kernel refuses is an error where it is made.
set_option Elab.async false

namespace Parted

set_option tarn.parts 12 in
tx_segments Lists.dispatch Verified.code Verified.witness Verified.cuts Verified.states

/-- info: 'Parted.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Parted.bytecode

example : ∀ (cd : TxCall) (pre : Own), Tarn.EVM.Runs cd pre Verified.code (Lists.dispatch cd pre) := bytecode

end Parted

/-- Another place in an open region: a byte on, a word more on the stack or in
    memory, another end of the list or room beside it, or a node taken for an
    address. -/
def Changed.stages : List (DAG.Stage → DAG.Stage) :=
  [fun x => {x with s := {x.s with pc := x.s.pc+1}},fun x => {x with s := {x.s with tags := .lit 0 :: x.s.tags}},
   fun x => {x with s := {x.s with mem := .word 0 (.lit 1) :: x.s.mem}},fun x => {x with stop := {x.stop with top := x.stop.top+1}},
   fun x => {x with stop := {x.stop with room := .turns 1 0}},fun x => {x with most := x.most+1},fun x => {x with fs := 0 :: x.fs}]
/-- Another end of a turn: more bytes, another place or another end of the list. -/
def Changed.turns : List (DAG.Turn → DAG.Turn) :=
  [fun x => {x with most := x.most+1},fun x => {x with head := {x.head with pc := x.head.pc+1}},
   fun x => {x with last := {x.last with top := x.last.top+1}},fun x => {x with past := {x.past with pc := x.past.pc+1}},
   fun x => {x with free := !x.free}]
def Changed.stage (i : Nat) : DAG.Stage → DAG.Stage := Changed.stages.getD i id
def Changed.turn (i : Nat) : DAG.Turn → DAG.Turn := Changed.turns.getD i id

run_cmd
  let env ← getEnv
  let mine := env.constants.map₂.toList.filter fun (n,_) => n.getRoot == `Parted
  for part in [``DAG.walked_ok,``DAG.turns_ok,``DAG.opens_ok,``DAG.opens_last,``DAG.Grow.walks_ok,``DAG.Grow.ways_ok,``DAG.Grow.round_ok] do
    unless mine.any fun (_,c) => c.value? (allowOpaque := true) |>.any (·.getUsedConstants.contains part) do
      throwError "no check in parts uses {part}"
  -- Each place of a part in a list, and the end of each turn there.
  let changes (type : Name) : List Expr :=
    if type == ``DAG.Stage then (List.range Changed.stages.length).map fun i => mkApp (mkConst ``Changed.stage) (mkNatLit i)
    else if type == ``DAG.Turn then (List.range Changed.turns.length).map fun i => mkApp (mkConst ``Changed.turn) (mkNatLit i)
    else []
  let holds (type way on : Expr) : CommandElabM Bool := do
    let claim := mkApp3 (mkConst ``Eq [1]) type way on
    try
      liftCoreM <| addDecl (.thmDecl {name := `held, levelParams := [], type := claim, value := mkApp2 (mkConst ``Eq.refl [1]) type way})
      return true
    catch _ => return false
    finally setEnv env
  let mut kinds : List Name := []
  let mut places : Nat := 0
  for (_,c) in mine do
    let some (type,way,on) := c.type.eq? | continue
    let some kind := [``DAG.Grow.walks,``DAG.Grow.ways,``DAG.Grow.round].find? way.isAppOf | continue
    -- One of each kind.
    if kinds.contains kind then continue
    kinds := kind :: kinds
    unless ← holds type way on do throwError "{way} does not hold a second time"
    for x in on.getUsedConstants do
      let some of := env.find? x | continue
      for change in changes of.type.constName do
        places := places+1
        let other := on.replace fun e => if e.isConstOf x then some (mkApp change e) else none
        if ← holds type way other then throwError "{change} of {x} is accepted"
  unless kinds.length == 3 do throwError "only {kinds}"
  unless places > 25 do throwError "{places} places"
