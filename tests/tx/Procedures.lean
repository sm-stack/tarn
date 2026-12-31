/- Procedure links are abstracted over their arguments. A nested call and
   a call in a loop both use the same checked action equation. -/
import Tarn

open Tarn.Surface Tarn.Surface.Pure
open scoped Tarn.Surface.WordOps

def fetchPair (x y : Nat) : Pure (Nat × Nat) := tarn_do
  unchecked do
    let a ← Pure.loadWord x
    return (a+y,x)

def twiceAt (x : Nat) : Pure (Nat × Nat) := tarn_do
  let (a,b) ← fetchPair x 1
  fetchPair b a

def sumPairs (base : Nat) : Pure (List Nat) := tarn_do
  unchecked do
    let mut a := 0
    for i in [0:4] do
      let (a',b) ← twiceAt (base+i)
      a := a + a' + b
    return [a]

def pairEntry : Tx (List Nat) := Tarn.Tx.View.toTx (liftM (sumPairs 0))
plain_kernel pairEntry

open Lean in
run_cmd do
  let env ← getEnv
  for (caller,callee) in [(``pairEntry.procedures.sumPairs.link0,``pairEntry.procedures.twiceAt.link0),
      (``pairEntry.procedures.twiceAt.link0,``pairEntry.procedures.fetchPair.link0)] do
    let some (.thmInfo info) := env.find? caller | throwError "missing link for {caller}"
    unless info.value.getUsedConstants.contains callee do throwError "{caller} omitted {callee}"

example (x y : Nat) : Tarn.Tx.FromPure.action (fetchPair x y) =
    pairEntry.procedures.fetchPair.body x y := by
  fail_if_success with_reducible exact pairEntry.procedures.fetchPair.link0 y x
  exact pairEntry.procedures.fetchPair.link0 x y

/-- info: 'pairEntry.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pairEntry.stdCore

def selected : Tarn.Tx.View Bool := liftM (m := Tarn.Surface.Pure) <| tarn_do
  let (x,y) ← twiceAt 0
  return x == y

contract dispatch [selected]

/-- info: 'dispatch.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dispatch.stdCore

example (x y : Nat) : fetchPair x y = dispatch.procedures.fetchPair.body x y :=
  dispatch.procedures.fetchPair.link0 x y

def pairWords (a b : Nat) : Nat × Nat := (a+b,a*b)

abbrev TwoWords := Nat × Nat

def mix (x y : Nat) : TwoWords :=
  let (a,b) := pairWords x y
  pairWords b a

def pairLoop (base : Nat) : Pure (List Nat) := tarn_do
  unchecked do
    let mut a := 0
    for i in [0:4] do
      let x ← Pure.loadWord (base+i)
      let (p,q) := mix x a
      let (r,s) := mix p q
      a := r + s
    return [a]

def mixEntry : Tx (List Nat) := Tarn.Tx.View.toTx (liftM (pairLoop 0))
plain_kernel mixEntry

-- The inner body occurs once. Projecting both results reuses its call.
private def callsOf : Tarn.Ap → List Nat
  | .word _ _ rest => callsOf rest
  | .call f _ _ _ rest => f :: callsOf rest
  | _ => []

open Tarn.Tx.DAG in
private def callsInTurn : Bool :=
  match mixEntry.ap with
  | .program [(_,2,_),(_,2,mix)] (.loop _ _ (.next _ turn) _) =>
    callsOf mix == [0,0] && callsOf turn == [1,1]
  | _ => false

#guard callsInTurn
#guard mixEntry.read.procedureBodies.length == 2
#guard mixEntry.read.procedureBodies.head? == some "B|WV 0|WV 1|wadd 0 1|wmul 0 1|N 2 3"

open Tarn.Tx.DAG in
private def forwardCall : Arms :=
  .program [("self",0,.call 0 [] [] 0 (.ret []))] (.leaf (.ret []))

#guard (Tarn.Tx.DAG.lowerMany forwardCall).toOption.isNone

/-- info: 'mixEntry.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mixEntry.stdCore

-- The two applications in the turn each invoke the same two inner calls.
-- The projection used by the source proof has the identical graph.
open Tarn.Tx.DAG in
private def wordBoundaries : Except String Bool := do
  let (entry,graph,sites) ← lowerProgram mixEntry.ap
  let (_,flat) ← lowerMany mixEntry.ap
  let (tidied,_,_,live) ← drawProgram entry graph sites
  return graph.nodes == flat.nodes && sites.map (·.procedure) == #[1,0,0,1,0,0] &&
    !live.isEmpty && live.all (fun site =>
      site.args.length == 2 && site.results.length == 2 &&
      (site.args ++ site.results).all (· < tidied.nodes.length))

#guard wordBoundaries.toOption == some true

-- Choosing between projections must preserve the symbolic call.
def pairAt (x y : Nat) : Nat × Nat := (x * y + x, x * y + y)
def getPair (x y : Nat) : Pure (Nat × Nat) := tarn_do
  let p := pairAt x y
  return (if x = 0 then p.2 else p.1, p.2)

def projectPair (a b : CallBytes) : Tarn.Tx.View Bool := liftM (m := Tarn.Surface.Pure) <| tarn_do
  let p ← getPair a.len b.len
  return p.1 == p.2

contract selectedEntry [projectPair]

open Tarn.Tx.DAG in
#guard match selectedEntry.ap with
  | .program [(_,2,_)] _ => true
  | _ => false

-- A caller can keep arbitrary other words and reuse an input twice.
open Tarn.Tx.DAG in
example (x : Nat) (bounds : WordsInRange [x,x]) (e cd s) :
    mixEntry.procedures.mix.program.enter [x,x] e cd s =
      Tarn.Tx.Run.returns [(mix x x).1,(mix x x).2] s :=
  mixEntry.procedures.mix.link x x bounds e cd s

open Tarn.Tx.DAG in
example (x y : Nat) (bounds : WordsInRange [x,y]) (e cd s) :
    mixEntry.procedures.mix.program.enter [x,y] e cd s =
      Tarn.Tx.Run.returns [(mix x y).1,(mix x y).2] s := by
  fail_if_success with_reducible exact mixEntry.procedures.mix.link y x bounds e cd s
  exact mixEntry.procedures.mix.link x y bounds e cd s

/-- info: 'mixEntry.procedures.mix.link' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mixEntry.procedures.mix.link

open Tarn.Tx.DAG in
private def parameterOrder : Except String Bool := do
  let a : Entry := ⟨[.wvar 0,.wvar 1,.wvar 2,.wvar 3],.finish [2,0]⟩
  let r ← Tidying.guess a (arity := 3)
  let m := r.tidy.paired a r.entry
  let some start := m.boths [0,1,2] {} | throw "missing parameter prefix"
  return m.parameters 3 start && !m.parameters 2 start &&
    tidyBodyOk 3 a r.entry r.tidy &&
    !tidyBodyOk 3 a {r.entry with body := .finish [0,2]} r.tidy &&
    !tidyBodyOk 3 a r.entry {r.tidy with to := [some 1,some 0,some 2,some 3]}

#guard parameterOrder.toOption == some true

-- The parent consumes a checked body proof for both direct and split checks.
/-- info: 'Tarn.Tx.DAG.body_of_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.DAG.body_of_parts
/-- info: 'Tarn.Tx.DAG.follows_visited' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.DAG.follows_visited

#guard (procedure_bodies% mixEntry) == mixEntry.read.procedureBodies
#guard (procedure_bodies% selectedEntry).length == 1
#guard (procedure_bodies% pairEntry).isEmpty

-- Looking through opaque projections must keep a shared argument shared.
open Lean in
run_cmd do
  let mut x := mkRawNatLit 1
  for _ in [:6] do
    x := mkApp2 (mkConst `opaqueHelper) x x
    for _ in [:6] do x := .proj ``Prod 1 x
  let pair := mkApp4 (mkConst ``Prod.mk [0,0]) (mkConst ``Nat) (mkConst ``Nat) x (mkRawNatLit 0)
  unless Tarn.Read.unpaired (.proj ``Prod 0 pair) == x do throwError "lost a shared argument"

-- A value procedure inside an action with both a fixed array and
-- calldata uses the same signature at each invocation.
def blend (x y : Nat) : Nat := (x + y) * (x + 1) + y
def iteration (xs : Array Nat) (off : Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut ys := xs
    for j in [0:2] do
      ys[j] := blend ys[j] (Tarn.Surface.loadWord (off + j * 32))
    return ys

def repeatIteration (xs : Array Nat) (off : Nat) : Pure (Array Nat) := tarn_do
  let ys ← iteration xs off
  iteration ys (off + 64)

def blendArray : Pure (List Nat) := tarn_do
  unchecked do
    let start := Array.replicate 2 0
    let ys ← repeatIteration start 0
    return [ys[0],ys[1]]

def blendEntry : Tx (List Nat) := Tarn.Tx.View.toTx (liftM blendArray)
plain_kernel blendEntry

example (xs : Array Nat) (off : Nat) :
    Tarn.Tx.FromPure.action (iteration xs off) = blendEntry.procedures.iteration.body xs off :=
  blendEntry.procedures.iteration.link0 xs off

open Tarn.Tx.DAG in
example (x y : Nat) (bounds : WordsInRange [x,y]) (e cd s) :
    blendEntry.procedures.blend.program.enter [x,y] e cd s =
      Tarn.Tx.Run.returns [blend x y] s :=
  blendEntry.procedures.blend.link x y bounds e cd s

#guard (procedure_bodies% blendEntry).length == 1
/-- info: 'blendEntry.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms blendEntry.stdCore

-- Reading calldata twice and carrying the result through a counted
-- loop each have a separate local program and a parameterized proof.
open Tarn.Tx.DAG in
example (base : Nat) (h : WordsInRange [base]) (e cd s) :
    pairEntry.procedures.sumPairs.program.enter [base] e cd s =
      Tarn.Tx.FromPure.action (sumPairs base) cd s := by
  exact pairEntry.procedures.sumPairs.link base h e cd s

/-- info: 'pairEntry.procedures.fetchPair.link' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pairEntry.procedures.fetchPair.link
/-- info: 'pairEntry.procedures.twiceAt.link' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pairEntry.procedures.twiceAt.link
/-- info: 'pairEntry.procedures.sumPairs.link' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pairEntry.procedures.sumPairs.link

-- Region equations retain calls in both the caller and the loop turn.
-- The inline projection used for layout is checked separately.
open Lean in
run_cmd do
  let env ← getEnv
  for (caller,callee) in [(``pairEntry.region,``pairEntry.procedures.sumPairs.call),
      (``pairEntry.procedures.sumPairs.region,``pairEntry.procedures.twiceAt.call),
      (``pairEntry.procedures.twiceAt.region,``pairEntry.procedures.fetchPair.call)] do
    let some (.defnInfo info) := env.find? caller | throwError "missing region {caller}"
    unless info.value.getUsedConstants.contains callee do throwError "missing call {callee}"
    let some (.thmInfo eq) := env.find? (callee.getPrefix ++ `call_eq) | throwError "missing call equation"
    unless eq.value.getUsedConstants.contains (callee.getPrefix ++ `link1) do
      throwError "call did not use the program link"

/-- info: 'pairEntry.region_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pairEntry.region_eq

def readMaybe (off len : Nat) : Pure (Nat × Nat) := tarn_do
  require! off + 32 <= len, stringPayload "underflow"
  let x ← Pure.loadWord off
  return (x,off)

def choosePair (off len : Nat) : Pure (Nat × Nat) := tarn_do
  if off = 0 then return (off, len)
  else readMaybe off len

def checkedPair : Pure (List Nat) := tarn_do
  let (x,y) ← choosePair 1 64
  return [x,y]

def guardedEntry : Tx (List Nat) := Tarn.Tx.View.toTx (liftM checkedPair)
plain_kernel guardedEntry

example (off len : Nat) :
    Tarn.Tx.FromPure.action (choosePair off len) = guardedEntry.procedures.choosePair.call off len := by
  fail_if_success with_reducible exact guardedEntry.procedures.choosePair.call_eq len off
  exact guardedEntry.procedures.choosePair.call_eq off len

example (off len : Nat) :
    guardedEntry.procedures.choosePair.region off len =
    if off = 0 then pure (off,len) else guardedEntry.procedures.readMaybe.call off len := rfl

/-- info: 'guardedEntry.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms guardedEntry.stdCore

-- An operation first numbered in the long arm is unavailable to its
-- sibling. Both arms compute the same sum at different graph positions.
open Tarn.Tx.DAG in
private def pathLocalWords : Except String Bool := do
  let long : Tarn.E := (List.range 72).foldl (fun x i => .op2 .add x (.num i)) (.var 0)
  let sum : Tarn.E := .op2 .add (.var 0) (.num 431)
  let arms : Arms := .sel (.ret [.w (.var 0)])
    (.leaf (.ret [.w long,.w sum])) (.leaf (.ret [.w sum,.w (.var 0)]))
  let (source,_,_) ← lowerBodies #[] arms 1
  let .choose _ (.method (.finish [_,x])) (.method (.finish [y,_])) := source.body
    | throw "expected two result paths"
  let r ← Tidying.guess source (arity := 1)
  return x != y && tidyBodyOk 1 source r.entry r.tidy

#guard pathLocalWords.toOption == some true

-- Under typed dispatch, the first equation stays in Pure. The view
-- equation crosses the lift and keeps the nested call in the method.
example (x : Nat) : dispatch.procedures.twiceAt.view.region x = (do
    let a ← dispatch.procedures.fetchPair.view.call x 1
    dispatch.procedures.fetchPair.view.call a.2 a.1) := rfl

example (x y : Nat) :
    Tarn.Tx.View.toTx (liftM (dispatch.procedures.fetchPair.body x y)) =
        dispatch.procedures.fetchPair.view.call x y := by
  fail_if_success with_reducible exact dispatch.procedures.fetchPair.view.call_eq y x
  exact dispatch.procedures.fetchPair.view.call_eq x y

/-- info: 'dispatch.procedures.twiceAt.view.link' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dispatch.procedures.twiceAt.view.link

-- Arithmetic inside an ordered body retains a local word call. Lowering
-- starts at its own input slot even when the same argument occurs twice.
def applyWord (x : Nat) : Pure (Nat × Nat) := tarn_do
  let y ← Pure.loadWord x
  return pairWords y y

def combined (a : CallBytes) : Tarn.Tx.View Bool := liftM (m := Tarn.Surface.Pure) <| tarn_do
  let (p,q) ← applyWord a.off
  return p == q

contract combinedEntry [combined]

open Tarn.Tx.DAG in
#guard match combinedEntry.procedures.applyWord.view.ap with
  | .program [(_,2,_)] _ => true
  | _ => false

/-- info: 'combinedEntry.procedures.applyWord.view.link' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms combinedEntry.procedures.applyWord.view.link

def collectWords (base : Nat) : Pure (List Nat) := tarn_do
  unchecked do
    let mut a := 0
    let mut b := 1
    for i in [0:4] do
      let x ← Pure.loadWord (base + i*32)
      a := a + x
      b := b * x
    return [a,b]
def collectEntry : Tx (List Nat) := Tarn.Tx.View.toTx (liftM (collectWords 0))
plain_kernel collectEntry
/-- info: 'collectEntry.procedures.collectWords.link' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms collectEntry.procedures.collectWords.link
/-- info: 'collectEntry.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms collectEntry.stdCore

open Lean in
run_cmd do
  let some (.defnInfo info) := (← getEnv).find? ``blendEntry.region | throwError "missing array region"
  unless info.value.getUsedConstants.contains ``blendEntry.procedures.repeatIteration.body do
    throwError "lost the outer array helper"
  let some (.defnInfo inner) := (← getEnv).find? ``blendEntry.procedures.repeatIteration.body
    | throwError "missing nested array region"
  unless inner.value.getUsedConstants.contains ``blendEntry.procedures.iteration.body do
    throwError "lost the array helper before placement"

/-- info: 'blendEntry.region_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms blendEntry.region_eq

-- The parent calls the same checked continuation at both sites.
example (a : Array Nat) (off : Nat) (k : Array Nat → Tarn.Tx.Link.Entry) :
    blendEntry.procedures.repeatIteration.continuation a off k =
      blendEntry.procedures.iteration.continuation a off (fun b =>
        blendEntry.procedures.iteration.continuation b (off + 64) k) := rfl

/-- info: 'blendEntry.procedures.repeatIteration.handoff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms blendEntry.procedures.repeatIteration.handoff

-- Both calls use the same proof for arbitrary bounded input tables.
-- The entry must also depend on the parent's word conversion.
open Lean in
run_cmd do
  let env ← getEnv
  for (n,h) in [(``blendEntry.procedures.repeatIteration.words_eq,``blendEntry.procedures.iteration.words_eq),
                (``blendEntry.stdCore,``blendEntry.procedures.repeatIteration.words_eq)] do
    let mut todo := [n]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let head := todo.head!
      todo := todo.tail!
      if seen.contains head then continue
      seen := seen.insert head
      if let some decl := env.find? head then
        if let some val := decl.value? (allowOpaque := true) then
          for c in val.getUsedConstants do
            if (`blendEntry).isPrefixOf c then todo := c::todo
    unless seen.contains h do throwError "expected {n} to use {h}"
