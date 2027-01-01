/- Check the source equations, parameter rows and loop shapes before
   layout. No witness or code generation is needed for this test. -/
import Tarn
import Tarn.Tx.Generate

open Tarn.Surface
open scoped Tarn.Surface.WordOps

def scaleCells (s : Array Nat) (k n : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := s
    for i in [0:n] do
      s[i] := s[i] * k + i
    return s

def stamp (s : Array Nat) (x : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := s
    s[0] := x * 2
    return s

def twice : Pure (List Nat) := tarn_do
  unchecked do
    let seed := Array.replicate 8 0
    let s ← scaleCells seed 3 4
    let s ← stamp s 7
    let s ← scaleCells s 5 6
    return [s[0]]

def dispatch : Tx (List Nat) := Tarn.Tx.View.toTx (liftM twice)
plain_kernel dispatch

/-- info: 'dispatch.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dispatch.stdCore

-- A type abbreviation changes neither the array handoff nor the
-- scalar ordinals. Hide both occurrences of the array type.
abbrev Cells := Array Nat
abbrev Count := Nat

def scaleAliased (s : Cells) (k : Count) (n : Nat) : Pure Cells := tarn_do
  unchecked do
    let mut s := s
    for i in [0:n] do
      s[i] := s[i] * k + i
    return s

def typedCalls : Pure (List Nat) := tarn_do
  unchecked do
    let seed := Array.replicate 8 0
    let s ← scaleAliased seed 3 4
    let s ← stamp s 7
    let s ← scaleAliased s 5 6
    return [s[0]]

def typedEntry : Tx (List Nat) := Tarn.Tx.View.toTx (liftM typedCalls)
plain_kernel typedEntry

/-- info: 'typedEntry.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms typedEntry.stdCore

-- The second use crosses two bind continuations.
def localCalls : Pure (List Nat) := tarn_do
  unchecked do
    let f := scaleCells
    let seed := Array.replicate 8 0
    let s ← f seed 3 4
    let s ← stamp s 7
    let s ← f s 5 6
    return [s[0]]

def localEntry : Tx (List Nat) := Tarn.Tx.View.toTx (liftM localCalls)
plain_kernel localEntry

/-- info: 'localEntry.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms localEntry.stdCore

-- A repeated wrapper has just one syntactic call to the inner helper.
-- The two occurrences of each actual must still have different rows.
def passCells (s : Array Nat) (k n : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let s ← scaleCells s k n
    return s

def nested : Pure (List Nat) := tarn_do
  unchecked do
    let s ← passCells (Array.replicate 8 0) 0 4
    let s ← passCells s 0 4
    return [s[0]]

def repeated : Tx (List Nat) := Tarn.Tx.View.toTx (liftM nested)
plain_kernel repeated

/-- info: 'repeated.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms repeated.stdCore

-- This handoff needs the caller's bound on k for the direct write.
def storeCells (s : Array Nat) (k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := s
    for i in [0:2] do s[i] := k
    return s

def stores : Pure (List Nat) := tarn_do
  unchecked do
    let s ← storeCells (Array.replicate 8 0) 9
    let s ← stamp s 7
    let s ← storeCells s 10
    let s ← stamp s 11
    let once := scaleCells
    let s ← once s 2 4
    return [s[0]]

def bounded : Tx (List Nat) := Tarn.Tx.View.toTx (liftM stores)
plain_kernel bounded

/-- info: 'bounded.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bounded.stdCore

-- The first two scalars select a branch and a literal table entry.
-- They stay concrete even through a wrapper. Only the count is held.
def selectCells (s : Array Nat) (flag index n : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := s
    let factors : Array Nat := #[3, 5]
    let k := factors[index]
    if flag == 0 then
      s[0] := 1
    for i in [0:n] do
      s[i] := s[i] * k + i
    return s

def forwardCells (s : Array Nat) (flag index n : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let s ← selectCells s flag index n
    return s

def selections : Pure (List Nat) := tarn_do
  unchecked do
    let s ← forwardCells (Array.replicate 8 0) 0 0 4
    let s ← forwardCells s 1 1 6
    return [s[0]]

def selected : Tx (List Nat) := Tarn.Tx.View.toTx (liftM selections)
plain_kernel selected

/-- info: 'selected.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms selected.stdCore

-- The bound on a held read becomes available only when lowering the
-- caller's array. The child uses that word as its initial loop state.
def accumulate (s : Array Nat) (seed : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut x := seed
    for i in [0:2] do
      x := x + s[i]
    return x

def seedReads : Pure (List Nat) := tarn_do
  unchecked do
    let mut s := Array.replicate 4 0
    for i in [0:4] do s[i] := i + 1
    let a ← accumulate s s[0]
    let b ← accumulate s s[1]
    return [a,b]

def seeded : Tx (List Nat) := Tarn.Tx.View.toTx (liftM seedReads)
plain_kernel seeded

/-- info: 'seeded.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seeded.stdCore

open Lean in
run_cmd do
  Elab.Command.liftTermElabM do
    let word := mkApp4 (mkConst ``Tarn.Tx.Link.held) (mkNatLit 0) (mkNatLit 1) (mkNatLit 0) (mkNatLit 3)
    unless (← Meta.whnfD word).isAppOfArity ``Tarn.Tx.Link.held 4 do
      throwError "default transparency exposed the held literal"

open Tarn.Tx.DAG

private def exportHeld (ap : Arms) : IO (Array String × Array WordSite) := do
  let (a,g,ss) ← IO.ofExcept (lowerProgram ap)
  let (b,g,why,sites) ← IO.ofExcept (drawProgram a g ss)
  if let some msg := why then throw (IO.userError msg)
  unless sites.size == ss.size do throw (IO.userError "lost a parameter during tidying")
  return ((runtimeGraph b g).nodes.toArray,sites)

-- Compare all rows from the initial index to Next. The incoming
-- effect is the sole control edge crossing the interval.
private def turn (rows : Array String) (k n : Nat) : IO (Array String) := do
  let some test := rows.findIdx? (fun row => row.startsWith "S " && row.endsWith s!" {n}")
    | throw (IO.userError "missing count test")
  let start := test - 5
  let mut out := #[]
  for i in [start:rows.size] do
    let line := rows[i]!
    let fields := line.splitOn " "
    let part (x : String) : String := Id.run do
      let some j := x.toNat? | return x
      if j == k then return "k"
      if j == n then return "n"
      if j < start then return x
      return s!"local{j-start}"
    let normalized := if line.startsWith "U " then fields else fields.map part
    let normalized := if i == start+1 then normalized.set 2 "prev" else normalized
    out := out.push (" ".intercalate normalized)
    if line.startsWith "effect Next " then return out
  throw (IO.userError "missing back edge")

-- Run from formal with lake env lean --run ../tests/stress/held/Source.lean.
def main : IO Unit := do
  let (g,ss) ← exportHeld dispatch.ap
  let #[a,b,c,d] := ss.filterMap WordSite.parameter? | throw (IO.userError "expected four held words")
  unless (ss.map WordSite.line) == #[s!"PROC HELD 0 0 0 {a}",s!"PROC HELD 0 0 1 {b}",
      s!"PROC HELD 0 1 0 {c}",s!"PROC HELD 0 1 1 {d}"] &&
      #[a,b,c,d].map (g[·]!) == #["U 3","U 4","U 5","U 6"] do
    throw (IO.userError "bad held argument numbering")
  let first ← turn g a b
  unless first == (← turn g c d) && first.any (·.endsWith " k") do
    throw (IO.userError "different helper shapes")
  unless g.contains "U e" && (g.filter (·.startsWith "wmul ")).size == 2 do
    throw (IO.userError "stamp was not specialized")
  for s in ss do IO.println s.line
  IO.println s!"Matched {first.size} rows per turn"
  for (name,ap) in [("type aliases",typedEntry.ap),("local alias",localEntry.ap)] do
    let (rows,sites) ← exportHeld ap
    unless sites.map WordSite.line == ss.map WordSite.line && rows == g do
      throw (IO.userError s!"{name} changed the held arguments or the graph")
    IO.println s!"{name}: matched {sites.size} held arguments and {rows.size} graph rows"
  let (g,ss) ← exportHeld repeated.ap
  let args := ss.filterMap WordSite.parameter?
  unless args.size == 8 && args.toList.eraseDups.length == 4 &&
      (ss.toList.map (·.procedure)).eraseDups.length == 2 &&
      (g.filter (·.startsWith "wmul ")).size == 2 do
    throw (IO.userError "nested held words were merged or folded")
  let (g,ss) ← exportHeld bounded.ap
  unless (ss.filterMap WordSite.parameter?).map (g[·]!) == #["U 9","U a"] do
    throw (IO.userError "only the stores should be held, not the tiny or single-use calls")
  let (g,ss) ← exportHeld selected.ap
  let indices := (g.filter (·.startsWith "effect Data(3,5) ")).filterMap fun line =>
    (line.splitOn " ").getLast?.bind String.toNat?
  unless ss.map WordSite.held == #[some (0,0),some (1,0),some (2,0),some (3,0)] &&
      (ss.filterMap WordSite.parameter?).map (g[·]!) == #["U 4","U 4","U 6","U 6"] &&
      indices.map (g[·]!) == #["U 0","U 1"] && (g.filter (·.startsWith "effect Put ")).size == 3 do
    throw (IO.userError s!"expected only the counts at four distinct sites: {ss.map WordSite.line}")
  let (_,ss) ← exportHeld seeded.ap
  unless ss.map WordSite.held == #[some (0,0),some (1,0)] do
    throw (IO.userError "lost the held reads used as loop seeds")
