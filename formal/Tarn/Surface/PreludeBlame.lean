/- The statement that the reader refuses. Lean's reader works on terms that
   have no place in the source, so its own error names a function at most.
   Here the function is read again with its body cut after a statement, and
   the shortest body that is refused for the same reason ends in the one to
   blame. It runs after a refusal alone, and nothing that it defines is kept. -/
import Tarn.Prelude
namespace Tarn.Blame
open Lean Elab Command

/-- The `do` elements of a body in the order of the text, and those kept. -/
structure Cut where
  left : Nat
  done : Bool := false
  last : Option Syntax := none

/-- What a cut leaves at the end of a block: a test in the innermost one,
    since what nothing reads is dropped and not refused, and then `skip`, or
    `stop` in the body itself. A loop that reverts in each turn is refused. -/
structure Tail where
  test : Array Syntax := #[]
  skip : Array Syntax := #[]
  stop : Array Syntax := #[]

open Tarn.Surface in
private def refusal (value : Option Term) : CommandElabM Tail := do
  let item (e : Syntax) := mkNode ``Parser.Term.doSeqItem #[e,mkNullNode]
  let test ← value.mapM fun v => `(doElem| require! $v != 7)
  let skip ← `(doElem| pure ())
  let stop ← `(doElem| throw [])
  return ⟨(test.map (item ·)).toArray,#[item skip],#[item stop]⟩

/-- `s` with its first `left` elements and `tail` after them, in each block
    that the cut goes through. -/
private partial def cut (tail : Tail) (s : Syntax) (nested := false) : StateM Cut Syntax := do
  let block := s.isOfKind ``Parser.Term.doSeqIndent
  unless block || s.isOfKind ``Parser.Term.doSeqBracketed do
    let .node info kind args := s | return s
    return .node info kind (← args.mapM (cut tail · nested))
  let i := if block then 0 else 1
  let mut kept := #[]
  let mut inner := false
  for item in s[i].getArgs do
    if (← get).done || (← get).left == 0 then
      inner := !(← get).done
      modify ({· with done := true})
      break
    modify fun c => {c with left := c.left-1, last := some item}
    kept := kept.push (← cut tail item true)
  if (← get).done then kept := kept ++ (if inner then tail.test else #[]) ++ (if nested then tail.skip else tail.stop)
  return s.setArg i (mkNullNode kept)

/-- The name that an element binds or updates, before its `:=` or `←`. One
    with a block of its own, as a loop, has none. -/
private partial def target (s : Syntax) : Option Name :=
  if (s.find? (·.isOfKind ``Parser.Term.doSeqIndent)).isSome then none else
  let rec leaves (s : Syntax) : Array Syntax := match s with
    | .node _ _ args => args.flatMap leaves
    | s => #[s]
  let all := leaves s
  match all.findIdx? fun a => [":=","←"].contains a.getAtomVal with
  | none => none
  | some i => (all.extract 0 i).findSome? fun a => if a.isIdent then some a.getId else none

/-- `s` as a definition `name` without its attributes, where `f` names `g`. -/
private partial def rename (name : Name) (within : Option (Name × Name)) (s : Syntax) : Syntax :=
  if s.isOfKind ``Parser.Command.declModifiers then
    (s.setArg 0 mkNullNode).setArg 1 mkNullNode
  else if s.isOfKind ``Parser.Command.declId then
    mkNode ``Parser.Command.declId #[mkIdent name,mkNullNode]
  else match s with
    | .ident _ _ n _ => match within with
      | some (f,g) => if f == n || f.toString.endsWith s!".{n}" then mkIdentFrom s g else s
      | none => s
    | .node info kind args => .node info kind (args.map (rename name within))
    | s => s

private structure Source where
  name : Name
  path : String
  map : FileMap
  /-- What opens names before it, and the command itself. -/
  before : Array Syntax
  command : Syntax
  start : String.Pos.Raw
deriving Inhabited

private def openers : List Name := [``Parser.Command.open,``Parser.Command.namespace,``Parser.Command.section,
  ``Parser.Command.end,``Parser.Command.variable,``Parser.Command.universe,``Parser.Command.set_option]

/-- The text of `f`, or none where it is not of the project's sources. -/
private def source? (offset : Nat) (f : Name) : CommandElabM (Option Source) := do
  let env ← getEnv
  let some r ← findDeclarationRanges? f | return none
  let file := match env.getModuleIdxFor? f with
    | none => "src/Main.lean"
    | some i => "src/" ++ env.header.moduleNames[i.toNat]!.toString.replace "." "/" ++ ".lean"
  let disk := System.FilePath.mk ("../" ++ file)
  unless ← disk.pathExists do return none
  let map := (← IO.FS.readFile disk).toFileMap
  let line := r.selectionRange.pos.line - (if file == "src/Main.lean" then offset else 0)
  let start := map.ofPosition ⟨line,r.selectionRange.pos.column⟩
  let ctx := Parser.mkInputContext map.source file (endPos_valid := Nat.le_refl _)
  let mut (_,state,_) ← Parser.parseHeader ctx
  let mut before := #[]
  let saved ← get
  modify fun s => {s with scopes := [{header := "", opts := s.scopes.head!.opts}]}
  try
    while true do
      let scope ← getScope
      let (s,next,_) := Parser.parseCommand ctx
        {env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls} state {}
      if Parser.isTerminalCommand s then return none
      if s.getTailPos?.any (start < ·) then
        return some ⟨f,file,map,before,s,start⟩
      if openers.contains s.getKind then
        before := before.push s
        elabCommand s
      state := next
    return none
  finally set saved

/-- What stands first in an error, without what changes from one body to
    another: the path to it, numbers and the names given here. -/
private def reason (text : String) : String :=
  let lines := text.splitOn "\n" |>.filter fun l => !(l.startsWith "While reading ") && !l.trimAscii.isEmpty
  let line := lines.headD ""
  let line := (line.splitOn "Tarn: ").getLastD line
  let line := (line.splitOn "tarn_do: ").getLastD line
  String.ofList (line.toList.filter fun c => !c.isDigit)

/-- Why `chain`, functions each called by the one before it, is refused. Of
    the last only what `tail` ends is there, if a cut is given. -/
private def refused (sig : Option String) (chain : Array Source) (kept : Option (Nat × Tail))
    (read : Name → CommandElabM Unit) : CommandElabM (Option String × Option Syntax) := do
  let saved ← get
  let probe (i : Nat) := Name.mkSimple s!"tarnBlame{i}"
  let mut last := none
  try
    modify fun s => {s with messages := {}}
    let mut said := none
    for k in [0:chain.size] do
      let i := chain.size-1-k
      let f := chain[i]!
      let within := if h : i+1 < chain.size then some (chain[i+1].name,`_root_ ++ probe (i+1)) else none
      let mut command := rename (`_root_ ++ probe i) within f.command
      if let (0,some (left,tail)) := (k,kept) then
        let (c,state) := (cut tail command).run {left}
        command := c
        last := state.last
      modify fun s => {s with scopes := [{header := "", opts := s.scopes.head!.opts}]}
      for s in f.before do elabCommand s
      elabCommand command
      modify fun s => {s with scopes := [{header := "", opts := s.scopes.head!.opts}]}
      if (← get).messages.hasErrors then break
      if i > 0 && Read.plainFn.hasTag (← getEnv) f.name then
        elabCommand (← `(attribute [internal] $(mkIdent (`_root_ ++ probe i))))
    unless (← get).messages.hasErrors do
      if let some sig := sig then
        modifyEnv fun env => ABI.routes.setState env #[(probe 0,sig)]
      else modifyEnv fun env => ABI.routes.setState env #[]
      try read (probe 0) catch e => said := some (← e.toMessageData.toString)
    if said.isNone then
      for m in (← get).messages.toList do
        if said.isNone && m.severity == .error then said := some (← m.data.toString)
    return (said,last)
  finally set saved

/-- How many elements the body of `f` has. -/
private def size (f : Source) : Nat :=
  let all := 1000000
  all - ((cut {} f.command).run {left := all}).2.left

/-- The first element of the last of `chain` that is refused for `why`. -/
private def search (sig : Option String) (chain : Array Source) (why : String) (until_ : Nat)
    (read : Name → CommandElabM Unit) : CommandElabM (Option Syntax) := do
  let n := size chain.back!
  let same (left : Nat) : CommandElabM (Bool × Option Syntax) := do
    let (_,state) := (cut {} chain.back!.command).run {left}
    let mut tails := #[]
    if let some x := state.last.bind target then
      let x := mkIdent x
      tails := #[← refusal (some (← `($x))),← refusal (some (← `(($x).size)))]
    for tail in tails.push (← refusal none) do
      let said := (← refused sig chain (some (left,tail)) read).1
      if said.any (reason · == why) then return (true,state.last)
    return (false,state.last)
  let mut (low,high,found) := (0,n,none)
  -- The whole body is refused, and its last element is to blame if no less is.
  while low < high do
    if (← IO.monoMsNow) > until_ then return none
    let mid := (low+high)/2
    let (bad,last) ← same mid
    if bad then
      high := mid
      found := last
    else low := mid+1
  if low == n then found := ((cut {} chain.back!.command).run {left := n}).2.last
  return found

private def place (f : Source) (pos : String.Pos.Raw) : String :=
  let at_ := f.map.toPosition pos
  s!"{f.path}:{at_.line}:{at_.column} {f.name}\n"

/-- Writes the place to blame and then those of the calls around it. Main
    stands `offset` lines down in the module that runs this. -/
def run (entry : Name) (offset : Nat) (file : String) (read : Name → CommandElabM Unit) : CommandElabM Unit := do
  let until_ := (← IO.monoMsNow) + 30000
  let routes := Prelude.routesFor (← getEnv) (← Prelude.projectEntry entry)
  let roots := if routes.isEmpty then #[(entry,none)] else routes.map fun (f,sig) => (f,some sig)
  for (f,sig) in roots do
    let some root ← source? offset f | continue
    let (some said,_) ← refused sig #[root] none read | continue
    let why := reason said
    let mut chain := #[root]
    let mut found := #[]
    let some first ← search sig chain why until_ read | return
    let mut s := first
    found := found.push (place root (s.getPos?.getD root.start))
    -- Then into the functions that the error or the statement names.
    for _ in [0:8] do
      let mut next := none
      for g in ← liftCoreM <| Read.reached chain.back!.name do
        if next.isNone && !chain.any (·.name == g) && (s.find? fun x => x.isIdent && (g == x.getId || g.toString.endsWith s!".{x.getId}")).isSome then
          if let some g ← source? offset g then
            if size g > 0 then next := some g
      let some g := next | break
      let deeper := chain.push g
      -- Where the callee is refused even with nothing in it, the call is.
      unless (← refused sig deeper none read).1.any (reason · == why) do break
      if (← refused sig deeper (some (0,← refusal none)) read).1.any (reason · == why) then break
      let some inner ← search sig deeper why until_ read | break
      s := inner
      chain := deeper
      found := found.push (place g (s.getPos?.getD g.start))
    IO.FS.writeFile file (String.join found.toList.reverse)
    return

end Tarn.Blame
