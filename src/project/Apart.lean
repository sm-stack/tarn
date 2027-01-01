/- Whether the modules of a project can be replayed at all, and one after the
   other, each in a process of its own. TxProbe.lean asks it before `replay.rs`
   does so. It reads the environment that the probe has and adds nothing to it. -/
namespace Apart
open Lean

def toolchain (env : Environment) (i : ModuleIdx) : Bool :=
  [`Init, `Std, `Lean].contains env.header.moduleNames[i.toNat]!.getRoot

/-- The modules that `root` reaches, `root` last, in the order in which Lean
    loads them for it. -/
partial def order (env : Environment) (root : Name) : Array ModuleIdx :=
  (visit root (Array.replicate env.header.moduleNames.size false, #[])).2
where
  visit (n : Name) (s : Array Bool × Array ModuleIdx) : Array Bool × Array ModuleIdx := Id.run do
    let some i := env.getModuleIdx? n | return s
    if s.1[i.toNat]! then return s
    let mut s := (s.1.set! i.toNat true, s.2)
    for j in env.header.moduleData[i.toNat]!.imports do s := visit j.module s
    return (s.1, s.2.push i)

/-- What is wrong with the names in one of `modules`, if anything. An object
    lists them beside its constants, and Lean finds a constant by the name in
    that list. The compiler takes the list from the constants. Where the two
    differ no replay says what was checked, so this is no reason for another
    one: the audit ends. -/
def misnamed (env : Environment) (modules : Array ModuleIdx) : Option String := Id.run do
  for i in modules do
    if toolchain env i then continue
    let module := env.header.moduleNames[i.toNat]!
    let data := env.header.moduleData[i.toNat]!
    unless data.constNames.size == data.constants.size do
      return s!"{module} has {data.constNames.size} names for {data.constants.size} constants"
    for n in data.constNames, c in data.constants do
      unless n == c.name do return s!"{module} has {c.name} under the name {n}"
  return none

/-- `collectAxioms` asks for a monad that has an environment. -/
def axiomsOf (env : Environment) (n : Name) : Array Name :=
  let m : MonadEnv (StateM Environment) := { getEnv := get, modifyEnv := modify }
  Id.run (StateT.run' (@collectAxioms _ _ m n) env)

/-- Only proofs of the very same statement can be interchanged. Check
    the declaration itself, including the order of universe parameters. -/
def sameStatement : ConstantInfo → ConstantInfo → Bool
  | .thmInfo a, .thmInfo b => a.levelParams == b.levelParams && a.type == b.type
  | _, _ => false

/-- A replay of Main visits only the last of two independent proofs of a
    theorem. Replay the other defining module separately. After Main every
    module already has a replay of its own. In either case a replay of a
    module skips declarations it imports, so no duplicate may shadow one
    in that module's own import closure. Check every copy's proof, not
    just the value found by name in the combined environment. -/
def twice (env : Environment) (main root : Name) : Except String (Array ModuleIdx) := do
  let name (i : ModuleIdx) := env.header.moduleNames[i.toNat]!
  let data (i : ModuleIdx) := env.header.moduleData[i.toNat]!
  let first := order env main
  let below := first.foldl (init := Array.replicate env.header.moduleNames.size false) fun s i => s.set! i.toNat true
  let all := order env root
  let mut seen : Std.HashMap Name (ModuleIdx × ConstantInfo) := {}
  let mut other : NameSet := {}
  let mut after : NameSet := {}
  let mut errors := #[]
  for i in all do
    if toolchain env i then continue
    for c in (data i).constants do
      let n := c.name
      if !below[i.toNat]! then after := after.insert n
      if let some (prior, d) := seen[n]? then
        if prior == i || !sameStatement c d then
          errors := errors.push s!"{name i} has {n} again"
        if after.contains n || d != c then other := other.insert n
      seen := seen.insert n (i,c)
  for i in all do
    unless toolchain env i do continue
    for n in (data i).constNames, c in (data i).constants do
      if after.contains n then errors := errors.push s!"{name i} has {n} as well"
      else if seen[n]?.any (·.2 != c) then other := other.insert n
  let mut last : NameSet := {}
  let mut found : Array ModuleIdx := #[]
  let later := all.filter fun i => !below[i.toNat]!
  for i in first.reverse ++ later do
    let mut own : NameSet := {}
    for n in (data i).constNames, c in (data i).constants do
      unless other.contains n do continue
      let .thmInfo t := c | do
        errors := errors.push s!"{name i} has another {n}, which is no theorem"
        continue
      for m in t.value.getUsedConstants do
        for a in axiomsOf env m do
          unless a == `propext || a == `Quot.sound do
            errors := errors.push s!"a proof of {n} in {name i} rests on {a}"
      let earlier := last.contains n
      last := last.insert n
      if toolchain env i then continue
      if below[i.toNat]! && earlier && !found.contains i then found := found.push i
      own := own.insert n
    if !own.isEmpty then
      for j in order env (name i) do
        if i == j then continue
        for n in (data j).constNames do
          if own.contains n then errors := errors.push s!"{name i} has {n} again"
  unless errors.isEmpty do throw (String.intercalate ", " errors.toList.eraseDups)
  return found

/-- Why a module that `root` reaches cannot be replayed by itself, if so. The kernel then takes the constants below one as the
    objects have them, where one replay of all takes what it made itself. The
    two are the same but for what a replay leaves out: it does not look at a
    second proof (`twice`), at a constant that says it is unsafe, at one of
    `Quot`, nor at what an inductive type says of itself beside its
    constructors. So the kernel makes each type once more here, under another
    name. An unsafe one it lets nothing safe use, but a safe type may not have
    an unsafe constructor or recursor. -/
def why (env : Environment) (root : Name) : Option String := Id.run do
  let modules := order env root
  let kernel := env.toKernelEnv
  for i in modules do
    if toolchain env i then continue
    let module := env.header.moduleNames[i.toNat]!
    for c in env.header.moduleData[i.toNat]!.constants do
      if c matches .quotInfo _ then return s!"{module} has a constant of Quot, {c.name}"
      let .inductInfo t := c | continue
      if t.isUnsafe then continue
      for n in (t.name ++ `rec) :: t.ctors do
        unless (env.find? n).any (!·.isUnsafe) do return s!"{module} has no safe {n}"
      let types := t.all.filterMap fun n => match env.find? n with | some (.inductInfo u) => some u | _ => none
      let own := types.flatMap fun u => u.name :: u.ctors
      let other (n : Name) := `Apart.again ++ n
      let named (e : Expr) := e.replace fun
        | .const n us => if own.contains n then some (.const (other n) us) else none
        | _ => none
      let made : List InductiveType := types.map fun u => {
        name := other u.name, type := named u.type
        ctors := u.ctors.map fun n => { name := other n, type := named ((env.find? n).map (·.type) |>.getD (.sort .zero)) } }
      let .ok kernel := kernel.addDeclCore 0 0 (.inductDecl t.levelParams t.numParams made false) (cancelTk? := none)
        | return s!"the kernel does not make {t.name} of {module}"
      let same := match kernel.find? (other t.name) with
        | some (.inductInfo u) => u == { t with name := u.name, type := named t.type, all := t.all.map other, ctors := t.ctors.map other }
        | _ => false
      unless same do return s!"the kernel makes another {t.name} than {module} has"
  return none

end Apart
