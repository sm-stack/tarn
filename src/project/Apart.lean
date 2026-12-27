/- Whether the modules of a project can be replayed one after the other, each
   in a process of its own. TxProbe.lean asks it before `replay.rs` does so. It
   reads the environment that the probe has and adds nothing to it. -/
namespace Apart
open Lean

/-- Why a module over `modules` cannot be replayed by itself, if so. The kernel
    then takes their constants as the objects have them, where one replay of
    all takes what it made itself. The two are the same but for what a replay
    leaves out: it does not compare a constant of `Quot`, nor what an inductive
    type says of itself beside its constructors. So the kernel makes each type
    once more here, under another name. An unsafe one it lets nothing safe use. -/
def why (env : Environment) (modules : Array ModuleIdx) : Option String := Id.run do
  let kernel := env.toKernelEnv
  for i in modules do
    let module := env.header.moduleNames[i.toNat]!
    if [`Init, `Std, `Lean].contains module.getRoot then continue
    for c in env.header.moduleData[i.toNat]!.constants do
      if c matches .quotInfo _ then return s!"{module} has a constant of Quot, {c.name}"
      let .inductInfo t := c | continue
      if t.isUnsafe then continue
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
