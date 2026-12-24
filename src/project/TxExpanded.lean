/- Print what the macros of a Tx project left of its source: every definition
   and structure of the project that a definition of Main uses, as the kernel
   has it, with implicit arguments and without notation. Main is loaded as
   data, so no syntax, printer or initializer of the project acts on what is
   printed. A proof is printed as `⋯`. Names of Lean and Tarn are listed and
   not opened: read them in the library. -/
import Lean.PrettyPrinter

open Lean

namespace TxExpanded

def library (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => [`Init, `Std, `Lean, `Tarn].contains env.header.moduleNames[i.toNat]!.getRoot
  | none => true

/-- What `n` uses, itself first and then the rest in the order of their use.
    A proof is not entered, and nothing of a library is. -/
partial def reached (env : Environment) (n : Name) : StateM (NameSet × Array Name) Unit := do
  if (← get).1.contains n then return
  modify fun (seen,order) => (seen.insert n,order.push n)
  if library env n then return
  match env.find? n with
  | some (.defnInfo d) => for c in d.type.getUsedConstants ++ d.value.getUsedConstants do reached env c
  | some (.inductInfo d) => for c in d.ctors do reached env c
  | some (.opaqueInfo d) => for c in d.type.getUsedConstants ++ d.value.getUsedConstants do reached env c
  | some (.ctorInfo d) => for c in d.type.getUsedConstants do reached env c
  | some (.axiomInfo d) => for c in d.type.getUsedConstants do reached env c
  | _ => return

def options : Options := Options.empty
  |>.set `pp.explicit true |>.set `pp.notation false |>.set `pp.fullNames true
  |>.set `pp.fieldNotation false |>.set `pp.proofs false |>.set `pp.deepTerms true |>.set `pp.maxSteps 10000000
  |>.set `maxRecDepth 65536 |>.set `maxHeartbeats 0

def shown (e : Expr) : MetaM String := return (← PrettyPrinter.ppExpr e).pretty 100

def main (name : String) : IO Unit := do
  let env ← importModules #[{ module := `Main }] {}
  let root := name.toName
  unless (env.find? root).any (·.isDefinition) && !library env root do
    throw <| .userError s!"no definition {name} in this project"
  let (_,_,order) := (reached env root).run ({},#[])
  let body : MetaM Unit := do
    let mut rest := #[]
    for n in order do
      if library env n then continue
      match env.find? n with
      | some (.defnInfo d) =>
        IO.println s!"def {n} : {← shown d.type} :=\n  {(← shown d.value).replace "\n" "\n  "}\n"
      | some (.inductInfo d) => IO.println s!"inductive {n} : {← shown d.type}"
      | some (.ctorInfo d) => IO.println s!"  | {n} : {(← shown d.type).replace "\n" "\n    "}\n"
      -- A `partial def` is one of these: what it computes is not in the term.
      | some (.opaqueInfo d) => IO.println s!"opaque {n} : {← shown d.type}\n"
      | some (.axiomInfo d) => IO.println s!"axiom {n} : {← shown d.type}\n"
      | _ => rest := rest.push n
    unless rest.isEmpty do
      IO.println "Proofs and recursors of the project, not printed here"
      for n in rest do IO.println s!"  {n}"
      IO.println ""
    IO.println "Used of the libraries, not printed here"
    for n in order do
      if library env n && n.getRoot == `Tarn then IO.println s!"  {n}"
  let _ ← (body.run' {} {}).toIO { fileName := "", fileMap := default, options, maxRecDepth := 65536, maxHeartbeats := 0 } { env }

end TxExpanded
