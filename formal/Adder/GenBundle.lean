/- Untrusted writer for scalar split artifacts. Each satellite imports
   only the source and library. Main imports their closed endpoint proofs. -/
import Adder.GenArr
import Adder.Satellite

namespace Adder.Kernel.Gen

structure ModulePlan where
  index : Nat
  addr : Nat
  -- body, dispatcher target, caller stub (if called by Main)
  routes : List (Nat × Nat × Option Nat)

def ModulePlan.ns (m : ModulePlan) := s!"ArtifactSat{m.index}"

def satText (k : Src) (kernel ir facts code plan : String) (m : ModulePlan) :
    Except String String := do
  let μ := k.c.modulus
  let l ← lowered μ k (fromHex code) ir facts
  let fns ← parseFns μ (plan.splitOn "\n")
  let reading : Reading := { sem := l.sem, goal := "", kernel := ⟨l.nodes,l.outs,l.bodies,l.reqs,μ⟩, bodies := "lowBodies", fns := fns }
  let job : GenM String := do
    let mut out := ""
    for fn in fns do out := out ++ (← functionText μ l.bodies l.low reading fn)
    return out
  let (sections,_) ← job.whole
  let mut out := header ⟨kernel,["Export","Adder.Satellite","Adder.Plain"],m.ns⟩ [] ++
    modulusDefs μ kernel ++ lowerDefs l code ++
    "theorem nonempty : code.isEmpty = false := by decide +kernel\n\n" ++ sections
  let mut value := ""
  let mut proof := ""
  let mut cases := ""
  for ((f,target,_),i) in m.routes.zip (List.range m.routes.length) do
    let some fn := fns.find? (·.number == f) | throw "missing satellite frame"
    let res := s!"Dense.result μ lowBodies {f} lowBody{f} lowNext{f} {fn.args}"
    let some j := Rom.trace l.low (Dense.enter fn.args (target+8+4*fn.args) fn.entry) target
      | throw s!"bad dense wrapper for frame {f}"
    let r := j+1
    let some t := Rom.trace l.low (Dense.leave fn.results) r | throw "bad return wrapper"
    let pc := i*10
    let hit := s!"Dense.frame (pc := {target}) (r := {r}) (j := {j}) (t := {t}) (d := 1) (u := 1) ctx_ok (fncode{f} cd)" ++ String.join (List.replicate 7 " (by decide +kernel)")
    value := value ++ s!"if {f} = cd 0 then .returns ({res} cd) else\n  "
    proof := proof ++ s!"Dense.branch (id := {f}) (pc := {pc}) (target := {target}) (j := {pc+9}) (d := 1) ctx_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) ({hit}) <|\n  "
    cases := cases ++ s!"theorem route{f} (cd : Call) (h : cd 0 = {f}) : Dense.At cd code 0 (.returns ({res} cd)) := by\n" ++
      s!"  have run := runs cd\n  have good := (checked cd).2\n  simp [entry,answer,h] at run good\n  exact ⟨run,good⟩\n\n"
  let endPc := m.routes.length*10
  out := out ++ s!"def answer (cd : Call) : Outcome :=\n  {value}.reverts []\n\n" ++
    s!"theorem checked (cd : Call) : Dense.At cd code 0 (answer cd) :=\n  {proof}Dense.fallback (pc := {endPc}) (j := {endPc+2}) (d := 1) ctx_ok (by decide +kernel) (by decide +kernel)\n\n" ++
    "def entry (cd : Call) : May (List Nat) := match answer cd with\n  | .returns ws => .ok ws\n  | .reverts bs => .error bs\n\n" ++
    "theorem runs (cd : Call) : Runs cd code (Outcome.of (entry cd)) := by\n  have h := (checked cd).1\n  unfold entry\n  cases he : answer cd <;> rw [he] at h <;> exact h\n\n" ++
    s!"/-- info: '{m.ns}.runs' depends on axioms: [propext, Quot.sound] -/\n#guard_msgs in\n#print axioms runs\n\n" ++ cases
  return out ++ s!"end\nend {m.ns}\n"

def bundle (given : Kernel.Compiled) (kernel base : String) (modules : List ModulePlan) (limit : Nat) : IO Unit := do
  let k := Src.ofRead given
  let ir ← IO.FS.readFile (base ++ ".ir")
  let facts ← IO.FS.readFile (base ++ ".facts")
  let code ← IO.FS.readFile (base ++ ".hex")
  let plan ← IO.FS.readFile (base ++ ".plan")
  let (_,after) ← IO.ofExcept (parsePlan k.c.modulus (plan.splitOn "\n"))
  let fns ← IO.ofExcept (parseFns k.c.modulus after)
  let mut links := []
  let mut pins := "class Pins (chain : Chain) : Prop where\n"
  let mut names := ""
  for m in modules do
    let file := s!"out/sat_{m.index}"
    let sat ← IO.FS.readFile (file ++ ".hex")
    let text ← IO.ofExcept (satText k kernel ir facts sat (← IO.FS.readFile (file ++ ".plan")) m)
    GenArr.writeModules m.ns text limit
    names := names ++ (← IO.FS.readFile (m.ns ++ ".modules"))
    pins := pins ++ s!"  pin{m.index} : chain.codeAt {m.addr} = {m.ns}.code\n"
    for (f,_,stub) in m.routes do
      let some pc := stub | continue
      let some fn := fns.find? (·.number == f) | throw (IO.userError "missing remote frame")
      let o := 4096
      let ok := pc+8
      let j := pc+4
      let t := ok+1+5*fn.results
      let region := Dense.scratch o fn.args fn.results
      let link := s!"theorem fnAt{f} : bodyAt lowBodies {f} = some (.plain lowBody{f} lowNext{f}) := rfl\n\n" ++
        s!"def region{f} : Region := {regionText region}\n\ndef span{f} : Span := []\n\ndef exit{f} : List Seg := []\n\n" ++
        s!"theorem fncode{f} (cd : Call) : FnCode μ cd ctx.code (loopsBelow μ cd lowBodies {f}) lowBody{f} lowNext{f} {fn.args} {fn.entry} {list (fn.ins.map toString)} {list (fn.outs.map toString)} region{f} span{f} 0 1 exit{f} :=\n" ++
        s!"  Dense.stub (o := {o}) (addr := {m.addr}) (code := {m.ns}.code) (id := {f}) (pc := {pc}) (j := {j}) (ok := {ok}) (t := {t}) ctx_ok\n" ++
        s!"    (Dense.certified {m.ns}.nonempty (by decide +kernel) (by decide +kernel)) (Pins.pin{m.index} (chain := cd.chain)) (by decide +kernel) (by decide +kernel) {m.ns}.route{f}\n   " ++
        String.join (List.replicate 7 " (by decide +kernel)") ++ "\n\n"
      links := (f,region,link)::links
  let main ← IO.ofExcept (structured k.c.modulus k ⟨kernel,"Export"::"Adder.Satellite"::modules.map ModulePlan.ns,"Artifact"⟩
    code ir facts plan none "" links (pins ++ "\n"))
  GenArr.writeModules "Artifact" main limit
  IO.FS.writeFile "Artifact.modules" (names ++ (← IO.FS.readFile "Artifact.modules"))

end Adder.Kernel.Gen
