/- Untrusted writer for split artifacts. Each satellite imports
   only the source and library. Main imports their closed endpoint proofs. -/
import Adder.GenArr
import Adder.SatelliteArray

namespace Adder.Kernel.Gen

structure ModulePlan where
  index : Nat
  addr : Nat
  -- body, dispatcher target, caller stub (if called by Main)
  routes : List (Nat × Nat × Option Nat)

def ModulePlan.ns (m : ModulePlan) := s!"ArtifactSat{m.index}"

def dispatch (m : ModulePlan) (fns : List FnPlan) (base : String)
    (endpoint : FnPlan → Nat → Except String (String × String)) : Except String String := do
  let mut out := base
  let mut value := ""
  let mut proof := ""
  let mut cases := ""
  for ((f,target,_),i) in m.routes.zip (List.range m.routes.length) do
    let some fn := fns.find? (·.number == f) | throw "missing satellite frame"
    let (res,hit) ← endpoint fn target
    let pc := i*10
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

def satText (k : Src) (source kernel ir facts code plan : String) (m : ModulePlan) :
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
  let mut out := header ⟨kernel,[source,"Adder.Satellite","Adder.Plain"],m.ns⟩ [] ++
    modulusDefs μ kernel ++ lowerDefs l code ++
    "theorem nonempty : code.isEmpty = false := by decide +kernel\n\n" ++ sections
  dispatch m fns out fun fn target => do
    let f := fn.number
    let res := s!"Dense.result μ lowBodies {f} lowBody{f} lowNext{f} {fn.args}"
    let some j := Rom.trace l.low (Dense.enter fn.args (target+8+4*fn.args) fn.entry) target
      | throw s!"bad dense wrapper for frame {f}"
    let r := j+1
    let some t := Rom.trace l.low (Dense.leave fn.results) r | throw "bad return wrapper"
    let hit := s!"Dense.frame (pc := {target}) (r := {r}) (j := {j}) (t := {t}) (d := 1) (u := 1) ctx_ok (fncode{f} cd)" ++ String.join (List.replicate 7 " (by decide +kernel)")
    return (res,hit)

def arraySat (given : Kernel.Compiled) (source kernel facts low code plan : String) (lo : Nat)
    (m : ModulePlan) : Except String String := do
  let (j,_) ← GenArr.jobOf given code facts (s!"REGIONS {lo}\nEND 0 :\n" ++ plan) low
  -- Discharge postponed obligations at each step, as in the split Main
  -- proof. Otherwise each enclosing continuation revisits the whole tail.
  let j := { j with share := true }
  let job : GenM String := do
    let mut out := ""
    for (f,target,_) in m.routes do
      let some fn := j.fns.find? (·.number == f) | throw "missing satellite body"
      let (v,B) ← GenArr.lift (j.inside f)
      if let [y] := B.anext then
        let some a := B.nodes.findIdx? (· == .avar 0) | throw "missing input array"
        let r := target+37
        let first : CState := ⟨fn.entry,[.lit r,.addr 0,.len a,.addr 1],Dense.arrayView lo a⟩
        let name ← addState first
        let ret := fun (_ : GenArr.View) (_ : GenArr.Facts) (s : CState) (n h : String) => do
          let .addr i :: .len x :: [] := s.tags | throw s!"bad array output {state s}"
          let some t := Rom.trace v.c Dense.arrayReturn s.pc | throw "invalid array return"
          pure <| s!"Dense.finishArray (E := WordCopy.layoutOf {h}) (s := {n}) (j := {i}) (a := {x}) (lo := {lo}) (y := {y}) (t := {t}) {v.ok}" ++
            String.join (List.replicate 5 " (by decide +kernel)") ++ s!" {h}"
        let term ← GenArr.follow j v [] {ret := some ret} fn.plan first name "h"
        let result := s!"Dense.mapped μ lowBodies {f} lowBody{f} {y} cd"
        let proof := term.replace GenArr.qT s!"(Dense.endpointBack cd ctx.code ({result}))"
        out := out ++ s!"theorem hit{f} (cd : Call) : Dense.At cd code {target} (.returns ({result})) :=\n  " ++
          s!"Dense.arrayFrame (a := {a}) (lo := {lo}) (r := {r}) (e := {fn.entry}) (j := {r-1}) {v.ok}" ++
          String.join (List.replicate 5 " (by decide +kernel)") ++ s!" fun _ (h : AState μ cd _ _ _ {name} _) =>\n  {proof}\n\n"
        continue
      let k := fn.args-1
      let ts ← (List.range k).mapM fun i => do
        let some x := B.nodes.findIdx? (· == .wvar i) | throw s!"unused argument {i} in satellite {f}"
        pure (Tag.is x)
      let r := target+11+4*k
      let first : CState := ⟨fn.entry,.lit r :: (ts ++ [.lit lo]),[Slice.reserve]⟩
      let name ← addState first
      let ret := fun (_ : GenArr.View) (_ : GenArr.Facts) (s : CState) (n h : String) => do
        let some t := Rom.trace v.c (Dense.leave fn.results) s.pc | throw "invalid satellite return"
        pure s!"Dense.finishArr (s := {n}) (t := {t}) {v.ok} (by decide +kernel) (by decide +kernel) (by decide +kernel) {h}"
      let term ← GenArr.follow j v [] {ret := some ret} fn.plan first name "h"
      let result := s!"Dense.result μ lowBodies {f} lowBody{f} lowB{f}.next {k} cd"
      let proof := term.replace GenArr.qT s!"(Dense.endpointBack cd ctx.code ({result}))"
      out := out ++ s!"theorem hit{f} (cd : Call) : Dense.At cd code {target} (.returns ({result})) :=\n  " ++
        s!"Dense.frameArr (ts := {list (ts.map tag)}) (lo := {lo}) (r := {r}) (e := {fn.entry}) (j := {r-1}) {v.ok} " ++
        String.join (List.replicate 4 " (by decide +kernel)") ++ s!" fun _ (h : AState μ cd _ _ _ {name} _) =>\n  {proof}\n\n"
    return out
  let (hits,w) ← job.run {}
  let imports := if w.checks.contains "PureCall." then ["Adder.Precompile"] else []
  let out := header ⟨kernel,[source,"Adder.SatelliteArray","Adder.StepProof"],m.ns⟩ imports ++
    modulusDefs j.μ kernel ++ (← GenArr.defs j code true) ++
    "theorem nonempty : code.isEmpty = false := by decide +kernel\n\n" ++ w.defs ++ w.checks ++
    hits.replace "(by decide +kernel)" "(adder_step% (by decide +kernel))"
  dispatch m j.fns out fun fn _ => do
    let f := fn.number
    let (_,B) ← j.inside f
    if let [y] := B.anext then
      return (s!"Dense.mapped μ lowBodies {f} lowBody{f} {y}", s!"hit{f} cd")
    return (s!"Dense.result μ lowBodies {f} lowBody{f} lowB{f}.next {fn.args-1}", s!"hit{f} cd")

def bundle (given : Kernel.Compiled) (kernel base : String) (modules : List ModulePlan) (limit : Nat) (source : String := "Export") : IO Unit := do
  let k := Src.ofRead given
  let ir ← IO.FS.readFile (base ++ ".ir")
  let facts ← IO.FS.readFile (base ++ ".facts")
  let code ← IO.FS.readFile (base ++ ".hex")
  let plan ← IO.FS.readFile (base ++ ".plan")
  let low ← if ← System.FilePath.pathExists (base ++ ".low") then IO.FS.readFile (base ++ ".low") else pure ""
  let lines := plan.splitOn "\n"
  let lo := (nats (lines.headD "")).headD 0
  let (_,after) ← IO.ofExcept (parsePlan k.c.modulus (if low.isEmpty then lines else lines.drop 1))
  let fns ← IO.ofExcept (parseFns k.c.modulus after)
  let mut links := []
  let mut remotes : List GenArr.Remote := []
  let mut pins := "class Pins (chain : Chain) : Prop where\n"
  let mut names := ""
  for m in modules do
    let file := s!"out/sat_{m.index}"
    let sat ← IO.FS.readFile (file ++ ".hex")
    let satPlan ← IO.FS.readFile (file ++ ".plan")
    let text ← IO.ofExcept (if low.isEmpty then satText k source kernel ir facts sat satPlan m
      else arraySat given source kernel facts low sat satPlan lo m)
    GenArr.writeModules m.ns text limit
    names := names ++ (← IO.FS.readFile (m.ns ++ ".modules"))
    pins := pins ++ s!"  pin{m.index} : chain.codeAt {m.addr} = {m.ns}.code\n"
    for (f,_,stub) in m.routes do
      let some pc := stub | continue
      let some fn := fns.find? (·.number == f) | throw (IO.userError "missing remote frame")
      if !low.isEmpty then
        remotes := ⟨f,m.index,m.addr,pc⟩::remotes
        continue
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
  let target : Target := ⟨kernel,source::"Adder.Satellite"::modules.map ModulePlan.ns,"Artifact"⟩
  let main ← IO.ofExcept (if low.isEmpty then
    structured k.c.modulus k target code ir facts plan none "" links (pins ++ "\n")
    else GenArr.structured given { target with imports := "Adder.SatelliteArray" :: target.imports } code facts plan low "" true false [] remotes (pins ++ "\n"))
  GenArr.writeModules "Artifact" main limit
  IO.FS.writeFile "Artifact.modules" (names ++ (← IO.FS.readFile "Artifact.modules"))

end Adder.Kernel.Gen
