/- Untrusted writer for split artifacts. A module may only import
   downstream endpoint proofs. Every remote call preserves the chain. -/
import Tarn.Gen.GenArr
import Tarn.Proof.SatelliteArray

namespace Tarn.Kernel.Gen

structure ModulePlan where
  index : Nat
  addr : Nat
  -- Body, dispatcher target, Main stub and (satellite index, stub PC).
  routes : List (Nat × Nat × Option Nat × List (Nat × Nat))

def ModulePlan.ns (m : ModulePlan) := s!"ArtifactSat{m.index}"

structure Links where
  imports : List String
  pins : String
  scalar : List (Nat × Region × String)
  arrays : List GenArr.Remote

def Links.bind (links : Links) : String :=
  if links.pins.isEmpty then "" else " [Pins cd.chain]"

-- Routes are ordered from callers to callees. Follow only the sites
-- reachable from this satellite, including the pins its callees require.
private def downstream (modules : List ModulePlan) (caller : Nat) : List ModulePlan := Id.run do
  let mut reachable := [caller]
  let mut result := []
  for m in modules do
    if m.index > caller && m.routes.any (fun r => r.2.2.2.any (fun site => reachable.contains site.1)) then
      reachable := m.index :: reachable
      result := m :: result
  return result.reverse

def moduleLinks (down : List ModulePlan) (caller : Option Nat) (fns : List FnPlan)
    (arrays : Bool) : Except String Links := do
  let mut links := []
  let mut remotes : List GenArr.Remote := []
  let mut pins := if down.isEmpty then "" else "class Pins (chain : Chain) : Prop where\n"
  for m in down do
    pins := pins ++ s!"  pin{m.index} : chain.codeAt {m.addr} = {m.ns}.code\n"
    let later := downstream down m.index
    for (f,_,main,sites) in m.routes do
      let some pc := (match caller with | none => main | some i => sites.lookup i) | continue
      let some fn := fns.find? (·.number == f) | throw (atSite "missing remote frame" (unit := some (f + 1)))
      -- Supply the downstream class explicitly, transporting only along
      -- the equality established by the call rule for satelliteInput.
      let fields := String.intercalate ", " (later.map fun n => s!"Pins.pin{n.index} (chain := cd.chain)")
      let route := if later.isEmpty then s!"(fun input _ => {m.ns}.route{f} input)"
        else s!"(fun input ch => @{m.ns}.route{f} input (by rw [ch]; exact ⟨{fields}⟩))"
      if arrays then
        remotes := ⟨f,m.index,m.addr,pc,route⟩::remotes
        continue
      let o := 4096
      let ok := pc+8
      let t := ok+1+5*fn.results
      let region := Dense.scratch o fn.args fn.results
      let link := s!"theorem fnAt{f} : bodyAt lowBodies {f} = some (.plain lowBody{f} lowNext{f}) := rfl\n\n" ++
        s!"noncomputable def region{f} : Region := {regionText region}\n\nnoncomputable def span{f} : Span := []\n\nnoncomputable def exit{f} : List Seg := []\n\n" ++
        s!"theorem fncode{f} (cd : Call) : FnCode μ cd ctx.code (loopsBelow μ cd lowBodies {f}) lowBody{f} lowNext{f} {fn.args} {fn.entry} {list (fn.ins.map toString)} {list (fn.outs.map toString)} region{f} span{f} 0 1 exit{f} :=\n" ++
        s!"  Dense.stub (o := {o}) (addr := {m.addr}) (code := {m.ns}.code) (id := {f}) {stubPCs pc} (t := {t}) ctx_ok\n" ++
        s!"    (Dense.certified {m.ns}.nonempty (by decide +kernel) (by decide +kernel)) (Pins.pin{m.index} (chain := cd.chain)) (by decide +kernel) (by decide +kernel) {route}\n   " ++
        String.join (List.replicate 7 " (by decide +kernel)") ++ "\n\n"
      links := (f,region,link)::links
  return ⟨down.map ModulePlan.ns, if down.isEmpty then "" else pins ++ "\n", links, remotes⟩

def dispatch (m : ModulePlan) (links : Links) (fns : List FnPlan) (base : String)
    (endpoint : FnPlan → Nat → Except String (String × String)) : Except String String := do
  let mut out := base
  let mut value := ""
  let mut proof := ""
  let mut cases := ""
  for ((f,target,_,_),i) in m.routes.zip (List.range m.routes.length) do
    let some fn := fns.find? (·.number == f) | throw (atSite "missing satellite frame" (unit := some (f + 1)))
    let (res,hit) ← endpoint fn target
    let pc := i*10
    value := value ++ s!"if {f} = cd 0 then .returns ({res} cd) else\n  "
    proof := proof ++ s!"Dense.branch (id := {f}) (pc := {pc}) (target := {target}) (j := {pc+9}) (d := 1) ctx_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) ({hit}) <|\n  "
    cases := cases ++ s!"theorem route{f} (cd : Call){links.bind} (h : cd 0 = {f}) : Dense.At cd code 0 (.returns ({res} cd)) := by\n" ++
      s!"  have run := runs cd\n  have good := (checked cd).2\n  simp [entry,answer,h] at run good\n  exact ⟨run,good⟩\n\n"
  let endPc := m.routes.length*10
  out := out ++ s!"def answer (cd : Call) : Outcome :=\n  {value}.reverts []\n\n" ++
    s!"theorem checked (cd : Call){links.bind} : Dense.At cd code 0 (answer cd) :=\n  {proof}Dense.fallback (pc := {endPc}) (j := {endPc+2}) (d := 1) ctx_ok (by decide +kernel) (by decide +kernel)\n\n" ++
    "def entry (cd : Call) : May (List Nat) := match answer cd with\n  | .returns ws => .ok ws\n  | .raw _ => .error []\n  | .reverts bs => .error bs\n\n" ++
    s!"theorem runs (cd : Call){links.bind} : Runs cd code (Outcome.of (entry cd)) := by\n  obtain ⟨h,good⟩ := checked cd\n  unfold entry\n  cases he : answer cd <;> rw [he] at h good <;> first | exact h | exact False.elim good\n\n" ++
    s!"/-- info: '{m.ns}.runs' depends on axioms: [propext, Quot.sound] -/\n#guard_msgs in\n#print axioms runs\n\n" ++ cases
  return out ++ s!"end\nend {m.ns}\n"

-- Endpoint semantics use loopsBelow, hence only the body prefix through
-- the last local frame. Main checks the link to the actual source kernel.
private def bodyPrefix (fns : List FnPlan) : Nat :=
  fns.foldl (fun n fn => max n (fn.number + 1)) 0

private def satModulus (μ : Nat) :=
  modulusDef μ ++ "instance : Modulus μ := ⟨by decide, by decide⟩\n\n"

def satText (k : Src) (kernel ir facts code plan : String) (m : ModulePlan) (links : Links) :
    Except String String := do
  let μ := k.c.modulus
  let l ← lowered μ k (fromHex code) ir facts
  let fns ← parseFns μ (plan.splitOn "\n")
  let reading : Reading := { sem := l.sem, goal := "", kernel := ⟨l.nodes,l.outs,l.bodies,l.reqs,μ⟩, bodies := "lowBodies", fns := fns }
  let job : GenM String := do
    let mut out := ""
    for fn in fns do
      match links.scalar.lookup fn.number with
      | none => out := out ++ (← functionText μ l.bodies l.low reading fn)
      | some (region,text) =>
        modify fun w => {w with regions := (fn.number,region,[]) :: w.regions}
        out := out ++ text
    return out
  let (sections,_) ← job.whole
  let localGraph := { l with nodes := [], bodies := l.bodies.take (bodyPrefix fns), low := { l.low with graph := .nil, nodes := 0, outs := [] } }
  let out := header ⟨kernel,["Tarn.Proof.Satellite","Tarn.Plain"] ++ links.imports,m.ns⟩ [] ++
    satModulus μ ++ lowerDefs localGraph code ++
    "theorem nonempty : code.isEmpty = false := by\n  rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, code, bytesOf_length]\n  decide +kernel\n\n" ++ links.pins ++
    sections.replace "(cd : Call)" ("(cd : Call)" ++ links.bind)
  dispatch m links fns out fun fn target => do
    let f := fn.number
    let res := s!"Dense.result μ lowBodies {f} lowBody{f} lowNext{f} {fn.args}"
    let some j := Rom.trace l.low (Dense.enter fn.args (target+8+4*fn.args) fn.entry) target
      | throw (atSite "bad dense wrapper of the frame" (unit := some (f + 1)))
    let r := j+1
    let some t := Rom.trace l.low (Dense.leave fn.results) r | throw (atSite "bad return wrapper" (unit := some (f + 1)))
    let hit := s!"Dense.frame (pc := {target}) (r := {r}) (j := {j}) (t := {t}) (d := 1) (u := 1) ctx_ok (fncode{f} cd)" ++ String.join (List.replicate 7 " (by decide +kernel)")
    return (res,hit)

-- Keep large satellite continuations under the same elaboration
-- discipline as Main, including calls into downstream satellites.
private def endpointProof (f : Nat) (bind target term result : String) : String :=
  let proof := (term.replace GenArr.qT s!"(Dense.endpointBack cd ctx.code ({result}))").replace "tarn_turn% " "tarn_step% "
  let decl := s!"theorem hit{f} (cd : Call){bind} : {target} :=\n  "
  if proof.utf8ByteSize ≤ 32768 then decl ++ proof ++ "\n\n"
  else
    let (helpers,call) := GenArr.chunkProof s!"hit{f}" s!"∀ (cd : Call){bind}, {target}" proof
    helpers ++ decl ++ call ++ " cd\n\n"

def arraySat (compiled : Kernel.Compiled) (kernel facts low code plan : String) (lo : Nat)
    (m : ModulePlan) (links : Links) : Except String String := do
  let (j,_) ← GenArr.jobOf compiled code facts (s!"REGIONS {lo}\nEND 0 :\n" ++ plan) low
  -- Discharge postponed obligations at each step, as in the split Main
  -- proof. Otherwise each enclosing continuation revisits the whole tail.
  let j := { j with share := true, satellite := true, remotes := links.arrays }
  let job : GenM String := do
    let mut out := ""
    for (f,target,_,_) in m.routes do
      let some fn := j.fns.find? (·.number == f) | throw (atSite "missing satellite body" (unit := some (f + 1)))
      let (v,B) ← GenArr.lift (j.inside f)
      if let [y] := B.anext then
        let some a := B.nodes.findIdx? (· == .avar 0) | throw (atSite "missing input array" (unit := some (f + 1)))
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
        let wrapper :=
          s!"Dense.arrayFrame (a := {a}) (lo := {lo}) (r := {r}) (e := {fn.entry}) (j := {r-1}) {v.ok}" ++
          String.join (List.replicate 5 " (by decide +kernel)") ++ s!" fun _ (h : AState μ cd _ _ _ {name} _) =>\n  {term}"
        out := out ++ endpointProof f links.bind s!"Dense.At cd code {target} (.returns ({result}))" wrapper result
        continue
      let k := fn.args-1
      let ts ← (List.range k).mapM fun i => do
        let some x := B.nodes.findIdx? (· == .wvar i) | throw (atSite s!"unused argument {i} in the satellite" (unit := some (f + 1)))
        pure (Tag.is x)
      let r := target+11+4*k
      let first : CState := ⟨fn.entry,.lit r :: (ts ++ [.lit lo]),[Slice.reserve]⟩
      let name ← addState first
      let ret := fun (_ : GenArr.View) (_ : GenArr.Facts) (s : CState) (n h : String) => do
        let some t := Rom.trace v.c (Dense.leave fn.results) s.pc | throw "invalid satellite return"
        pure s!"Dense.finishArr (E := WordCopy.layoutOf {h}) (s := {n}) (t := {t}) {v.ok} (by decide +kernel) (by decide +kernel) (by decide +kernel) {h}"
      let term ← GenArr.follow j v [] {ret := some ret} fn.plan first name "h"
      let result := s!"Dense.result μ lowBodies {f} lowBody{f} lowB{f}.next {k} cd"
      let wrapper :=
        s!"Dense.frameArr (ts := {list (ts.map tag)}) (lo := {lo}) (r := {r}) (e := {fn.entry}) (j := {r-1}) {v.ok} " ++
        String.join (List.replicate 4 " (by decide +kernel)") ++ s!" fun _ (h : AState μ cd _ _ _ {name} _) =>\n  {term}"
      out := out ++ endpointProof f links.bind s!"Dense.At cd code {target} (.returns ({result}))" wrapper result
    return out
  let (hits,w) ← job.run {}
  let imports := if w.checks.contains "PureCall." then ["Tarn.Proof.Precompile"] else []
  let imports := if hits.contains "GenArr." then "Tarn.Gen.GenArr" :: imports else imports
  let imports := if w.checks.contains "Select.run" then "Tarn.Proof.Select" :: imports else imports
  let localGraph := { j.k with nodes := [], outs := [], requires := [], bodies := j.k.bodies.take (bodyPrefix j.fns) }
  let out := header ⟨kernel,["Tarn.Proof.SatelliteArray","Tarn.Proof.StepProof"] ++ links.imports,m.ns⟩ imports ++
    satModulus j.μ ++ (← GenArr.defs { j with k := localGraph } code true) ++
    "theorem nonempty : code.isEmpty = false := by\n  rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, code, bytesOf_length]\n  decide +kernel\n\n" ++ links.pins ++ w.defs ++ w.checks ++
    (hits.replace "(by decide +kernel)" "(tarn_step% (by decide +kernel))")
  dispatch m links j.fns out fun fn _ => do
    let f := fn.number
    let (_,B) ← j.inside f
    if let [y] := B.anext then
      return (s!"Dense.mapped μ lowBodies {f} lowBody{f} {y}", s!"hit{f} cd")
    return (s!"Dense.result μ lowBodies {f} lowBody{f} lowB{f}.next {fn.args-1}", s!"hit{f} cd")

private def checkLayout {α : Type} (rule : String) (result : Except String α) : IO α :=
  IO.ofExcept (result.mapError (trialError "CheckLayout" rule ·))

def bundle (compiled : Kernel.Compiled) (kernel base : String) (modules : List ModulePlan) (limit : Nat) (source : String := "Export")
    (checkOnly : Bool := false) : IO Unit := do
  let k := Src.ofRead compiled
  let ir ← IO.FS.readFile (base ++ ".ir")
  let facts ← IO.FS.readFile (base ++ ".facts")
  let code ← IO.FS.readFile (base ++ ".hex")
  let plan ← IO.FS.readFile (base ++ ".plan")
  let low ← if ← System.FilePath.pathExists (base ++ ".low") then IO.FS.readFile (base ++ ".low") else pure ""
  let lines := plan.splitOn "\n"
  let lo := (nats (lines.headD "")).headD 0
  let (_,after) ← checkLayout "parsePlan" (parsePlan k.c.modulus (if low.isEmpty then lines else lines.drop 1))
  let fns ← checkLayout "parseFns" (parseFns k.c.modulus after)
  let witness ← if !low.isEmpty && (← System.FilePath.pathExists (base ++ ".rewrite")) then
    IO.FS.readFile (base ++ ".rewrite") else pure ""
  let rw? ← checkLayout "arrayRewrite" (GenArr.arrayRewrite compiled kernel witness)
  let loweredSource := (rw?.map (·.kernel)).getD compiled
  let mut names := ""
  for m in modules.reverse do
    let file := ((System.FilePath.mk base).parent.getD "." / s!"sat_{m.index}").toString
    let sat ← IO.FS.readFile (file ++ ".hex")
    let satPlan ← IO.FS.readFile (file ++ ".plan")
    let localFns ← checkLayout "satellite.parseFns" (parseFns k.c.modulus (satPlan.splitOn "\n"))
    let links ← checkLayout "satellite.links" (moduleLinks (downstream modules m.index) (some m.index) localFns !low.isEmpty)
    let text ← checkLayout "satellite" (if low.isEmpty then satText k kernel ir facts sat satPlan m links
      else arraySat loweredSource kernel facts low sat satPlan lo m links)
    unless checkOnly do
      GenArr.writeModules m.ns text limit
      names := names ++ (← IO.FS.readFile (m.ns ++ ".modules"))
  let links ← checkLayout "links" (moduleLinks modules none fns !low.isEmpty)
  let target : Target := ⟨kernel,source::"Tarn.Proof.Satellite"::modules.map ModulePlan.ns,"Artifact"⟩
  let main ← checkLayout "main" (if low.isEmpty then
    structured k.c.modulus k target code ir facts plan none "" links.scalar links.pins
    else GenArr.structured compiled { target with imports := "Tarn.Proof.SatelliteArray" :: target.imports } code facts plan low witness true false [] links.arrays links.pins)
  if checkOnly then return
  GenArr.writeModules "Artifact" main limit names

end Tarn.Kernel.Gen
