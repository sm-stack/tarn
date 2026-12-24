/- Emit a checked straight-line continuation for the stack and memory
   operations between shared array transfers. All addresses are EVM
   expressions. The caller must establish alignment and room for each
   call, and prove the resulting permutation at the loop header. -/
import Tarn.Gen.Gen
import Tarn.Proof.Reserve

namespace Tarn.Kernel.WordCopy
theorem sizedBack {cd : Call} {c : Ctx} {g : List Node} {Q : Machine → Prop}
    (hc : CtxOk g c) (hq : Back cd c.code Q) {p entry : Nat}
    (ok : sharedCopy c p entry = true) (bytes n src dst : Nat) (s : List Nat) (m : Memory)
    (aligned : bytes = 32*n) (hs : src + bytes < W) (hd : dst + bytes < W)
    (k : Q ⟨p+8,dst::s,move n src dst m⟩) :
    Q ⟨p,bytes::src::dst::s,m⟩ := by
  subst bytes
  exact sharedBack hc hq ok n src dst s m hs hd k

theorem sizedBulk {cd : Call} {c : Ctx} {g : List Node} {Q : Machine → Prop}
    (hc : CtxOk g c) (hq : Back cd c.code Q) {p : Nat}
    (ok : Snapshot.bulkCheck c p = true) (bytes n src dst : Nat) (s : List Nat) (m : Memory)
    (aligned : bytes = 32*n)
    (k : Q ⟨p+3,dst::s,bulk n src dst m⟩) :
    Q ⟨p,bytes::src::dst::s,m⟩ := by
  subst bytes
  exact Snapshot.bulkBack hc hq ok n src dst s m k
end Tarn.Kernel.WordCopy

namespace Tarn.Kernel.GenArr
open Tarn.Kernel.Gen

private def stackText (xs : List String) := "(" ++ String.intercalate "::" (xs ++ ["s"]) ++ ")"

/-- Decode only at known instruction boundaries. Calls are detected by
    the checked shared routine, including both destinations. -/
def edgeProof (ns codeHex : String) (start stop depth : Nat) : Except String String := do
  let bytes := fromHex codeHex
  let (table,limit) := tableOf bytes
  let c : Ctx := ⟨.nil,0,table,limit,bytes,[]⟩
  unless start < stop && stop ≤ limit do throw "invalid back edge"
  let args := (List.range depth).map fun i => s!"x{i}"
  let mut stack := args
  let mut mem := "m"
  let mut pc := start
  let mut defs := ""
  let mut intros := #[]
  let mut hypotheses := ""
  let mut checks := ""
  let mut needs := ""
  let mut proof := ""
  let mut mutants := ""
  let mut sizes := #[]
  let mut first := start
  let mut before := stack
  let mut old := mem
  let mut ops := #[]
  let mut block := ""
  for _ in [start:stop+1] do
    let call := do
      let (.push ret,3) ← c.instr pc | none
      guard (ret == pc+7)
      let (.push entry,3) ← c.instr (pc+3) | none
      guard (WordCopy.sharedCopy c pc entry)
      pure entry
    let reserveEnd := Rom.trace c WordCopy.reserveCode pc
    let atomic := Snapshot.bulkCheck c pc
    if atomic || call.isSome || reserveEnd.isSome || pc == stop then
      unless ops.isEmpty do
        let instructions := list ops.toList
        checks := checks ++ s!"def ops{first} : List Instr := {instructions}\n" ++
          s!"theorem trace{first} : Rom.trace ctx ops{first} {first} = some {pc} := by decide +kernel\n"
        proof := proof ++ s!"  have part{first} : Rom.Block cd code ops{first} {stackText before} {old} {stackText stack} {mem} :=\n" ++
          block ++ "    .nil\n" ++ s!"  refine part{first}.back checked hq trace{first} ?_\n"
      if pc == stop then break
      if let some next := reserveEnd then
        let len :: dst :: rest := stack | throw "short staging stack"
        let new := s!"m{pc}"
        defs := defs ++ s!"    let {new} := reserve code {mem} {dst} {len}\n"
        intros := intros.push new
        needs := needs ++ s!"    {dst} + 32*({len}+1) < W →\n"
        checks := checks ++ s!"theorem open{pc} : Rom.trace ctx reserveCode {pc} = some {next} := by decide +kernel\n"
        hypotheses := hypotheses ++ s!"  intro room{pc}\n"
        proof := proof ++
          s!"  refine (reserveBlock code {mem} {stackText rest} {dst} {len} room{pc}).back checked hq open{pc} ?_\n"
        mutants := mutants ++ s!"example : Rom.trace (bad {pc}) reserveCode {pc} = none := by decide +kernel\n"
        mem := new
        stack := s!"({dst}+32)"::rest
        pc := next
        before := stack
        old := mem
        first := pc
        ops := #[]
        block := ""
        continue
      let len :: src :: dst :: rest := stack | throw "short transfer stack"
      let n := s!"n{pc}"
      sizes := sizes.push n
      let new := s!"m{pc}"
      intros := intros.push new
      if atomic then
        defs := defs ++ s!"    let {new} := bulk {n} {src} {dst} {mem}\n"
        needs := needs ++ s!"    {len} = 32*{n} →\n"
        checks := checks ++ s!"theorem copy{pc} : Snapshot.bulkCheck ctx {pc} = true := by decide +kernel\n"
        hypotheses := hypotheses ++ s!"  intro align{pc}\n"
        proof := proof ++ s!"  refine sizedBulk checked hq copy{pc} {len} {n} {src} {dst} {stackText rest} {mem} align{pc} ?_\n"
        mutants := mutants ++ s!"example : Snapshot.bulkCheck (bad {pc+2}) {pc} = false := by decide +kernel\n"
      else
        let some entry := call | throw "missing routine"
        defs := defs ++ s!"    let {new} := move {n} {src} {dst} {mem}\n"
        needs := needs ++ s!"    {len} = 32*{n} → {src} + {len} < W → {dst} + {len} < W →\n"
        checks := checks ++ s!"theorem copy{pc} : sharedCopy ctx {pc} {entry} = true := by decide +kernel\n"
        hypotheses := hypotheses ++ s!"  intro align{pc} hs{pc} hd{pc}\n"
        proof := proof ++
          s!"  refine sizedBack checked hq copy{pc} {len} {n} {src} {dst} {stackText rest} {mem} align{pc} hs{pc} hd{pc} ?_\n"
      mem := new
      stack := dst::rest
      pc := pc + (if atomic then 3 else 8)
      before := stack
      old := mem
      first := pc
      ops := #[]
      block := ""
      continue
    let some (op,d) := c.instr pc | throw (atSite "no instruction" (pc := pc))
    let v := s!"v{pc}"
    let mut rhs := ""
    match op, stack with
    | .push k, _ => stack := toString k :: stack
    | .dup j, _ =>
      let some x := stack[j-1]? | throw (atSite "short DUP" (pc := pc))
      stack := x :: stack
    | .swap j, x :: _ =>
      let some y := stack[j]? | throw (atSite "short SWAP" (pc := pc))
      stack := (stack.set j x).set 0 y
    | .pop, _ :: xs => stack := xs
    | .gt, a :: b :: xs => rhs := s!"if {b} < {a} then 1 else 0"; stack := v::xs
    | .lt, a :: b :: xs => rhs := s!"if {a} < {b} then 1 else 0"; stack := v::xs
    | .add, a :: b :: xs => rhs := s!"({a}+{b})%W"; stack := v::xs
    | .sub, a :: b :: xs => rhs := s!"({a}+W-{b})%W"; stack := v::xs
    | .mul, a :: b :: xs => rhs := s!"({a}*{b})%W"; stack := v::xs
    | .shl, a :: b :: xs => rhs := s!"if {a} < 256 then ({b}*2^{a})%W else 0"; stack := v::xs
    | .not, a :: xs => rhs := s!"W-1-{a}"; stack := v::xs
    | .mload, a :: xs => rhs := s!"loadWord {mem} {a}"; stack := v::xs
    | .mstore, a :: b :: xs => rhs := s!"storeWord {mem} {a} {b}"; mem := v; stack := xs
    | .jumpdest, _ => pure ()
    | _, _ => throw (atSite "unsupported shuffle or stack underflow" (pc := pc))
    if !rhs.isEmpty then
      defs := defs ++ s!"    let {v} := {rhs}\n"
      intros := intros.push v
    block := block ++ s!"    .cons (t := {stackText stack}) (n := {mem}) (fun _ _ => rfl) <|\n"
    ops := ops.push (instr op)
    mutants := mutants ++ s!"example : Rom.trace (bad {pc}) ops{first} {first} = none := by decide +kernel\n"
    pc := pc + d
  unless pc == stop do throw "incomplete transfer span"
  let params := String.intercalate " " (args ++ sizes.toList)
  let binders := if params.isEmpty then "" else s!" ({params} : Nat)"
  return s!"import {ns}\nimport Tarn.Gen.GenHandoff\nopen Tarn Tarn.Kernel Tarn.Kernel.WordCopy {ns}\n" ++
    s!"namespace Edge{start}\nset_option Elab.async false\nset_option maxRecDepth 16384\nset_option maxHeartbeats 2000000\n" ++
    checks ++ s!"theorem back (cd : Call) (Q : Machine → Prop) (hq : Back cd code Q) (m : Memory) (s : List Nat){binders} :\n" ++
    defs ++ needs ++ s!"    Q ⟨{stop},{stackText stack},{mem}⟩ → Q ⟨{start},{stackText args},m⟩ := by\n" ++
    (if intros.isEmpty then "" else "  intro " ++ String.intercalate " " intros.toList ++ "\n") ++ hypotheses ++ "  intro cont\n" ++ proof ++
    "  exact cont\n#print axioms back\nprivate def bad (pc : Nat) : Ctx := {ctx with table := Gen.set 64 ctx.table pc (.revert,1)}\n" ++
    mutants ++ s!"end Edge{start}\n"
end Tarn.Kernel.GenArr
