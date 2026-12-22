/- Extend Tarn's graph exporter with ordered edges. Scalar expressions
   compile through ecomp and exportKernelNode, including Cnd.word and hash2. -/
import Tarn.Tx.Flow
import Tarn.Surface.DoArr
import Tarn.Surface.Checked
import Tarn.Surface.Export

namespace Tarn.Tx.DAG

private structure Emission where
  nodes : Array Kernel.Node := #[]
  lines : Array String := #[]
  last : Option Nat := none

private abbrev Emit := StateT Emission (Except String)

private def appendLine (n : Kernel.Node) (line : String) : Emit Nat := do
  let i := (← get).lines.size
  modify fun g => { g with nodes := g.nodes.push n, lines := g.lines.push line }
  return i

private def scalar (ctx : Trie Nat) (x : E) : Emit Nat := do
  let r := ecomp x ctx 0 (← get).lines.size
  unless r.ok do throw "unsupported scalar in ordered Ap"
  for n in r.nodes do discard <| appendLine n (← liftM (exportKernelNode n))
  return r.at_

private def effect (op : String) (xs : List Nat) : Emit Nat := do
  let prev := (← get).last.map toString |>.getD "-"
  let i ← appendLine (.wvar (← get).nodes.size) (String.intercalate " " (["effect", op, prev] ++ xs.map toString))
  modify fun g => {g with last := some i}
  return i

-- Each test has its own straight-line prefix. Only a leaf has a return ABI.
inductive Arms where
  | leaf (body : Ap)
  | deploy (body : Ap)
  | sel (test : Ap) (yes no : Arms)

/-- The LOG data count that stands for a read of the code's own words. -/
def argCount := 8

private def codeRead (op : Effect) (xs : List E) : Option Nat :=
  match op,xs with
  | .log, [.num n,.num i] => if n == argCount then some i else none
  | _, _ => none

private abbrev Exit := Trie Nat → List Nat → Emit (Nat × Flow)

private def graph (done : Exit) (ctx : Trie Nat) : Ap → Emit (Nat × Flow)
  | .word i (.of x) rest => do
    let j ← scalar ctx x
    graph done (ctx.put (i+1) i j) rest
  | .word i (.effect op xs) rest => do
    if let some at_ := codeRead op xs then
      let j ← effect s!"CodeArg({at_})" []
      let (r,p) ← graph done (ctx.put (i+1) i j) rest
      return (r,.arg at_ j p)
    let (count, xs) ← match op,xs with
      | .log, .num n :: rest => pure (n,rest)
      | .log, _ => throw "missing LOG data length"
      | _, _ => pure (0,xs)
    let args ← xs.mapM (scalar ctx)
    let (name, f) : String × (Nat → Flow → Flow) ← match op, args with
      | .caller, [] => pure ("Caller", Flow.read .caller)
      | .address, [] => pure ("Address", Flow.read .address)
      | .sload, [k] => pure ("SLoad", Flow.read (.slot k))
      | .tload, [k] => pure ("TLoad", Flow.read (.temp k))
      | .sstore, [k,v] => pure ("SStore", fun _ => .write false k v)
      | .tstore, [k,v] => pure ("TStore", fun _ => .write true k v)
      | .origin, [] => pure ("Origin", Flow.read .origin)
      | .gasprice, [] => pure ("GasPrice", Flow.read .gasprice)
      | .blockhash, [i] => pure ("BlockHash", Flow.read (.blockhash i))
      | .coinbase, [] => pure ("Coinbase", Flow.read .coinbase)
      | .timestamp, [] => pure ("Timestamp", Flow.read .timestamp)
      | .number, [] => pure ("Number", Flow.read .number)
      | .prevrandao, [] => pure ("PrevRandao", Flow.read .prevrandao)
      | .gaslimit, [] => pure ("GasLimit", Flow.read .gaslimit)
      | .chainid, [] => pure ("ChainId", Flow.read .chainid)
      | .selfbalance, [] => pure ("SelfBalance", Flow.read .selfbalance)
      | .basefee, [] => pure ("BaseFee", Flow.read .basefee)
      | .blobbasefee, [] => pure ("BlobBaseFee", Flow.read .blobbasefee)
      | .log, ds =>
        if count ≤ ds.length && ds.length - count ≤ 4 then
          pure (if count == 1 then "Log" else s!"LogWords({count})",
            fun _ => .log (ds.take count) (ds.drop count))
        else throw "invalid LOG arity"
      | _, _ => throw "invalid Tx effect operands"
    let j ← effect name args
    let (r,p) ← graph done (ctx.put (i+1) i j) rest
    return (r,f j p)
  | .req rev c data [] rest => do
    let x ← scalar ctx (if rev then c.word else c.nword)
    unless data.isEmpty || data == Surface.panicPayload 0x11 do throw "unsupported Tx payload"
    discard <| effect (if data.isEmpty then "Check" else "Panic") [x]
    let (r,p) ← graph done ctx rest
    return (r,.require x data p)
  | .ret vals => do
    let xs ← vals.mapM fun
      | .w x => scalar ctx x
      | _ => throw "expected word results"
    done ctx xs
  | _ => throw "unsupported ordered Ap operation"

private def lowerArms (env : Trie Nat) : Arms → Emit (Nat × Flow)
  | .leaf body => graph (fun _ xs => do
      let id ← effect "Return" xs
      return (id,.finish xs)) env body
  | .deploy body => graph (fun _ xs => do
      let id ← effect "Deploy" xs
      return (id,.deploy xs)) env body
  | .sel preludeAp yes no => graph (fun ctx xs => do
      let [x] := xs | throw "expected a selector predicate"
      let prev := (← get).last
      let (a,y) ← lowerArms ctx yes
      modify fun g => {g with last := prev}
      let (b,n) ← lowerArms ctx no
      modify fun g => {g with last := prev}
      let id ← effect "Select" [x,a,b]
      return (id,.choose x (.method y) (if no matches .sel .. then n else .method n))) env preludeAp

def lowerMany (body : Arms) : Except String (Entry × Tarn.Graph) := do
  let ((out,p),g) ← (lowerArms .nil body).run {}
  return (⟨g.nodes.toList,p⟩,⟨P, [], g.lines.toList, [out], []⟩)

scoped instance : Exports Arms where
  graph body := return (← lowerMany body).2

end Tarn.Tx.DAG
