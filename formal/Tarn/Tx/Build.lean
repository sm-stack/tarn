/- Internal graph builder for synthetic checker fixtures. Word references survive every effect.
   Use the same graph printer as the imperative reader. -/
import Tarn.Tx.Countdown
import Tarn.Tx.Generate
import Tarn.Tx.NodeText

namespace Tarn.Tx.DAG

structure Builder where
  nodes : Array Kernel.Node := #[]
  lines : Array String := #[]
  prev : Option Nat := none
  body : Flow → Flow := id

abbrev Build := StateM Builder

def node (n : Kernel.Node) : Build Nat := do
  let b ← get
  let .ok line := exportKernelNode n | panic! "unsupported graph node"
  set {b with nodes := b.nodes.push n, lines := b.lines.push line}
  return b.nodes.size

def effect (op : String) (args : List Nat) (f : Nat → Flow → Flow) : Build Nat := do
  let b ← get
  let i := b.nodes.size
  let line := " ".intercalate (["effect",op,(b.prev.map toString).getD "-"] ++ args.map toString)
  set (⟨b.nodes.push (.wvar i), b.lines.push line, some i, b.body ∘ f i⟩ : Builder)
  return i

def read (q : Read) : Build Nat :=
  let op := match q with
    | .slot _ => "SLoad" | .temp _ => "TLoad" | .blockhash _ => "BlockHash"
    | .blobhash _ => "BlobHash"
    | .caller => "Caller" | .address => "Address" | .origin => "Origin"
    | .gasprice => "GasPrice" | .coinbase => "Coinbase" | .timestamp => "Timestamp"
    | .number => "Number" | .prevrandao => "PrevRandao" | .gaslimit => "GasLimit"
    | .chainid => "ChainId" | .selfbalance => "SelfBalance" | .basefee => "BaseFee"
    | .blobbasefee => "BlobBaseFee" | .retSize => "ReturnDataSize"
    | .data xs _ => dataName xs
    | .padded i => s!"CodeWord({i})"
  effect op q.args (.read q ·)

def write (key val : Nat) (temp := false) : Build Unit :=
  discard <| effect (if temp then "TStore" else "SStore") [key,val] fun _ => .write temp key val

def log (data : Nat) (topics : List Nat) : Build Unit :=
  discard <| effect "Log" (data :: topics) fun _ => .log [data] topics

/-- A CALL with words as input. The result is its status. -/
def call (to value gas : Nat) (words : List Nat) : Build Nat :=
  effect "Call(Words)" (to::value::gas::words) (.ask (.call to value gas) (.words words) ·)

-- A control token orders the continuation after either arm. The token
-- has no user value. Values live across the fork keep their graph IDs.
def branch (cond : Nat) (yes no : Build Unit) : Build Unit := do
  let token ← node (.num 0)
  let before ← get
  let arm (f : Build Unit) : Build (Nat × Flow) := do
    modify fun b => {b with prev := before.prev, body := id}
    f
    let i ← effect "Finish" [token] (fun _ => id)
    return (i,(← get).body .pass)
  let (a,y) ← arm yes
  let (b,n) ← arm no
  let j ← node (.ite cond a b)
  modify fun s => {s with prev := some j, body := before.body ∘ Flow.branch cond y n}

def entry (program : Build (List Nat)) (buffer : Option Bool := none) : Entry :=
  let (xs,b) := program.run {}
  ⟨b.nodes.toList,b.body (match buffer with | none => .finish xs | some dyn => .buffer dyn xs)⟩

def loopEntry (turn : Build Unit) (after : Build (List Nat)) (buffer : Option Bool := none) : Loop :=
  let (_,b) := turn.run {}
  let (xs,t) := after.run {b with body := id}
  ⟨b.body .pass,⟨t.nodes.toList,t.body (match buffer with
    | none => .finish xs | some dyn => .buffer dyn xs)⟩⟩

def exportText (program : Build (List Nat)) : String :=
  let (outs,b) := (do
    let xs ← program
    xs.mapM fun x => effect "Finish" [x] (fun _ => id) : Build (List Nat)).run {}
  "\n".intercalate b.lines.toList ++ "\nO " ++ " ".intercalate (outs.map toString) ++ "\n"

def generate (name : String) (a : Entry) (graph ir facts hex : String) : Except String String := do
  let code := Kernel.OrderedText.fromHex hex
  let w ← propose a.nodes graph ir facts
  let d ← discover a w code (layout []) none a.body ⟨0,[],[]⟩ none
  unless accepts a w (layout d.spans d.joins) code do throw "invalid Tx certificate"
  return render name code hex w d

-- Insert the counter around a stack-balanced prefix of a single lowered
-- graph. The kernel checks all PCs, control instructions and both spans.
def generateLoop (name : String) (a : Loop) (graph ir facts hex : String) : Except String (String × String) := do
  let raw := Kernel.OrderedText.fromHex hex
  let w ← propose a.after.nodes graph ir facts
  let probe ← discover a.after w raw (layout []) none a.turn (cut 0 [.kept 0]) (some (cut 0 []))
  let some j := probe.exit | throw "no loop edge"
  let b := 9+j.pc
  let endPc := b+7
  unless endPc < 65536 do throw "loop destination exceeds PUSH2"
  let code := [0x5f,0x35,0x5b,0x80,0x15,0x61,endPc/256,endPc%256,0x57] ++ raw.take j.pc ++
    [0x60,1,0x90,3,0x60,2,0x56,0x5b,0x50] ++ raw.drop j.pc
  let x ← discover a.after w code (layout []) none a.turn (cut 9 [.kept 0]) (some (cut b []))
  let y ← discover a.after w code (layout []) none a.after.body (cut (b+9) []) none
  let d : Discovery := {spans := x.spans ++ y.spans,joins := x.joins ++ y.joins}
  unless a.accepts w (layout d.spans d.joins) code b do throw "invalid loop certificate"
  let bytes := String.join (code.map fun n =>
    (if n < 16 then "0" else "") ++ String.ofList (Nat.toDigits 16 n))
  return (render name code bytes w d b,bytes)

structure Fixture where
  name : String
  program : Build (List Nat)
  buffer : Option Bool := none
  turn : Option (Build Unit) := none

def emitFixtures (cases : List Fixture) (args : List String) : IO Unit := do
  let mut out := "import Tarn.Tx.Build\nopen Tarn.Tx.DAG\n"
  let mut manifest := ""
  for f in cases do
    let path := "../out/" ++ f.name
    if args == ["graph"] then
      let graph := exportText (f.turn.getD (pure ()) *> f.program)
      IO.FS.writeFile (path ++ ".graph") (graph ++ if f.buffer == some true then "DYNAMIC_RETURN\n" else "")
      manifest := manifest ++ f.name ++ (if f.buffer == some false then " 1" else " 0") ++ "\n"
    else
      let rew := path ++ ".rewrite"
      let graph ← IO.FS.readFile (if ← System.FilePath.pathExists rew then rew else path ++ ".graph")
      let facts ← IO.FS.readFile (path ++ ".facts")
      let ir ← IO.FS.readFile (path ++ ".ir")
      let hex := (← IO.FS.readFile (path ++ ".hex")).trimAscii.toString
      match f.turn with
      | some turn =>
        match generateLoop f.name (loopEntry turn f.program f.buffer) graph ir facts hex with
        | .ok (text,bytes) =>
          out := out ++ text
          IO.FS.writeFile (path ++ ".runtime.hex") bytes
        | .error msg => throw (IO.userError s!"{f.name}: {msg}")
      | none =>
        match generate f.name (entry f.program f.buffer) graph ir facts hex with
        | .ok text => out := out ++ text
        | .error msg => throw (IO.userError s!"{f.name}: {msg}")
  if args == ["graph"] then IO.FS.writeFile "../out/entries" manifest
  else IO.FS.writeFile "Kernels.lean" out

end Tarn.Tx.DAG
