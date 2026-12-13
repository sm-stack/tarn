/-
Emit standalone checks of the three shared relocation routines in a
runtime. This is a local certificate, not a source or whole-program proof.
The three PCs are untrusted hints. The decoder checks every instruction
boundary through the end of the last routine against the original bytes.
-/
import Adder.Gen
import Adder.HeapCall

open Adder Adder.Kernel Adder.Kernel.Gen

def main (args : List String) : IO Unit := do
  let [input, output, cp, save, restore] := args
    | throw (IO.userError "usage: HeapCert.lean runtime.hex output.lean copyPC savePC restorePC")
  let (some cp, some save, some restore) := (cp.toNat?, save.toNat?, restore.toNat?)
    | throw (IO.userError "expected decimal PCs")
  let hex := (← IO.FS.readFile input).trimAscii.toString
  unless !hex.isEmpty && hex.length % 2 == 0 &&
      hex.toList.all (fun x => x.isDigit || ('a' ≤ x.toLower && x.toLower ≤ 'f')) do
    throw (IO.userError "expected raw hex bytes")
  let code := fromHex hex.toLower
  let limit := max (cp + 58) (max (save + 40) (restore + 69))
  let (table, stop) := tableOf code limit
  unless stop == limit do throw (IO.userError "bad instruction boundary or unsupported opcode")
  let mut file := "import Adder.Gen\nimport Adder.HeapCall\nopen Adder Adder.Kernel\nset_option maxRecDepth 65536\nset_option maxHeartbeats 8000000\nset_option Elab.async false\n"
  file := file ++ s!"def codeNat : Nat := 0x{hex}\n@[irreducible] def code := bytesOf {code.length} codeNat\n"
  file := file ++ s!"def tableT : Trie (Instr × Nat) :=\n  {trie (fun (i, len) => s!"{instr i}, {len}") table}\n"
  file := file ++ s!"abbrev ctx : Ctx := ⟨.nil, 0, tableT, {stop}, code, []⟩\n"
  file := file ++ tableProof code stop "tableT" "tableOk ctx.table ctx.stop ctx.code 0 0"
  file := file ++ "theorem checked : CtxOk [] ctx := ⟨by decide +kernel, table_ok⟩\n"
  file := file ++ s!"theorem copyOk : WordCopy.routine ctx {cp} = true := by decide +kernel\n"
  for (name, pc) in [("save",save), ("restore",restore)] do
    file := file ++ s!"theorem {name}Ok : WordCopy.{name}Ok ctx {pc} {cp} = true := by decide +kernel\n"
  file := file ++ s!"theorem saveCall (cd : Call) (Q : Machine → Prop) (hq : Back cd code Q) (ret floor : Nat)
    (hr : ctx.dest ret = true) (hrw : ret < W)
    (n src dst : Nat) (s : List Nat) (m : WordCopy.Memory)
    (low : 544 ≤ floor) (hs : floor ≤ src) (up : src + 32*(n+1) ≤ dst)
    (hd : dst + 32*(n+1) < W) (header : loadWord m src = n) (heap : loadWord m 0 = dst)
    (k : ∀ t, WordCopy.Transfer floor m t src dst n → loadWord t 0 = dst+32*(n+1) →
      (∀ i, 128 ≤ i → i < 448 → t i = m i) → Q ⟨ret,s,t⟩) :
    Q ⟨{save},ret::src::s,m⟩ :=
  WordCopy.save_call checked hq saveOk copyOk hr hrw n src dst s m low hs up hd header heap k

theorem restoreCall (cd : Call) (Q : Machine → Prop) (hq : Back cd code Q) (ret floor : Nat)
    (hr : ctx.dest ret = true) (hrw : ret < W)
    (n src dst slot : Nat) (s : List Nat) (m : WordCopy.Memory)
    (low : 544 ≤ slot) (space : slot+32 ≤ floor) (hd : floor ≤ dst)
    (down : dst ≤ src) (hs : src + 32*(n+1) < W) (header : loadWord m src = n)
    (fromPtr : loadWord m 320 = src) (toPtr : loadWord m 352 = dst)
    (k : ∀ t, WordCopy.Transfer floor m t src dst n → loadWord t 0 = dst+32*(n+1) →
      loadWord t 320 = src+32*(n+1) → loadWord t 352 = dst+32*(n+1) → loadWord t slot = dst →
      (∀ i, 544 ≤ i → i < floor → (i < slot ∨ slot+32 ≤ i) → t i = m i) → Q ⟨ret,s,t⟩) :
    Q ⟨{restore},ret::slot::s,m⟩ :=
  WordCopy.restore_call checked hq restoreOk copyOk hr hrw n src dst slot s m low space hd
    down hs header fromPtr toPtr k
#print axioms saveCall
#print axioms restoreCall
"
  -- Mutate decoded instructions, including the return jumps and cursor updates.
  for (pc, check, changes) in [
      (cp, s!"routine @ {cp}", [(1,".swap 1"),(5,".mload"),(36,".pop"),(38,".pop"),
        (42,".mload"),(43,".push 31"),(53,".jump"),(57,".pop")]),
      (save, s!"saveOk @ {save} {cp}", [(10,".pop"), (11,".push 31"), (26,".push 0"),
        (29,".pop"), (35,".pop"), (39,".pop")]),
      (restore, s!"restoreOk @ {restore} {cp}", [(14,".pop"), (15,".push 352"),
        (38,".push 0"), (41,".pop"), (52,".pop"), (62,".pop"), (64,".pop"), (68,".pop")])] do
    for (off, bad) in changes do
      let changed := s!"⟨.nil,0,Gen.set 64 tableT {pc+off} ({bad},1),{stop},code,[]⟩"
      file := file ++ s!"example : WordCopy.{check.replace "@" changed} = false := by decide +kernel\n"
  IO.FS.writeFile output file
