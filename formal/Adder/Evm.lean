/-
EVM semantics for the opcodes kernels are compiled to. Trusted: every bytecode
theorem assumes these opcodes behave as written here.

The machine has a program counter, so jumps are modelled. Simplifications, all
on the safe side of "returns the stated words" (the model fails where it does
not follow the EVM):
- any opcode outside `opInstr` fails, and so does a PUSH cut off by the end of
  the code;
- memory is a byte at each offset, 0 where nothing was written, as the EVM's
  is. MSTORE writes the 32 bytes of a word and MLOAD reads 32 as a word,
  big end first, at any offset; CODECOPY writes bytes of the code, and
  zeros past its end; REVERT returns bytes of memory;
- RETURN reads exactly the requested bytes, represented as big-endian
  words for aligned lengths and as bytes otherwise;
- calldata is a byte at each offset, and CALLDATALOAD reads 32 of them as a
  word (`Call.word`); CALLDATASIZE and CALLVALUE leave the call's two
  numbers, each as a word (`Call`, in `Lang.lean`);
- KECCAK256 hashes bytes of memory; the hash is the chain's (`Chain`), a
  function nothing is assumed of;
- MSTORE8 writes the low byte of a word. CALLDATACOPY writes bytes of the
  call's data: the byte `Call.data` gives at the offset plus the byte's
  place, the two added as numbers. As for CALLDATALOAD, nothing here says
  which offsets are within the data, where a real call finds zeros past
  its end;
- SUB, NOT and the signed instructions assume their operands are words
  (below 2^256), as every word the model itself produces is; the signed
  ones are `sdivW`, `smodW`, `sltW` and `sarW` of `Lang.lean`;
- gas and the 1024 stack limit are absent: `Runs` says what the code does
  when it has gas to finish.
-/
import Adder.Lang

namespace Adder

/-- The first `n` elements and the rest, or nothing if the list is shorter. -/
def splitN {α : Type} : Nat → List α → Option (List α × List α)
  | 0, l => some ([], l)
  | _ + 1, [] => none
  | n + 1, a :: l =>
    match splitN n l with
    | some (h, t) => some (a :: h, t)
    | none => none

def drop {α : Type} : Nat → List α → List α
  | 0, l => l
  | _ + 1, [] => []
  | n + 1, _ :: l => drop n l

def nth? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, i + 1 => nth? l i

def setN {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: l, 0, v => v :: l
  | a :: l, i + 1, v => a :: setN l i v

/-- DUPj: copy the j-th item from the top. -/
def dupN {α : Type} (j : Nat) (l : List α) : Option (List α) :=
  match nth? l (j - 1) with
  | some v => some (v :: l)
  | none => none

/-- SWAPj: exchange the top with the item j below it. -/
def swapN {α : Type} (j : Nat) (l : List α) : Option (List α) :=
  match l with
  | a :: tl =>
    match nth? tl (j - 1) with
    | some b => some (b :: setN tl (j - 1) a)
    | none => none
  | [] => none

/-- Latest word stored at an offset. -/
def lookup {α : Type} : List (Nat × α) → Nat → Option α
  | [], _ => none
  | (k, v) :: l, q => if k = q then some v else lookup l q

/-- `n` words of memory from offset `off` on. -/
def readWords (mem : Nat → Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | off, n + 1 => loadWord mem off :: readWords mem (off + 32) n

/-- `len` bytes of `n`, least significant first. -/
def bytesRev : Nat → Nat → List Nat
  | 0, _ => []
  | len + 1, n => n % 256 :: bytesRev len (n / 256)

/-- A big-endian number of `len` bytes as a byte list. -/
def bytesOf (len n : Nat) : List Nat := (bytesRev len n).reverse

/-- The bytes of some words, 32 each. -/
def wordsBytes : List Nat → List Nat
  | [] => []
  | w :: ws => bytesOf 32 w ++ wordsBytes ws

/-- Memory with the 32 bytes of the word `v` from offset `o` on, big end
    first; of a number of more than 32 bytes, its low 32. -/
def storeWord (mem : Nat → Nat) (o v : Nat) : Nat → Nat :=
  fun k => if o ≤ k ∧ k < o + 32 then (bytesOf 32 v).getD (k - o) 0 else mem k

/-- CODECOPY: memory with `len` bytes of the code from offset `off` on put
    from `dest` on, zeros where the code has ended. -/
def copyCode (code : List Nat) (off dest len : Nat) (mem : Nat → Nat) : Nat → Nat :=
  fun k => if dest ≤ k ∧ k < dest + len then code.getD (off + (k - dest)) 0 % 256 else mem k

/-- EIP-5656 reads from pre-step memory, even on overlap. -/
def copyMem (mem : Nat → Nat) (dest src len : Nat) : Nat → Nat :=
  fun k => if dest ≤ k ∧ k < dest + len then mem (src + (k - dest)) else mem k

/-- MSTORE8: memory with the low byte of `v` at offset `o`. -/
def storeByte (mem : Nat → Nat) (o v : Nat) : Nat → Nat :=
  fun k => if k = o then v % 256 else mem k

/-- CALLDATACOPY: memory with `len` bytes of the call's data from offset
    `off` on put from `dest` on. -/
def copyData (data : Nat → Nat) (off dest len : Nat) (mem : Nat → Nat) : Nat → Nat :=
  fun k => if dest ≤ k ∧ k < dest + len then data (off + (k - dest)) % 256 else mem k

/-- Copy only returned bytes, leaving the rest of the destination untouched. -/
def copyBytes (src : List Nat) (dest len : Nat) (mem : Nat → Nat) : Nat → Nat :=
  fun k => if dest ≤ k ∧ k < dest + min len src.length then src.getD (k - dest) 0 % 256 else mem k

inductive Instr where
  | staticcall
  | gt | sgt | clz | mcopy | extcodecopy
  | add | mul | sub | div | mod | addmod | mulmod | lt | eq | iszero | and | or | xor | not | shl | shr
  | sdiv | smod | slt | sar | exp | byte
  | cdload | cdsize | callvalue | keccak | pop | mload | mstore | mstore8 | codecopy | cdcopy
  | jump | jumpi | jumpdest | ret | revert
  | push (v : Nat)
  | dup (j : Nat)
  | swap (j : Nat)
  deriving DecidableEq

/-- The instruction a one-byte opcode stands for. -/
def opInstr (op : Nat) : Option Instr :=
  if op = 0x01 then some .add
  else if op = 0x02 then some .mul
  else if op = 0x03 then some .sub
  else if op = 0x04 then some .div
  else if op = 0x05 then some .sdiv
  else if op = 0x07 then some .smod
  else if op = 0x0a then some .exp
  else if op = 0x12 then some .slt
  else if op = 0x13 then some .sgt
  else if op = 0x1d then some .sar
  else if op = 0x1a then some .byte
  else if op = 0x06 then some .mod
  else if op = 0x08 then some .addmod
  else if op = 0x09 then some .mulmod
  else if op = 0x10 then some .lt
  else if op = 0x11 then some .gt
  else if op = 0x14 then some .eq
  else if op = 0x15 then some .iszero
  else if op = 0x16 then some .and
  else if op = 0x17 then some .or
  else if op = 0x18 then some .xor
  else if op = 0x19 then some .not
  else if op = 0x1b then some .shl
  else if op = 0x1c then some .shr
  else if op = 0x1e then some .clz
  else if op = 0x20 then some .keccak
  else if op = 0x34 then some .callvalue
  else if op = 0x35 then some .cdload
  else if op = 0x36 then some .cdsize
  else if op = 0x37 then some .cdcopy
  else if op = 0x39 then some .codecopy
  else if op = 0x3c then some .extcodecopy
  else if op = 0x50 then some .pop
  else if op = 0x51 then some .mload
  else if op = 0x52 then some .mstore
  else if op = 0x53 then some .mstore8
  else if op = 0x56 then some .jump
  else if op = 0x57 then some .jumpi
  else if op = 0x5b then some .jumpdest
  else if op = 0x5e then some .mcopy
  else if op = 0xf3 then some .ret
  else if op = 0xfa then some .staticcall
  else if op = 0xfd then some .revert
  else if 0x80 ≤ op ∧ op ≤ 0x8f then some (.dup (op - 0x7f))
  else if 0x90 ≤ op ∧ op ≤ 0x9f then some (.swap (op - 0x8f))
  else none

/-- The instruction at the front of the bytes, and how many bytes it takes. -/
def decode : List Nat → Option (Instr × Nat)
  | [] => none
  | op :: rest =>
    if 0x5f ≤ op ∧ op ≤ 0x7f then
      match splitN (op - 0x5f) rest with
      | some (bytes, _) => if bytes.all (· < 256) then some (.push (beNat bytes 0), op - 0x5f + 1) else none
      | none => none
    else
      match opInstr op with
      | some i => some (i, 1)
      | none => none

/-- Offsets of the JUMPDEST opcodes, found as the EVM finds them: reading the
    code from its start and skipping the data of each PUSH. `skip` is how many
    data bytes remain to skip. -/
def jumpdests : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: rest, pc, skip + 1 => jumpdests rest (pc + 1) skip
  | op :: rest, pc, 0 =>
    let next := jumpdests rest (pc + 1) (if 0x5f ≤ op ∧ op ≤ 0x7f then op - 0x5f else 0)
    if op = 0x5b then pc :: next else next

def elem : Nat → List Nat → Bool
  | _, [] => false
  | d, a :: l => if a = d then true else elem d l

/-- A jump to `d` is allowed. -/
def isDest (code : List Nat) (d : Nat) : Bool := elem d (jumpdests code 0 0)

structure Machine where
  pc : Nat
  stack : List Nat
  /-- The byte at each offset of memory. -/
  mem : Nat → Nat

inductive Step where
  | next (m : Machine)
  | done (out : Outcome)
  /-- Defer a nested call to exec, where fuel decreases on both branches. -/
  | invoke (input : Call) (target : List Nat) (resume : Outcome → Machine)
  | fail

/-- Run instruction `i`, where `next` is the offset of the instruction after it. -/
def execI (cd : Call) (code : List Nat) (i : Instr) (next : Nat) (m : Machine) : Step :=
  match i with
  | .staticcall =>
    match m.stack with
    | g :: addr :: inOff :: inLen :: outOff :: outLen :: s =>
      if g ≠ W - 1 then .fail
      else if addr ≥ 2^160 then .fail
      else
        match Precompile.ofAddr addr with
        | some p =>
          match cd.chain.precompile p (bytesAt m.mem inOff inLen) with
          | some out => .next ⟨next, 1 :: s, copyBytes out outOff (min outLen out.length) m.mem⟩
          | none => .next ⟨next, 0 :: s, m.mem⟩
        | none =>
          let target := cd.chain.codeAt addr
          if target.isEmpty then .fail else
          let data := fun i => if i < inLen then m.mem (inOff + i) % 256 else 0
          .invoke ⟨data, inLen, 0, cd.chain⟩ target fun
            | .returns ws => ⟨next, 1 :: s, copyBytes (wordsBytes ws) outOff outLen m.mem⟩
            | .raw bs => ⟨next, 1 :: s, copyBytes bs outOff outLen m.mem⟩
            | .reverts bs => ⟨next, 0 :: s, copyBytes bs outOff outLen m.mem⟩
    | _ => .fail
  | .push v => .next ⟨next, v :: m.stack, m.mem⟩
  | .dup j =>
    match dupN j m.stack with
    | some s => .next ⟨next, s, m.mem⟩
    | none => .fail
  | .swap j =>
    match swapN j m.stack with
    | some s => .next ⟨next, s, m.mem⟩
    | none => .fail
  | .pop =>
    match m.stack with
    | _ :: s => .next ⟨next, s, m.mem⟩
    | _ => .fail
  | .cdload =>
    match m.stack with
    | o :: s => .next ⟨next, cd o :: s, m.mem⟩
    | _ => .fail
  | .keccak =>
    match m.stack with
    | o :: len :: s => .next ⟨next, cd.chain.hash (bytesAt m.mem o len) % W :: s, m.mem⟩
    | _ => .fail
  | .cdsize => .next ⟨next, cd.size % W :: m.stack, m.mem⟩
  | .callvalue => .next ⟨next, cd.value % W :: m.stack, m.mem⟩
  | .add =>
    match m.stack with
    | a :: b :: s => .next ⟨next, (a + b) % W :: s, m.mem⟩
    | _ => .fail
  | .mul =>
    match m.stack with
    | a :: b :: s => .next ⟨next, (a * b) % W :: s, m.mem⟩
    | _ => .fail
  | .sub =>
    match m.stack with
    | a :: b :: s => .next ⟨next, (a + W - b) % W :: s, m.mem⟩
    | _ => .fail
  | .div =>
    match m.stack with
    | a :: b :: s => .next ⟨next, (if b = 0 then 0 else a / b) :: s, m.mem⟩
    | _ => .fail
  | .sdiv =>
    match m.stack with
    | a :: b :: s => .next ⟨next, sdivW a b :: s, m.mem⟩
    | _ => .fail
  | .smod =>
    match m.stack with
    | a :: b :: s => .next ⟨next, smodW a b :: s, m.mem⟩
    | _ => .fail
  | .gt =>
    match m.stack with
    | a :: b :: s => .next ⟨next, (if b < a then 1 else 0) :: s, m.mem⟩
    | _ => .fail
  | .sgt =>
    match m.stack with
    | a :: b :: s => .next ⟨next, sltW b a :: s, m.mem⟩
    | _ => .fail
  | .clz =>
    match m.stack with
    | a :: s => .next ⟨next, clzW a :: s, m.mem⟩
    | _ => .fail
  | .slt =>
    match m.stack with
    | a :: b :: s => .next ⟨next, sltW a b :: s, m.mem⟩
    | _ => .fail
  | .sar =>
    match m.stack with
    | shift :: a :: s => .next ⟨next, sarW shift a :: s, m.mem⟩
    | _ => .fail
  | .exp =>
    match m.stack with
    | a :: b :: s => .next ⟨next, (a ^ b) % W :: s, m.mem⟩
    | _ => .fail
  | .byte =>
    match m.stack with
    | i :: a :: s => .next ⟨next, (if i < 32 then a / 256 ^ (31 - i) % 256 else 0) :: s, m.mem⟩
    | _ => .fail
  | .or =>
    match m.stack with
    | a :: b :: s => .next ⟨next, Nat.lor a b :: s, m.mem⟩
    | _ => .fail
  | .xor =>
    match m.stack with
    | a :: b :: s => .next ⟨next, Nat.xor a b :: s, m.mem⟩
    | _ => .fail
  | .not =>
    match m.stack with
    | a :: s => .next ⟨next, (W - 1 - a) :: s, m.mem⟩
    | _ => .fail
  | .mod =>
    match m.stack with
    | a :: n :: s => .next ⟨next, (if n = 0 then 0 else a % n) :: s, m.mem⟩
    | _ => .fail
  | .eq =>
    match m.stack with
    | a :: b :: s => .next ⟨next, (if a = b then 1 else 0) :: s, m.mem⟩
    | _ => .fail
  | .iszero =>
    match m.stack with
    | a :: s => .next ⟨next, (if a = 0 then 1 else 0) :: s, m.mem⟩
    | _ => .fail
  | .and =>
    match m.stack with
    | a :: b :: s => .next ⟨next, Nat.land a b :: s, m.mem⟩
    | _ => .fail
  | .shl =>
    match m.stack with
    | shift :: a :: s => .next ⟨next, (if shift < 256 then (a * 2 ^ shift) % W else 0) :: s, m.mem⟩
    | _ => .fail
  | .shr =>
    match m.stack with
    | shift :: a :: s => .next ⟨next, (if shift < 256 then a / 2 ^ shift else 0) :: s, m.mem⟩
    | _ => .fail
  | .addmod =>
    match m.stack with
    | a :: b :: n :: s => .next ⟨next, (if n = 0 then 0 else (a + b) % n) :: s, m.mem⟩
    | _ => .fail
  | .mulmod =>
    match m.stack with
    | a :: b :: n :: s => .next ⟨next, (if n = 0 then 0 else (a * b) % n) :: s, m.mem⟩
    | _ => .fail
  | .lt =>
    match m.stack with
    | a :: b :: s => .next ⟨next, (if a < b then 1 else 0) :: s, m.mem⟩
    | _ => .fail
  | .mload =>
    match m.stack with
    | o :: s => .next ⟨next, loadWord m.mem o :: s, m.mem⟩
    | _ => .fail
  | .mstore =>
    match m.stack with
    | o :: v :: s => .next ⟨next, s, storeWord m.mem o v⟩
    | _ => .fail
  | .mcopy =>
    match m.stack with
    | dest :: src :: len :: s => .next ⟨next, s, copyMem m.mem dest src len⟩
    | _ => .fail
  | .extcodecopy =>
    match m.stack with
    | addr :: dest :: off :: len :: s =>
      .next ⟨next, s, copyCode (cd.chain.codeAt (addr % 2^160)) off dest len m.mem⟩
    | _ => .fail
  | .codecopy =>
    match m.stack with
    | dest :: off :: len :: s => .next ⟨next, s, copyCode code off dest len m.mem⟩
    | _ => .fail
  | .mstore8 =>
    match m.stack with
    | o :: v :: s => .next ⟨next, s, storeByte m.mem o v⟩
    | _ => .fail
  | .cdcopy =>
    match m.stack with
    | dest :: off :: len :: s => .next ⟨next, s, copyData cd.data off dest len m.mem⟩
    | _ => .fail
  | .jump =>
    match m.stack with
    | d :: s => if isDest code d = true then .next ⟨d, s, m.mem⟩ else .fail
    | _ => .fail
  | .jumpi =>
    match m.stack with
    | d :: c :: s =>
      if c = 0 then .next ⟨next, s, m.mem⟩
      else if isDest code d = true then .next ⟨d, s, m.mem⟩
      else .fail
    | _ => .fail
  | .jumpdest => .next ⟨next, m.stack, m.mem⟩
  | .ret =>
    match m.stack with
    | o :: len :: _ => if len % 32 = 0 then .done (.returns (readWords m.mem o (len / 32)))
      else .done (.raw (bytesAt m.mem o len))
    | _ => .fail
  | .revert =>
    match m.stack with
    | o :: len :: _ => .done (.reverts (bytesAt m.mem o len))
    | _ => .fail

/-- One step: decode at the program counter and run. -/
def step (cd : Call) (code : List Nat) (m : Machine) : Step :=
  match decode (drop m.pc code) with
  | some (i, len) => execI cd code i (m.pc + len) m
  | none => .fail

def exec (cd : Call) (code : List Nat) : Nat → Machine → Option Outcome
  | 0, _ => none
  | fuel + 1, m =>
    match step cd code m with
    | .next m' => exec cd code fuel m'
    | .invoke input target resume =>
      match exec input target fuel ⟨0, [], fun _ => 0⟩ with
      | some result => exec cd code fuel (resume result)
      | none => none
    | .done out => some out
    | .fail => none

/-- From machine state `m`, the code ends this way: RETURN with these words,
    or REVERT with these bytes. -/
def Reaches (cd : Call) (code : List Nat) (m : Machine) (out : Outcome) : Prop :=
  ∃ fuel, exec cd code fuel m = some out

/-- Called with this calldata, the code ends this way. -/
def Runs (cd : Call) (code : List Nat) (out : Outcome) : Prop :=
  Reaches cd code ⟨0, [], fun _ => 0⟩ out

/-- Called with this calldata, the code returns these words. -/
def Returns (cd : Call) (code : List Nat) (out : List Nat) : Prop :=
  Runs cd code (.returns out)

end Adder
