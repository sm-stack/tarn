/-
The checker: runs bytecode on tags instead of words. A tag says what a word is,
a literal or the value of a kernel node within a bound. An instruction that
computes a node takes that node from the witness; the checker only confirms the
claim against the node's definition, so each step is a local lookup.

Control flow is followed, not summarised: jump targets and branch conditions
must be literals. A check is cut into segments, each from one checker state to
the next after a fixed number of steps, so that no single evaluation is large.

The checker reads the kernel's nodes and the code's instructions from tries. It
does not trust them: `graphOk` and `tableOk` tie each to the list it stands for.

This is the lower check. The kernel is a kernel of words, where a node is a
calldata word, a number, what the call brings or what an instruction
leaves, and the code must compute each exactly. Field arithmetic is not here: `Refine.lean` says how
such a kernel stands for a source kernel.
-/
import Adder.Evm
import Adder.Trie

namespace Adder

inductive Tag where
  /-- Exactly this word. -/
  | lit (c : Nat)
  /-- Congruent to node `id` mod p, and at most `bound`. -/
  | val (id bound : Nat)
  /-- Exactly node `id`, a word below 2^256. -/
  | is (id : Nat)
  /-- Exactly the calldata word at this offset. -/
  | word (off : Nat)
  /-- Exactly parameter `k` of the region, as an integer below 2^256. -/
  | exact (k : Nat)
  /-- The same, on a path where it is known not to be zero. -/
  | pos (k : Nat)
  /-- One less than parameter `k`. -/
  | pred (k : Nat)
  /-- `base + scale * (parameter k AND mask)`, which does not reach 2^256: on
      its way to being the address of a table entry. -/
  | slot (k mask scale base : Nat)
  deriving DecidableEq

def bnd : Tag → Nat
  | .lit c => c
  | .val _ b => b
  | _ => W - 1

/-- What a check is run against. -/
structure Ctx where
  /-- The kernel's nodes by position, and how many there are. -/
  graph : Trie Node
  nodes : Nat
  /-- The instruction starting at each code offset below `stop`, with its length. -/
  table : Trie (Instr × Nat)
  stop : Nat
  code : List Nat
  /-- Positions of the kernel's outputs. -/
  outs : List Nat

def Ctx.node (c : Ctx) (r : Nat) : Option Node :=
  if r < c.nodes then c.graph.get r else none

def Ctx.instr (c : Ctx) (pc : Nat) : Option (Instr × Nat) :=
  if pc < c.stop then c.table.get pc else none

/-- `t` lists every instruction of `code` before offset `stop`, and nothing at
    the offsets in between. `pc` is the offset of the bytes still to read and
    `skip` how many of them belong to the previous instruction. An entry that
    says JUMPDEST must sit on the JUMPDEST opcode. -/
def tableOk (t : Trie (Instr × Nat)) (stop : Nat) : List Nat → Nat → Nat → Bool
  | [], pc, _ => decide (stop ≤ pc)
  | _ :: rest, pc, s + 1 =>
    decide (stop ≤ pc) || (decide (t.get pc = none) && tableOk t stop rest (pc + 1) s)
  | op :: rest, pc, 0 =>
    decide (stop ≤ pc) ||
      match decode (op :: rest) with
      | some (i, len) =>
        decide (t.get pc = some (i, len)) && decide (i = .jumpdest → op = 0x5b) &&
          tableOk t stop rest (pc + 1) (len - 1)
      | none => false

/-- The tagged word is exactly node `x`. A word congruent to a node and known
    to be below p is that node, if the node is a field element. -/
def exactIs (μ : Nat) (c : Ctx) (t : Tag) (x : Nat) : Bool :=
  match t with
  | .is i => i == x
  | .val i b => i == x && decide (b < μ)
  | .word o =>
    match c.node x with
    | some (.word o') => o' == o
    | _ => false
  | .lit k =>
    match c.node x with
    | some (.num k') => k' == k && decide (k < W)
    -- A field constant below p is its own residue.
    | some (.const k') => k' == k && decide (k < μ)
    | _ => false
  -- A parameter of the region that is an exact word, read as the word it is.
  | .exact k =>
    match c.node x with
    | some (.wvar k') => k' == k
    | _ => false
  | .pos k =>
    match c.node x with
    | some (.wvar k') => k' == k
    | _ => false
  | _ => false

structure CState where
  pc : Nat
  tags : List Tag
  mem : List (Nat × Tag)
  deriving DecidableEq

inductive CStep where
  /-- The state after the instruction, and the witness left. -/
  | next (s : CState) (w : List Nat)
  | done
  | fail

/-- The words from `off` on are exactly the output nodes. -/
def checkOuts (μ : Nat) (c : Ctx) (mem : List (Nat × Tag)) : Nat → List Nat → Bool
  | _, [] => true
  | off, o :: os =>
    match lookup mem off with
    | some t => exactIs μ c t o && checkOuts μ c mem (off + 32) os
    | none => false

/-- CODECOPY on tags: each word of the code is a literal, its bytes read as
    memory reads them. -/
def copyTags (src : List Nat) (dest : Nat) : Nat → List (Nat × Tag) → List (Nat × Tag)
  | 0, mem => mem
  | n + 1, mem => copyTags (drop 32 src) (dest + 32) n ((dest, .lit (loadWord (fun k => src.getD k 0) 0)) :: mem)

/-- A jump to `d` lands on a JUMPDEST. -/
def Ctx.dest (c : Ctx) (d : Nat) : Bool :=
  match c.instr d with
  | some (.jumpdest, _) => true
  | _ => false

/-- Memory holds entry `i` of `table` as a literal at `base + 32 * i`, and the
    entry is below p. -/
def holdsEntry (μ : Nat) (mem : List (Nat × Tag)) (base : Nat) (table : List Nat) (i : Nat) : Bool :=
  decide (lookup mem (base + 32 * i) = some (.lit (nth table i))) && decide (nth table i < μ)

/-- The same for every entry from 0 to `n`. -/
def holdsTable (μ : Nat) (mem : List (Nat × Tag)) (base : Nat) (table : List Nat) : Nat → Bool
  | 0 => holdsEntry μ mem base table 0
  | n + 1 => holdsEntry μ mem base table (n + 1) && holdsTable μ mem base table n

/-- The instructions that read a table by a region parameter: AND with a
    literal mask keeps the index within the table, SHL and ADD with literals
    make it an address, and MLOAD there gives the `pick` node the witness
    names, if memory holds the whole table as literals. Nothing where the
    instruction is not one of these. -/
def cslot (μ : Nat) (c : Ctx) (i : Instr) (next : Nat) (s : CState) (w : List Nat) : Option (CState × List Nat) :=
  match i, s.tags, w with
  | .and, .lit m :: .pos k :: t, _ =>
    if m < W then some (⟨next, .slot k m 1 0 :: t, s.mem⟩, w) else none
  | .shl, .lit sh :: .slot k m sc base :: t, _ =>
    if sh < 256 ∧ (base + sc * m) * 2 ^ sh < W then
      some (⟨next, .slot k m (sc * 2 ^ sh) (base * 2 ^ sh) :: t, s.mem⟩, w)
    else none
  | .add, .lit b :: .slot k m sc base :: t, _ =>
    if b + base + sc * m < W then some (⟨next, .slot k m sc (b + base) :: t, s.mem⟩, w) else none
  | .mload, .slot k m sc base :: t, r :: w' =>
    match c.node r with
    | some (.pick table mask j) =>
      if j = k ∧ mask = m ∧ sc = 32 ∧ base % 32 = 0 ∧ holdsTable μ s.mem base table m = true then
        some (⟨next, .val r (μ - 1) :: t, s.mem⟩, w')
      else none
    | _ => none
  | _, _, _ => none

/-- The instruction of an `Op`. -/
def instrOf : Op → Instr
  | .add => .add | .mul => .mul | .sub => .sub | .div => .div | .sdiv => .sdiv
  | .mod => .mod | .smod => .smod | .addmod => .addmod | .mulmod => .mulmod | .exp => .exp
  | .lt => .lt | .slt => .slt | .eq => .eq | .iszero => .iszero | .and => .and | .or => .or
  | .xor => .xor | .not => .not | .shl => .shl | .shr => .shr | .sar => .sar

/-- Whether the instruction gives the same word with its first two taken in
    the other order. -/
def Op.comm : Op → Bool
  | .add | .mul | .addmod | .mulmod | .eq | .and | .or | .xor => true
  | _ => false

def swap2 {α : Type} : List α → List α
  | a :: b :: l => b :: a :: l
  | l => l

/-- The tags from the top are exactly the nodes `xs`, in order. -/
def exactAll (μ : Nat) (c : Ctx) : List Tag → List Nat → Bool
  | _, [] => true
  | t :: ts, x :: xs => exactIs μ c t x && exactAll μ c ts xs
  | [], _ :: _ => false

def allBelowB (k : Nat) : List Nat → Bool
  | [] => true
  | x :: l => decide (x < k) && allBelowB k l

/-- An instruction on words. The witness names the node it makes, an `op` of
    that instruction; the words it takes must be exactly the nodes the `op`
    reads, in its order or, where the instruction allows, with the first two
    exchanged; and the result is exactly the node. One rule for every `Op`.
    Nothing where the witness names no such node: the same opcode may be
    field arithmetic, which `cexec` knows. -/
def cword (μ : Nat) (c : Ctx) (i : Instr) (next : Nat) (s : CState) (w : List Nat) : Option (CState × List Nat) :=
  match w with
  | [] => none
  | r :: w' =>
    match c.node r with
    | some (.op o args) =>
      if i = instrOf o ∧ args.length = o.arity ∧ allBelowB r args = true ∧
          (exactAll μ c s.tags args = true ∨ (o.comm = true ∧ exactAll μ c s.tags (swap2 args) = true)) then
        some (⟨next, .is r :: drop o.arity s.tags, s.mem⟩, w')
      else none
    | _ => none

/-- The instructions that read the call and its chain. The witness names
    the node made: CALLDATASIZE and CALLVALUE make a `size` and a `value`
    node, CALLDATALOAD of a word that is exactly node `x` makes a `read` of
    `x`, and KECCAK256 of whole words of memory that are exactly the nodes
    `args`, in order, makes their `keccak`.
    Nothing where the witness names no such node: a CALLDATALOAD of a
    literal offset is a calldata word, which `cexec` knows. -/
def ccall (μ : Nat) (c : Ctx) (i : Instr) (next : Nat) (s : CState) (w : List Nat) : Option (CState × List Nat) :=
  match i, w with
  | .cdsize, r :: w' =>
    match c.node r with
    | some .size => some (⟨next, .is r :: s.tags, s.mem⟩, w')
    | _ => none
  | .callvalue, r :: w' =>
    match c.node r with
    | some .value => some (⟨next, .is r :: s.tags, s.mem⟩, w')
    | _ => none
  | .cdload, r :: w' =>
    match s.tags, c.node r with
    | t :: ts, some (.read x) =>
      if x < r ∧ exactIs μ c t x = true then some (⟨next, .is r :: ts, s.mem⟩, w') else none
    | _, _ => none
  | .keccak, r :: w' =>
    match s.tags, c.node r with
    | .lit o :: .lit len :: ts, some (.keccak args) =>
      if o % 32 = 0 ∧ len = 32 * args.length ∧ allBelowB r args = true ∧ checkOuts μ c s.mem o args = true then
        some (⟨next, .is r :: ts, s.mem⟩, w')
      else none
    | _, _ => none
  | _, _ => none

/-- Node `r` is the number `k`. -/
def isNum (c : Ctx) (r k : Nat) : Bool :=
  match c.node r with
  | some (.num k') => k' == k
  | _ => false

/-- Node `r` is 0 or 1 whatever it is computed from: a comparison, an ISZERO,
    or an AND with the number 1. -/
def isBit (c : Ctx) (r : Nat) : Bool :=
  match c.node r with
  | some (.op o args) =>
    allBelowB r args &&
      match o, args with
      | .lt, [_, _] => true
      | .slt, [_, _] => true
      | .eq, [_, _] => true
      | .iszero, [_] => true
      | .and, [x, y] => isNum c x 1 || isNum c y 1
      | _, _ => false
  | _ => false

/-- MSTORE at an offset that a bit chooses, 0 or 32: the offset is exactly a
    node that shifts a bit node `b` left by the number 5, and memory holds an
    exact word at 0 and one at 32. The word stored takes the place at 0 where
    the bit is 0 and the place at 32 where it is 1, and the other place keeps
    its word. The witness names the two `ite` nodes on `b` that say so: the
    first is the word at 0 afterwards, the second the word at 32.
    Nothing where the offset is a literal, which `cexec` knows. -/
def cstore (μ : Nat) (c : Ctx) (i : Instr) (next : Nat) (s : CState) (w : List Nat) : Option (CState × List Nat) :=
  match i, s.tags, w with
  | .mstore, .is o :: v :: ts, m0 :: m1 :: w' =>
    match c.node o, lookup s.mem 0, lookup s.mem 32, c.node m0, c.node m1 with
    | some (.op .shl [k, b]), some t0, some t1, some (.ite b0 x0 y0), some (.ite b1 x1 y1) =>
      if k < o ∧ b < o ∧ isNum c k 5 = true ∧ isBit c b = true ∧
          b0 = b ∧ b < m0 ∧ x0 < m0 ∧ y0 < m0 ∧ exactIs μ c t0 x0 = true ∧ exactIs μ c v y0 = true ∧
          b1 = b ∧ b < m1 ∧ x1 < m1 ∧ y1 < m1 ∧ exactIs μ c v x1 = true ∧ exactIs μ c t1 y1 = true then
        some (⟨next, ts, (0, .is m0) :: (32, .is m1) :: s.mem⟩, w')
      else none
    | _, _, _, _, _ => none
  | _, _, _ => none

/-- Instruction `i` on tags, where `next` is the offset of the instruction after it. -/
def cexec (μ : Nat) (c : Ctx) (i : Instr) (next : Nat) (s : CState) (w : List Nat) : CStep :=
  match i with
  | .push v => .next ⟨next, .lit v :: s.tags, s.mem⟩ w
  | .dup j =>
    match dupN j s.tags with
    | some t => .next ⟨next, t, s.mem⟩ w
    | none => .fail
  | .swap j =>
    match swapN j s.tags with
    | some t => .next ⟨next, t, s.mem⟩ w
    | none => .fail
  | .pop =>
    match s.tags with
    | _ :: t => .next ⟨next, t, s.mem⟩ w
    | _ => .fail
  | .cdload =>
    match s.tags with
    | .lit o :: t => .next ⟨next, .word o :: t, s.mem⟩ w
    | _ => .fail
  | .add =>
    match s.tags with
    | .lit a :: .lit b :: t => .next ⟨next, .lit ((a + b) % W) :: t, s.mem⟩ w
    | .pos k :: .lit a :: t => if a = W - 1 then .next ⟨next, .pred k :: t, s.mem⟩ w else .fail
    | .lit a :: .pos k :: t => if a = W - 1 then .next ⟨next, .pred k :: t, s.mem⟩ w else .fail
    | _ => .fail
  -- Of a node the witness names: `ccall` knows these.
  | .cdsize => .fail
  | .callvalue => .fail
  | .keccak => .fail
  -- On words only: `cword` knows these.
  | .sub => .fail
  | .mod => .fail
  | .addmod => .fail
  | .mulmod => .fail
  | .eq => .fail
  | .iszero => .fail
  | .and => .fail
  -- Of literals, as for the word a revert returns; `cslot` knows the SHL
  -- that scales a table index.
  | .shl =>
    match s.tags with
    | .lit sh :: .lit a :: t => .next ⟨next, .lit (if sh < 256 then (a * 2 ^ sh) % W else 0) :: t, s.mem⟩ w
    | _ => .fail
  | .shr => .fail
  | .lt =>
    match s.tags with
    | .lit a :: .lit b :: t => .next ⟨next, .lit (if a < b then 1 else 0) :: t, s.mem⟩ w
    | _ => .fail
  | .mload =>
    match s.tags with
    | .lit o :: t =>
      if o % 32 = 0 then
        match lookup s.mem o with
        | some v => .next ⟨next, v :: t, s.mem⟩ w
        | none => .fail
      else .fail
    | _ => .fail
  | .mstore =>
    match s.tags with
    -- The word is 32 bytes: one that might not fit would not be what memory then holds.
    | .lit o :: v :: t => if o % 32 = 0 ∧ bnd v < W then .next ⟨next, t, (o, v) :: s.mem⟩ w else .fail
    | _ => .fail
  | .codecopy =>
    match s.tags with
    | .lit dest :: .lit off :: .lit len :: t =>
      if dest % 32 = 0 ∧ len % 32 = 0 then
        .next ⟨next, t, copyTags (drop off c.code) dest (len / 32) s.mem⟩ w
      else .fail
    | _ => .fail
  | .jump =>
    match s.tags with
    | .lit d :: t => if c.dest d = true then .next ⟨d, t, s.mem⟩ w else .fail
    | _ => .fail
  | .jumpi =>
    match s.tags with
    | .lit d :: .lit cond :: t =>
      if cond = 0 then .next ⟨next, t, s.mem⟩ w
      else if c.dest d = true then .next ⟨d, t, s.mem⟩ w
      else .fail
    | _ => .fail
  | .jumpdest => .next ⟨next, s.tags, s.mem⟩ w
  -- No run goes through a REVERT: `crevert` is where a path may end in one.
  | .revert => .fail
  | .mul => .fail
  | .div => .fail
  | .or => .fail
  | .xor => .fail
  -- Of a literal, as for a constant of many ones pushed in two bytes.
  | .not =>
    match s.tags with
    | .lit a :: t => .next ⟨next, .lit (W - 1 - a) :: t, s.mem⟩ w
    | _ => .fail
  | .sdiv => .fail
  | .smod => .fail
  | .slt => .fail
  | .sar => .fail
  | .exp => .fail
  | .ret =>
    match s.tags with
    | .lit o :: .lit len :: _ =>
      if o % 32 = 0 ∧ len = 32 * c.outs.length ∧ checkOuts μ c s.mem o c.outs = true then .done else .fail
    | _ => .fail

def cstep (μ : Nat) (c : Ctx) (s : CState) (w : List Nat) : CStep :=
  match c.instr s.pc with
  | some (i, len) =>
    match cslot μ c i (s.pc + len) s w with
    | some (s', w') => .next s' w'
    | none =>
      match cword μ c i (s.pc + len) s w with
      | some (s', w') => .next s' w'
      | none =>
        match ccall μ c i (s.pc + len) s w with
        | some (s', w') => .next s' w'
        | none =>
          match cstore μ c i (s.pc + len) s w with
          | some (s', w') => .next s' w'
          | none => cexec μ c i (s.pc + len) s w
  | none => .fail

inductive CRun where
  | at (s : CState)
  | done
  | fail

/-- `n` steps, or fewer if RETURN comes first. -/
def crun (μ : Nat) (c : Ctx) : Nat → CState → List Nat → CRun
  | 0, s, _ => .at s
  | n + 1, s, w =>
    match cstep μ c s w with
    | .next s' w' => crun μ c n s' w'
    | .done => .done
    | .fail => .fail

/-- `n` checked steps lead from state `a` to state `b`. -/
def segOk (μ : Nat) (c : Ctx) (n : Nat) (a b : CState) (w : List Nat) : Bool :=
  match crun μ c n a w with
  | .at s => decide (s = b)
  | _ => false

/-- Within `n` checked steps from state `a` the code returns the kernel's outputs. -/
def lastOk (μ : Nat) (c : Ctx) (n : Nat) (a : CState) (w : List Nat) : Bool :=
  match crun μ c n a w with
  | .done => true
  | _ => false

/-- The literal words of memory from `off` on, `n` of them. -/
def readLits (mem : List (Nat × Tag)) : Nat → Nat → Option (List Nat)
  | _, 0 => some []
  | off, n + 1 =>
    match lookup mem off, readLits mem (off + 32) n with
    | some (.lit w), some ws => some (w :: ws)
    | _, _ => none

/-- The data the REVERT here returns: none, or the first bytes of literal
    words in memory. Nothing if the instruction is not such a REVERT. -/
def crevert (c : Ctx) (s : CState) : Option (List Nat) :=
  match c.instr s.pc with
  | some (.revert, _) =>
    match s.tags with
    | .lit o :: .lit len :: _ =>
      if len = 0 then some []
      else if o % 32 = 0 then
        match readLits s.mem o ((len + 31) / 32) with
        | some ws => some ((wordsBytes ws).take len)
        | none => none
      else none
    | _ => none
  | _ => none

/-- `n` checked steps from state `a` reach a REVERT that returns `data`. -/
def revertOk (μ : Nat) (c : Ctx) (n : Nat) (a : CState) (w : List Nat) (data : List Nat) : Bool :=
  match crun μ c n a w with
  | .at s => decide (crevert c s = some data)
  | _ => false

/-- After a JUMPI on parameter `k` is taken, the parameter is known nonzero. -/
def toPos (k : Nat) : Tag → Tag
  | .exact j => if j = k then .pos k else .exact j
  | t => t

/-- After it is not taken, the parameter is zero. -/
def toZero (k : Nat) : Tag → Tag
  | .exact j => if j = k then .lit 0 else .exact j
  | t => t

/-- A JUMPI whose condition is parameter `k`: the state if it is taken and the
    state if it is not. This is the one place the checker does not know which
    way control goes. -/
def cfork (c : Ctx) (k : Nat) (s : CState) : Option (CState × CState) :=
  match c.instr s.pc with
  | some (.jumpi, len) =>
    match s.tags with
    | .lit d :: .exact j :: t =>
      if j = k ∧ c.dest d = true then
        some (⟨d, t.map (toPos k), s.mem⟩, ⟨s.pc + len, t.map (toZero k), s.mem⟩)
      else none
    | _ => none
  | _ => none

/-- `n` checked steps from `a` reach a JUMPI on parameter `k`, which leads to
    `taken` or to `fall`. -/
def forkOk (μ : Nat) (c : Ctx) (n : Nat) (a : CState) (k : Nat) (taken fall : CState) (w : List Nat) : Bool :=
  match crun μ c n a w with
  | .at s =>
    match cfork c k s with
    | some (t, f) => decide (t = taken) && decide (f = fall)
    | none => false
  | _ => false

/-- A JUMPI whose condition is exactly node `x`, so that the word is zero
    exactly when the node is. -/
def cforkVal (μ : Nat) (c : Ctx) (x : Nat) (s : CState) : Option (CState × CState) :=
  match c.instr s.pc with
  | some (.jumpi, len) =>
    match s.tags with
    | .lit d :: a :: t =>
      if exactIs μ c a x = true ∧ c.dest d = true then some (⟨d, t, s.mem⟩, ⟨s.pc + len, t, s.mem⟩) else none
    | _ => none
  | _ => none

/-- `n` checked steps from `a` reach a JUMPI on node `x`, which leads to
    `taken` or to `fall`. -/
def forkValOk (μ : Nat) (c : Ctx) (n : Nat) (a : CState) (x : Nat) (taken fall : CState) (w : List Nat) : Bool :=
  match crun μ c n a w with
  | .at s =>
    match cforkVal μ c x s with
    | some (t, f) => decide (t = taken) && decide (f = fall)
    | none => false
  | _ => false

def all2 {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && all2 p as bs
  | _, _ => false

/-- On a path where node `x` is known nonzero (`nz`) or zero, slot `a` may be
    read as slot `b`: a word that is exactly the chosen arm of an `ite` on
    `x` is that `ite` node too. -/
def slotChoose (μ : Nat) (c : Ctx) (x : Nat) (nz : Bool) (b a : Tag) : Bool :=
  decide (a = b) ||
    match b with
    | .is o =>
      match c.node o with
      | some (.ite x' t e) =>
        decide (x' = x) && decide (x < o ∧ t < o ∧ e < o) && exactIs μ c a (if nz then t else e)
      | _ => false
    | _ => false

/-- State `a`, read as state `b` on such a path. -/
def chooseOk (μ : Nat) (c : Ctx) (x : Nat) (nz : Bool) (a b : CState) : Bool :=
  decide (b.pc = a.pc) && all2 (slotChoose μ c x nz) b.tags a.tags && decide (b.mem = a.mem)

/-- Within `n` steps from state `a` the checker meets an instruction it refuses. -/
def refused (μ : Nat) (c : Ctx) (n : Nat) (a : CState) (w : List Nat) : Bool :=
  match crun μ c n a w with
  | .fail => true
  | _ => false

end Adder
