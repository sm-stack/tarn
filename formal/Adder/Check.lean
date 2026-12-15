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

Memory is followed as the writes made, the latest first (`Seg`): which
bytes of which tagged word lie where. A read finds the latest write that
reaches its bytes, so a word stored over part of another hides that part
and leaves the rest. A write at an offset that a bit chooses is remembered
as two, one for each value of the bit, and what reads such memory is
checked once for each value.

This is the lower check. The kernel is a kernel of words, where a node is a
calldata word, a number, what the call brings or what an instruction
leaves, and the code must compute each exactly. Field arithmetic is not here: `Refine.lean` says how
such a kernel stands for a source kernel.
-/
import Adder.Evm
import Adder.Trie
import Adder.KernelProps

namespace Adder.Kernel

/-- Written as a function, what the bodies compute is their loops: `L b r σ`
    is `L.wturned b r σ`: the words a loop over words alone ends in. -/
instance : CoeFun Loops (fun _ => Nat → Nat → List Nat → List Nat) := ⟨Loops.wturned⟩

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
  /-- `off` past parameter `k`, where the code is to write: the parameter is
      at least `lo` and below `hi`, and `hi + off` is at most 2^256, so
      that the sum is a word. What gives the code the parameter owes those
      bounds. -/
  | base (k off lo hi : Nat)
  /-- One of these words: the one at the value of node `sel`, and the last
      of them where the node is that many or more. What a jump to one of
      several places is computed from. -/
  | way (sel : Nat) (vals : List Nat)
  /-- Where region `j` of memory starts. -/
  | addr (j : Nat)
  /-- The number of entries of array node `a`. -/
  | len (a : Nat)
  /-- 32 times node `x`, as a word. -/
  | off (x : Nat)
  /-- 32 times the number of entries of array node `a`, as a word. -/
  | size (a : Nat)
  /-- Where entry node `x` of region `j` lies, as a word. -/
  | entry (j x : Nat)
  /-- 1 where node `x` is below the number of entries of array node `a`,
      and node `t`, if there is one, is not zero; 0 elsewhere. -/
  | inside (x a : Nat) (t : Option Nat)
  /-- Where entry node `x` of region `j` lies where that test holds, 0
      elsewhere. -/
  | guarded (j x a : Nat) (t : Option Nat)
  /-- Node `y` where that test holds, 0 elsewhere. -/
  | masked (x a : Nat) (t : Option Nat) (y : Nat)
  /-- What a region holds, never a word: entry i is entry i of array
      node `a`. -/
  | arr (a : Nat)
  /-- A word of which nothing is said. -/
  | any
  /-- The word that lay at place `i` of the stack, from the top, where the
      function being run was entered: its caller's, kept under it. -/
  | kept (i : Nat)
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

/-- The dense protocol uses one word for the function ID followed by input
    words. Bind the actual call site to the independently proved endpoint. -/
structure Satellite where
  addr : Nat
  code : List Nat
  id : Nat
  inputs : Nat
  outputs : Nat
  deriving DecidableEq

def satelliteOk (expected actual : Satellite) : Bool :=
  decide (expected = actual) && !actual.code.isEmpty && (Precompile.ofAddr actual.addr).isNone &&
  decide (256 ≤ actual.addr ∧ actual.addr < 2^160 ∧ actual.id < W)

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

/-- `tableOk` for a stretch of the code that starts and ends between two
    instructions: `t` lists each instruction of `piece`, the first at offset
    `pc`, and nothing in between. The table of a long code is checked a
    stretch at a time (`tableOk_split`, in `Sound.lean`): one evaluation
    over all of it is what took the most memory. -/
def pieceOk (t : Trie (Instr × Nat)) : List Nat → Nat → Nat → Bool
  | [], _, s => decide (s = 0)
  | _ :: rest, pc, s + 1 => decide (t.get pc = none) && pieceOk t rest (pc + 1) s
  | op :: rest, pc, 0 =>
    match decode (op :: rest) with
    | some (i, len) =>
      decide (t.get pc = some (i, len)) && decide (i = .jumpdest → op = 0x5b) && pieceOk t rest (pc + 1) (len - 1)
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
  -- A loop's positive remaining count has already been decremented.
  | .pred k =>
    match c.node x with
    | some (.op .sub [a, b]) =>
      match c.node a, c.node b with
      | some (.wvar j), some (.num 1) => j == k && decide (a < x ∧ b < x)
      | _, _ => false
    | _ => false
  | _ => false

/-- Where a write the checker remembers lies. -/
inductive Place where
  /-- At this offset. -/
  | lit (off : Nat)
  /-- `off` past parameter `k`, which is at least `lo`: where a function
      writes what it was told to write at an address. -/
  | past (k off lo : Nat)
  /-- At this offset, and only where bit node `bit` has the value `value`:
      one of the two places of a write whose offset the bit chooses. -/
  | when (bit value off : Nat)
  /-- At this offset, a write that was made and is no longer known: what a
      function that was called wrote. Nothing is found where it reaches,
      and what it reaches hides the older writes there, which may have
      been written over. -/
  | gone (off : Nat)
  /-- Region `j`: the words of an array, from an address that is at
      least `lo`, where region 0 starts. A read or a write at a literal
      offset below `lo` passes it by; the rules for regions (`carr`)
      read and write it. -/
  | region (j lo : Nat)
  deriving DecidableEq

/-- A write the checker remembers: from `place` on lie `len` bytes of the
    word tagged `tag`, from its byte `start` on, byte 0 being the most
    significant. -/
structure Seg where
  place : Place
  len : Nat
  tag : Tag
  start : Nat
  deriving DecidableEq

/-- A whole word at an offset. -/
abbrev Seg.word (off : Nat) (t : Tag) : Seg := ⟨.lit off, 32, t, 0⟩

/-- What is known of where a write lies. -/
inductive Reach where
  /-- At this offset. -/
  | here (off : Nat)
  /-- At this offset, or not made. -/
  | maybe (off : Nat)
  /-- Not made. -/
  | absent
  /-- At some offset that is at least this. -/
  | above (off : Nat)

/-- What a read may be told: the value of a bit node, or of a parameter
    that is an address. -/
inductive Given where
  | bit (node value : Nat)
  | base (k value : Nat)
  deriving DecidableEq

/-- What is known of a place, with what the read is told. A bit's value
    says which of its two places a write lies at; a parameter's says the
    offset of a write past it, which is else known only to lie at or above
    the parameter's lower bound. -/
def Place.reach (asm : Option Given) : Place → Reach
  | .lit off => .here off
  | .past k off lo =>
    match asm with
    | some (.base k' a) => if k' = k then .here (a + off) else .above (lo + off)
    | _ => .above (lo + off)
  | .when b v off =>
    match asm with
    | some (.bit b' v') => if b' = b then (if v' = v then .here off else .absent) else .maybe off
    | _ => .maybe off
  | .gone off => .maybe off
  | .region _ lo => .above lo

/-- The tag of the word whose byte lies at offset `k`, and which byte of it:
    from the latest write that reaches `k`. Nothing where that write may
    not have been made, or none is known to reach there. -/
def byteTag (asm : Option Given) : List Seg → Nat → Option (Tag × Nat)
  | [], _ => none
  | w :: ws, k =>
    match w.place.reach asm with
    | .here off => if off ≤ k ∧ k < off + w.len then some (w.tag, w.start + (k - off)) else byteTag asm ws k
    | .maybe off => if off ≤ k ∧ k < off + w.len then none else byteTag asm ws k
    | .absent => byteTag asm ws k
    | .above off => if k < off then byteTag asm ws k else none

/-- The tag of the word at offset `o`: the latest write that reaches any of
    its 32 bytes is a whole word written there. -/
def wordTag (asm : Option Given) : List Seg → Nat → Option Tag
  | [], _ => none
  | w :: ws, o =>
    match w.place.reach asm with
    | .here off =>
      if off = o ∧ w.len = 32 ∧ w.start = 0 then some w.tag
      else if o + 32 ≤ off ∨ off + w.len ≤ o then wordTag asm ws o
      else none
    | .maybe off => if o + 32 ≤ off ∨ off + w.len ≤ o then wordTag asm ws o else none
    | .absent => wordTag asm ws o
    | .above off => if o + 32 ≤ off then wordTag asm ws o else none

/-- The same with no bit's value given: as the old list of words was read. -/
abbrev lookupWord (mem : List Seg) (o : Nat) : Option Tag := wordTag none mem o

structure CState where
  pc : Nat
  tags : List Tag
  mem : List Seg
  deriving DecidableEq

inductive CStep where
  /-- The state after the instruction, and the witness left. -/
  | next (s : CState) (w : List Nat)
  | done
  | fail

/-- The words from `off` on are exactly the output nodes. -/
def checkOuts (μ : Nat) (c : Ctx) (mem : List Seg) : Nat → List Nat → Bool
  | _, [] => true
  | off, o :: os =>
    match lookupWord mem off with
    | some t => exactIs μ c t o && checkOuts μ c mem (off + 32) os
    | none => false

/-- CODECOPY on tags: each word of the code is a literal, its bytes read as
    memory reads them. -/
def copyTags (src : List Nat) (dest : Nat) : Nat → List Seg → List Seg
  | 0, mem => mem
  | n + 1, mem => copyTags (drop 32 src) (dest + 32) n (Seg.word dest (.lit (loadWord (fun k => src.getD k 0) 0)) :: mem)

/-- A jump to `d` lands on a JUMPDEST. -/
def Ctx.dest (c : Ctx) (d : Nat) : Bool :=
  match c.instr d with
  | some (.jumpdest, _) => true
  | _ => false

/-- Memory holds entry `i` of `table` as a literal at `base + 32 * i`, and the
    entry is below p. -/
def holdsEntry (μ : Nat) (mem : List Seg) (base : Nat) (table : List Nat) (i : Nat) : Bool :=
  decide (lookupWord mem (base + 32 * i) = some (.lit (nth table i))) && decide (nth table i < μ)

/-- The same for every entry from 0 to `n`. -/
def holdsTable (μ : Nat) (mem : List Seg) (base : Nat) (table : List Nat) : Nat → Bool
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
  -- A number added to an address past a parameter: further past it.
  | .add, .lit b :: .base k off lo hi :: t, _ =>
    if hi + (off + b) ≤ W then some (⟨next, .base k (off + b) lo hi :: t, s.mem⟩, w) else none
  | .add, .base k off lo hi :: .lit b :: t, _ =>
    if hi + (off + b) ≤ W then some (⟨next, .base k (off + b) lo hi :: t, s.mem⟩, w) else none
  | _, _, _ => none

/-- The instruction of an `Op`. -/
def instrOf : Op → Instr
  | .add => .add | .mul => .mul | .sub => .sub | .div => .div | .sdiv => .sdiv
  | .mod => .mod | .smod => .smod | .addmod => .addmod | .mulmod => .mulmod | .exp => .exp
  | .lt => .lt | .slt => .slt | .eq => .eq | .iszero => .iszero | .and => .and | .or => .or
  | .xor => .xor | .not => .not | .clz => .clz | .shl => .shl | .shr => .shr | .sar => .sar | .byte => .byte

/-- Whether the instruction gives the same word with its first two taken in
    the other order. -/
def _root_.Adder.Op.comm : Op → Bool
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
      if args.length = o.arity ∧ allBelowB r args = true ∧
          ((i = instrOf o ∧ (exactAll μ c s.tags args = true ∨
            (o.comm = true ∧ exactAll μ c s.tags (swap2 args) = true))) ∨
           (((o = .lt ∧ i = .gt) ∨ (o = .slt ∧ i = .sgt)) ∧
            exactAll μ c s.tags (swap2 args) = true)) then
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

/-- Node `r` is a comparison or an ISZERO. -/
def isTest (c : Ctx) (r : Nat) : Bool :=
  match c.node r with
  | some (.op o args) =>
    allBelowB r args &&
      match o, args with
      | .lt, [_, _] => true
      | .slt, [_, _] => true
      | .eq, [_, _] => true
      | .iszero, [_] => true
      | _, _ => false
  | _ => false

/-- Node `r` is 0 or 1 whatever it is computed from: a comparison, an ISZERO,
    an AND with the number 1, or an AND of two of the first. -/
def isBit (c : Ctx) (r : Nat) : Bool :=
  match c.node r with
  | some (.op o args) =>
    allBelowB r args &&
      match o, args with
      | .lt, [_, _] => true
      | .slt, [_, _] => true
      | .eq, [_, _] => true
      | .iszero, [_] => true
      | .and, [x, y] => isNum c x 1 || isNum c y 1 || (isTest c x && isTest c y)
      | .or, [x, y] => isTest c x && isTest c y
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
    match c.node o, lookupWord s.mem 0, lookupWord s.mem 32, c.node m0, c.node m1 with
    | some (.op .shl [k, b]), some t0, some t1, some (.ite b0 x0 y0), some (.ite b1 x1 y1) =>
      if k < o ∧ b < o ∧ isNum c k 5 = true ∧ isBit c b = true ∧
          b0 = b ∧ b < m0 ∧ x0 < m0 ∧ y0 < m0 ∧ exactIs μ c t0 x0 = true ∧ exactIs μ c v y0 = true ∧
          b1 = b ∧ b < m1 ∧ x1 < m1 ∧ y1 < m1 ∧ exactIs μ c v x1 = true ∧ exactIs μ c t1 y1 = true then
        some (⟨next, ts, Seg.word 0 (.is m0) :: Seg.word 32 (.is m1) :: s.mem⟩, w')
      else none
    | _, _, _, _, _ => none
  | _, _, _ => none

def mapOpt (f : Nat → Option Nat) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match f x, mapOpt f xs with
    | some y, some ys => some (y :: ys)
    | _, _ => none

/-- The value of node `p` where node `b` has the value `v`, if `p` is made
    of `b` and numbers by instructions alone. `fuel` bounds the depth. -/
def evalAt (c : Ctx) (b v : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, p =>
    if p = b then some v
    else
      match c.node p with
      | some (.num k) => some k
      | some (.op o args) =>
        if args.length = o.arity ∧ allBelowB p args = true then
          match mapOpt (evalAt c b v fuel) args with
          | some vals => some (o.eval vals)
          | none => none
        else none
      | _ => none

/-- Where a write at the offset tagged `t` lies: at a literal, at one of
    two offsets that a bit chooses, or past a parameter. For the second the
    witness names the bit node, and the offset must be exactly a node that
    comes to a number for each value of the bit. -/
def placesOf (c : Ctx) (t : Tag) (w : List Nat) : Option (List Place × List Nat) :=
  match t, w with
  | .lit o, _ => some ([.lit o], w)
  | .is p, b :: w' =>
    match evalAt c b 0 (p + 1) p, evalAt c b 1 (p + 1) p with
    | some c0, some c1 => if isBit c b = true then some ([.when b 0 c0, .when b 1 c1], w') else none
    | _, _ => none
  | .base k off lo _, _ => some ([.past k off lo], w)
  | _, _ => none

/-- The same write at each place it may lie. -/
def segsAt (len : Nat) (t : Tag) (start : Nat) : List Place → List Seg
  | [] => []
  | p :: ps => ⟨p, len, t, start⟩ :: segsAt len t start ps

/-- The tag of the calldata word at the offset tagged `t`: a literal offset
    names it, and for an offset that is exactly node `x` the witness names
    the `read` of `x`. -/
def dataTag (μ : Nat) (c : Ctx) (t : Tag) (w : List Nat) : Option (Tag × List Nat) :=
  match t, w with
  | .lit off, _ => some (.word off, w)
  | _, r :: w' =>
    match c.node r with
    | some (.read x) => if x < r ∧ exactIs μ c t x = true then some (.is r, w') else none
    | _ => none
  | _, [] => none

/-- Node `x` where a bit's value is given: the arm an `ite` on that bit takes. -/
def armOf (c : Ctx) (asm : Option Given) (x : Nat) : Nat :=
  match asm, c.node x with
  | some (.bit b v), some (.ite b' y z) => if b' = b ∧ b < x ∧ y < x ∧ z < x then (if v = 0 then z else y) else x
  | _, _ => x

/-- Find a contiguous run starting at o. A newer write to the right
    clips the exclusive end, even if that write is only possible. -/
def spanTag (asm : Option Given) (o : Nat) : List Seg → Nat → Option (Tag × Nat × Nat)
  | [], _ => none
  | w :: ws, stop =>
    match w.place.reach asm with
    | .here a =>
      if a ≤ o ∧ o < a + w.len then some (w.tag, w.start + (o - a), min stop (a + w.len) - o)
      else spanTag asm o ws (if o < a then min stop a else stop)
    | .maybe a =>
      if a ≤ o ∧ o < a + w.len then none
      else spanTag asm o ws (if o < a then min stop a else stop)
    | .absent => spanTag asm o ws stop
    | .above a => if o < a then spanTag asm o ws (min stop a) else none

/-- Each successful lookup consumes at least one byte. Fuel keeps the
    recursion structural even for a cut assembled from individual bytes. -/
def checkSpans (μ : Nat) (c : Ctx) (asm : Option Given) (mem : List Seg) (x : Nat) :
    Nat → Nat → Nat → Nat → Bool
  | _, _, _, 0 => true
  | 0, _, _, _ + 1 => false
  | fuel + 1, o, f, n + 1 =>
    match spanTag asm o mem (o + (n + 1)) with
    | some (t, i, k) => i == f && exactIs μ c t x &&
        checkSpans μ c asm mem x fuel (o + k) (f + k) (n + 1 - k)
    | none => false

def checkBytes (μ : Nat) (c : Ctx) (asm : Option Given) (mem : List Seg) (x o f n : Nat) : Bool :=
  checkSpans μ c asm mem x n o f n

/-- Memory from `o` on holds the bytes the cuts name of the nodes `xs`, one
    node's after another's. -/
def checkParts (μ : Nat) (c : Ctx) (asm : Option Given) (mem : List Seg) : Nat → List Nat → List (Nat × Nat) → Bool
  | _, [], [] => true
  | o, x :: xs, (f, n) :: cuts =>
    decide (f + n ≤ 32) && checkBytes μ c asm mem (armOf c asm x) o f n && checkParts μ c asm mem (o + n) xs cuts
  | _, _, _ => false

def cutsLen : List (Nat × Nat) → Nat
  | [] => 0
  | (_, n) :: cuts => n + cutsLen cuts

/-- `checkParts` with no bit's value given, where `bw` is 0, or for each
    value of bit node `bw - 1`. -/
def hashOk (μ : Nat) (c : Ctx) (mem : List Seg) (o : Nat) (args : List Nat) (cuts : List (Nat × Nat)) : Nat → Bool
  | 0 => checkParts μ c none mem o args cuts
  | b + 1 =>
    isBit c b && checkParts μ c (some (.bit b 0)) mem o args cuts && checkParts μ c (some (.bit b 1)) mem o args cuts

/-- What the witness gives after a `hash` node `r`, as `hashOk` takes it: no
    bit where it names `r` again, else that bit node. -/
def bitOf (r bw : Nat) : Nat := if bw = r then 0 else bw + 1

/-- `f v`, `f (v + 1)`, ...: `n` of them. -/
def wayVals (f : Nat → Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | v, n + 1 => f v :: wayVals f (v + 1) n

/-- How many values of node `sel` a jump by it tells apart: 33, the
    indices 0 to 31 and what lies past them; or, where the node is an AND
    with a number below 32, which it is then at most, that number and
    one. -/
def waysOf (c : Ctx) (sel : Nat) : Nat :=
  match c.node sel with
  | some (.op .and [a, b]) =>
    if a < sel ∧ b < sel then
      match c.node b with
      | some (.num m) => if m < 32 then m + 1 else 33
      | _ =>
        match c.node a with
        | some (.num m) => if m < 32 then m + 1 else 33
        | _ => 33
    else 33
  | _ => 33

/-- Recognize the right shift of a particular word by a literal. -/
def rightShift (c : Ctx) (i : Nat) : Option (Nat × Nat) :=
  match c.node i with
  | some (.op .shr [k, x]) =>
    match c.node k with
    | some (.num n) => if k < i ∧ x < i ∧ n < 256 then some (x,n) else none
    | _ => none
  | _ => none

/-- (x >>> a) AND (m <<< d) is the selector ((x >>> (a+d)) AND m)
    scaled by the distance between successive jump destinations. -/
def wayStride (c : Ctx) (sel r mask : Nat) : Option Nat :=
  match c.node sel with
  | some (.op .and [s, k]) =>
    match c.node k, rightShift c s, rightShift c r with
    | some (.num m), some (x,b), some (y,a) =>
      if s < sel ∧ k < sel ∧ m < 32 ∧ x = y ∧ a ≤ b ∧ mask = m <<< (b-a) ∧ mask < W then
        some (b-a)
      else none
    | _, _, _ => none
  | _ => none

/-- A word that is one of a few, by a node (`Tag.way`).
    BYTE of a literal at an index that is exactly node `sel`, which the
    witness names: the literal's byte for each index from 0 to 31, and
    for every index past them 0, which is what BYTE leaves there, so the
    node may be any word and nothing is asked of it. Where the node is an
    AND with a number below 32 the bytes up to that number are all there
    is (`waysOf`): the table need hold a place for those alone. ADD or SUB of a
    literal on top and such a word: the same of each of the few. So the
    place a JUMP goes to may be read from a table of bytes in the code,
    with no test of the node, and the checker knows the place for each of
    the node's values (`cways`). -/
def cway (μ : Nat) (c : Ctx) (i : Instr) (next : Nat) (s : CState) (w : List Nat) : Option (CState × List Nat) :=
  match i, s.tags, w with
  | .and, .lit mask :: .is r :: ts, sel :: w' =>
    match wayStride c sel r mask with
    | some d => some (⟨next, .way sel (wayVals (fun v => v <<< d) 0 (waysOf c sel)) :: ts, s.mem⟩, w')
    | none => none
  | .byte, t :: .lit x :: ts, sel :: w' =>
    if exactIs μ c t sel = true then
      some (⟨next, .way sel (wayVals (fun v => Op.byte.eval [v, x]) 0 (waysOf c sel)) :: ts, s.mem⟩, w')
    else none
  | .add, .lit b :: .way sel ds :: ts, _ => some (⟨next, .way sel (ds.map fun d => Op.add.eval [b, d]) :: ts, s.mem⟩, w)
  | .sub, .lit b :: .way sel ds :: ts, _ => some (⟨next, .way sel (ds.map fun d => Op.sub.eval [b, d]) :: ts, s.mem⟩, w)
  | _, _, _ => none

/-- The instructions on bytes of memory.
    MSTORE at an offset that a bit chooses or that lies past a parameter
    (`placesOf`), MSTORE8 and CALLDATACOPY of at
    most 32 bytes: each adds what it writes to the writes remembered, at
    the place or the two places `placesOf` gives. For a copy the witness
    names the calldata word first (`dataTag`), then the bit. A word stored must fit
    in 32 bytes, as at a literal offset.
    KECCAK256 of a `hash` node the witness names, over a literal stretch
    of memory: each byte there must be the byte the node's cuts name of a
    word that is exactly the node's argument. After the node the witness
    names the node again, or a bit node: then the check is made for each
    value of the bit, with every write that the bit places at its place for that
    value and every argument that is an `ite` on the bit read as its arm.
    Nothing for other instructions, nor for an MSTORE at a literal offset,
    which `cexec` knows. -/
def cbytes (μ : Nat) (c : Ctx) (i : Instr) (next : Nat) (s : CState) (w : List Nat) : Option (CState × List Nat) :=
  match i, s.tags with
  | .mstore, .is p :: v :: ts =>
    match placesOf c (.is p) w with
    | some (ps, w') => if bnd v < W then some (⟨next, ts, segsAt 32 v 0 ps ++ s.mem⟩, w') else none
    | none => none
  | .mstore, .base k off lo hi :: v :: ts =>
    match placesOf c (.base k off lo hi) w with
    | some (ps, w') => if bnd v < W then some (⟨next, ts, segsAt 32 v 0 ps ++ s.mem⟩, w') else none
    | none => none
  | .mstore8, d :: v :: ts =>
    match placesOf c d w with
    | some (ps, w') => some (⟨next, ts, segsAt 1 v 31 ps ++ s.mem⟩, w')
    | none => none
  | .cdcopy, d :: o :: .lit n :: ts =>
    match dataTag μ c o w with
    | some (t, w') =>
      match placesOf c d w' with
      | some (ps, w'') => if n ≤ 32 then some (⟨next, ts, segsAt n t 0 ps ++ s.mem⟩, w'') else none
      | none => none
    | none => none
  | .keccak, .lit o :: .lit len :: ts =>
    match w with
    | r :: bw :: w' =>
      match c.node r with
      | some (.hash args cuts) =>
        if len = cutsLen cuts ∧ allBelowB r args = true ∧
            hashOk μ c s.mem o args cuts (bitOf r bw) = true then
          some (⟨next, .is r :: ts, s.mem⟩, w')
        else none
      | _ => none
    | _ => none
  -- On a word computed from a node of few values: `cway` knows these.
  | _, _ => cway μ c i next s w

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
        match lookupWord s.mem o with
        | some v => .next ⟨next, v :: t, s.mem⟩ w
        | none => .fail
      else .fail
    | _ => .fail
  | .mstore =>
    match s.tags with
    -- The word is 32 bytes: one that might not fit would not be what memory then holds.
    | .lit o :: v :: t => if bnd v < W then .next ⟨next, t, Seg.word o v :: s.mem⟩ w else .fail
    | _ => .fail
  -- On bytes of memory: `cbytes` knows these.
  | .mstore8 => .fail
  | .cdcopy => .fail
  | .staticcall => .fail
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
  | .gt | .sgt | .clz | .mcopy | .extcodecopy => .fail
  | .slt => .fail
  | .sar => .fail
  | .exp => .fail
  | .byte => .fail
  | .ret =>
    match s.tags with
    | .lit o :: .lit len :: _ =>
      if o % 32 = 0 ∧ len = 32 * c.outs.length ∧ checkOuts μ c s.mem o c.outs = true then .done else .fail
    | _ => .fail

def rawStep (μ : Nat) (c : Ctx) (s : CState) (w : List Nat) : CStep :=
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
          | none =>
            match cbytes μ c i (s.pc + len) s w with
            | some (s', w') => .next s' w'
            | none => cexec μ c i (s.pc + len) s w
  | none => .fail

/-- Only a definite write can erase an older one. Keep partial
    overlaps and every conditional, unknown or region write. -/
def shadowed (a stop : Nat) (w : Seg) : Bool :=
  match w.place with
  | .lit b => decide (a ≤ b) && decide (b + w.len ≤ stop)
  | _ => false

/-- Compact the new prefix of writes before passing memory to the next
    instruction. The correctness argument works for any prefix length. -/
def compact : Nat → List Seg → List Seg
  | 0, ws => ws
  | _ + 1, [] => []
  | n + 1, w :: ws =>
    let rest := compact n ws
    match w.place with
    | .lit a => w :: rest.filter (fun v => !shadowed a (a + w.len) v)
    | _ => w :: rest

def writeCount (s : CState) : Option (Instr × Nat) → Nat
  | some (.mstore, _) => match s.tags with | .is _ :: _ => 2 | _ => 1
  | some (.mstore8, _) | some (.cdcopy, _) => 1
  | some (.codecopy, _) => match s.tags with | _ :: _ :: .lit n :: _ => n / 32 | _ => 0
  | _ => 0

def cstep (μ : Nat) (c : Ctx) (s : CState) (w : List Nat) : CStep :=
  match rawStep μ c s w with
  | .next t u =>
    match writeCount s (c.instr s.pc) with
    | 0 => .next t u
    | n + 1 => .next { t with mem := compact (n + 1) t.mem } u
  | other => other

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
def readLits (mem : List Seg) : Nat → Nat → Option (List Nat)
  | _, 0 => some []
  | off, n + 1 =>
    match lookupWord mem off, readLits mem (off + 32) n with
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

/-- A JUMP to a place that is one of a few, by node `sel`: the state at
    each, a JUMPDEST. The first is where the node is 0, the next where it
    is 1, and the last where it is that many or more. -/
def cways (c : Ctx) (s : CState) : Option (Nat × List CState) :=
  match c.instr s.pc, s.tags with
  | some (.jump, _), .way sel ds :: t =>
    if ds.all c.dest = true then some (sel, ds.map fun d => ⟨d, t, s.mem⟩) else none
  | _, _ => none

/-- `n` checked steps from `a` reach state `at_`, a JUMP by node `sel`,
    which leads to one of `states`. -/
def waysOk (μ : Nat) (c : Ctx) (n : Nat) (a at_ : CState) (sel : Nat) (states : List CState) (w : List Nat) : Bool :=
  match crun μ c n a w with
  | .at s => decide (s = at_) && decide (cways c at_ = some (sel, states))
  | _ => false

/-- Node `e` is whether node `sel` equals the number `k`. -/
def eqNum (c : Ctx) (e sel k : Nat) : Bool :=
  match c.node e with
  | some (.op .eq [a, b]) =>
    decide (a < e ∧ b < e) && ((a == sel && isNum c b k) || (b == sel && isNum c a k))
  | _ => false

/-- Each of the `n` bytes from `off` on that `small` finds, `big` finds the same. -/
def bytesSub (small big : List Seg) : Nat → Nat → Bool
  | _, 0 => true
  | off, n + 1 =>
    (match byteTag none small off with
      | some x => decide (byteTag none big off = some x)
      | none => true) && bytesSub small big (off + 1) n

/-- What `small` finds where its write `w` lies, `big` finds the same: the
    word at its offset, and each of its bytes unless the word is all of them. -/
def segSub (small big : List Seg) (w : Seg) : Bool :=
  match w.place with
  | .lit off =>
    match wordTag none small off with
    | some t => decide (wordTag none big off = some t) && (decide (w.len ≤ 32) || bytesSub small big off w.len)
    | none => bytesSub small big off w.len
  | _ => false

def allSub (small big : List Seg) : List Seg → Bool
  | [] => true
  | w :: ws => segSub small big w && allSub small big ws

/-- Every write of `small` is at a literal offset, and what `small` finds in
    memory `big` finds too: what `big` promises, `small` promises less of. -/
def memSub (small big : List Seg) : Bool := allSub small big small

def all2 {α β : Type} (p : α → β → Bool)
 : List α → List β → Bool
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

/-- State `a`, read as state `b` on such a path. The joined state may
    remember less of memory: the two sides need not have written the same. -/
def chooseOk (μ : Nat) (c : Ctx) (x : Nat) (nz : Bool) (a b : CState) : Bool :=
  decide (b.pc = a.pc) && all2 (slotChoose μ c x nz) b.tags a.tags && (decide (b.mem = a.mem) || memSub b.mem a.mem)

/-- Within `n` steps from state `a` the checker meets an instruction it refuses. -/
def refused (μ : Nat) (c : Ctx) (n : Nat) (a : CState) (w : List Nat) : Bool :=
  match crun μ c n a w with
  | .fail => true
  | _ => false

/-! ### Arrays in regions of memory

An array of the kernel lies in a region: entry i is the word at the
region's start plus 32 i. Where a region starts is no node; a word on
the stack is tagged as that address (`addr`), and the code reaches an
entry by SHL by 5 of its index, ADD of the start, and MUL by the test
that the index is below the array's length. Where the test fails the
address is 0: a read finds word 0 of memory, which must be the literal
0, and a write stores 0 there. What a region holds is a write
remembered like any other, the latest first; a store adds one.
One CALLDATACOPY over all of a region adds one too (`acopy`).

These rules are tried where the others refuse (`astep`), so nothing a
check without regions accepts is changed. -/

/-- What region `j` holds and where region 0 starts: its latest write,
    every write since being at a literal offset below the regions, known
    or no longer, or another region's. `hi` is how far those reach. -/
def regionAt (j : Nat) : List Seg → Nat → Option (Nat × Tag)
  | [], _ => none
  | w :: ws, hi =>
    match w.place with
    | .region k lo => cond (Nat.beq k j) (if hi ≤ lo then some (lo, w.tag) else none) (regionAt j ws hi)
    | .lit off => regionAt j ws (max hi (off + w.len))
    | .gone off => regionAt j ws (max hi (off + w.len))
    | _ => none

/-- The array node that array node `a` has the length of: through each
    `aset`, and through an `aite` of two arrays that come to the same. -/
def aroot (c : Ctx) : Nat → Nat → Nat
  | 0, a => a
  | fuel + 1, a =>
    match c.node a with
    | some (.aset b i v) => if b < a ∧ i < a ∧ v < a then aroot c fuel b else a
    | some (.aite t x y) =>
      if t < a ∧ x < a ∧ y < a ∧ (isNum c t 1 = true ∨ aroot c fuel x = aroot c fuel y) then aroot c fuel x else a
    | some (.acopy b off) => if b < a ∧ off < a then aroot c fuel b else a
    | _ => a

/-- Two independent allocations may share a size computation. Their
    contents and ownership remain independent. -/
def commonSize (c : Ctx) (a b : Nat) : Bool :=
  let l := aroot c (a+1) a
  let r := aroot c (b+1) b
  match c.node l, c.node r with
  | some (.anew n z), some (.anew m w) => decide (n = m ∧ n < l ∧ z < l ∧ m < r ∧ w < r)
  | _, _ => false

/-- Array nodes `a` and `b` have the same number of entries. -/
def sameLen (c : Ctx) (a b : Nat) : Bool := Nat.beq (aroot c (a + 1) a) (aroot c (b + 1) b) || commonSize c a b

/-- The word tagged `t` is the number of entries of array node `a`: it
    is tagged so, also where `a` was made as long as the array the tag
    names; or `a` was made with as many entries as a node the word is
    exactly. -/
def lenIs (μ : Nat) (c : Ctx) (t : Tag) (a : Nat) : Bool :=
  match t with
  | .len b =>
    sameLen c a b ||
      (match c.node (aroot c (a + 1) a) with
        | some (.anew n v) =>
          decide (n < aroot c (a + 1) a ∧ v < aroot c (a + 1) a) &&
            (match c.node n with
              | some (.alen b') => decide (b' < n) && sameLen c b' b
              | _ => false)
        | _ => false)
  | _ =>
    match c.node (aroot c (a + 1) a) with
    | some (.anew n v) => decide (n < aroot c (a + 1) a ∧ v < aroot c (a + 1) a) && exactIs μ c t n
    | _ => false

/-- Node `n` is at least the number of entries of array node `a`: its
    `alen`, or what it was made with. -/
def lenNode (c : Ctx) (n a : Nat) : Bool :=
  (match c.node n with
    | some (.alen b) => decide (b < n) && sameLen c a b
    | _ => false) ||
  (match c.node (aroot c (a + 1) a) with
    | some (.anew n' v) => decide (n' < aroot c (a + 1) a ∧ v < aroot c (a + 1) a) && Nat.beq n' n
    | _ => false)

/-- The region whose start the word tagged `t` is: tagged so, or the
    literal at which region 0 starts. -/
def baseOf (mem : List Seg) (t : Tag) : Option Nat :=
  match t with
  | .addr j => some j
  | .lit b =>
    match regionAt 0 mem 0 with
    | some (lo, _) => if lo = b then some 0 else none
    | none => none
  | _ => none

/-- Region `j` holds an array with as many entries as array node `a`. -/
def holdsLen (c : Ctx) (mem : List Seg) (j a : Nat) : Bool :=
  match regionAt j mem 0 with
  | some (_, .arr a') => sameLen c a a'
  | _ => false

/-- Node `r` is array `a` with entry `x` set to `y`: where node `t` is
    not zero, if there is one, and `a` itself elsewhere. -/
def setIs (c : Ctx) (r : Nat) (t : Option Nat) (a x y : Nat) : Bool :=
  match t, c.node r with
  | none, some (.aset a' x' y') =>
    Nat.beq a' a && Nat.beq x' x && Nat.beq y' y && decide (a < r ∧ x < r ∧ y < r)
  | some tt, some (.aite t' s e) =>
    (match c.node s with
      | some (.aset a' x' y') =>
        Nat.beq a' a && Nat.beq x' x && Nat.beq y' y && decide (a < s ∧ x < s ∧ y < s)
      | _ => false) && Nat.beq t' tt && Nat.beq e a && decide (tt < r ∧ s < r ∧ a < r)
  | _, _ => false

/-- An address and the test of its index, multiplied. -/
def cguard (c : Ctx) (next : Nat) (s : CState) (w : List Nat) (x a : Nat) (tt : Option Nat) (j x' : Nat)
    (t : List Tag) : Option (CState × List Nat) :=
  if x' = x ∧ holdsLen c s.mem j a = true then some (⟨next, .guarded j x a tt :: t, s.mem⟩, w) else none

/-- A word and the test of an index, multiplied: the witness names the
    node the word is. -/
def cmask (μ : Nat) (c : Ctx) (next : Nat) (s : CState) (w : List Nat) (x a : Nat) (tt : Option Nat) (ty : Tag)
    (t : List Tag) : Option (CState × List Nat) :=
  match w with
  | y :: w' => if exactIs μ c ty y = true then some (⟨next, .masked x a tt y :: t, s.mem⟩, w') else none
  | [] => none

/-- A test of an index and a test that is 0 or 1, joined by AND. -/
def ctest (c : Ctx) (next : Nat) (s : CState) (w : List Nat) (x a tt : Nat) (t : List Tag) :
    Option (CState × List Nat) :=
  if isBit c tt = true then some (⟨next, .inside x a (some tt) :: t, s.mem⟩, w) else none

/-- A start and 32 times an index or a length, added: an entry's
    address, or the start of the next region. -/
def cplus (c : Ctx) (next : Nat) (s : CState) (w : List Nat) (tb o : Tag) (t : List Tag) :
    Option (CState × List Nat) :=
  match baseOf s.mem tb, o with
  | some j, .off x => some (⟨next, .entry j x :: t, s.mem⟩, w)
  | some j, .size a => if holdsLen c s.mem j a = true then some (⟨next, .addr (j + 1) :: t, s.mem⟩, w) else none
  | _, _ => none

/-- The instructions on a region. -/
def carr (μ : Nat) (c : Ctx) (i : Instr) (next : Nat) (s : CState) (w : List Nat) : Option (CState × List Nat) :=
  match i with
  -- An index below a length: the witness names the index and the array.
  | .lt =>
    (match s.tags, w with
      | tx :: tn :: t, x :: a :: w' =>
        if exactIs μ c tx x = true ∧ lenIs μ c tn a = true then some (⟨next, .inside x a none :: t, s.mem⟩, w')
        else none
      | _, _ => none)
  | .gt =>
    (match s.tags, w with
      | tn :: tx :: t, x :: a :: w' =>
        if exactIs μ c tx x = true ∧ lenIs μ c tn a = true then some (⟨next, .inside x a none :: t, s.mem⟩, w')
        else none
      | _, _ => none)
  | .and =>
    (match s.tags with
      | .is tt :: .inside x a none :: t => ctest c next s w x a tt t
      | .inside x a none :: .is tt :: t => ctest c next s w x a tt t
      | _ => none)
  -- By 5: of a length where the witness names an array, of an index
  -- where it names the node the word is. A literal is `cexec`'s. A
  -- word that is the node an array was made as long as is a length
  -- too, where the witness names that array (`lenIs`).
  | .shl =>
    (match s.tags, w with
      | .lit sh :: tn :: t, a :: w' =>
        if sh = 5 then
          match tn with
          | .lit _ => none
          | .len b => if sameLen c a b = true then some (⟨next, .size a :: t, s.mem⟩, w') else none
          | _ =>
            if lenIs μ c tn a = true then some (⟨next, .size a :: t, s.mem⟩, w')
            else if exactIs μ c tn a = true then some (⟨next, .off a :: t, s.mem⟩, w') else none
        else none
      | _, _ => none)
  | .add =>
    (match s.tags with
      | .off x :: tb :: t => cplus c next s w tb (.off x) t
      | .size a :: tb :: t => cplus c next s w tb (.size a) t
      | tb :: .off x :: t => cplus c next s w tb (.off x) t
      | tb :: .size a :: t => cplus c next s w tb (.size a) t
      | _ => none)
  | .mul =>
    (match s.tags with
      | .inside x a tt :: .entry j x' :: t => cguard c next s w x a tt j x' t
      | .entry j x' :: .inside x a tt :: t => cguard c next s w x a tt j x' t
      | .inside x a tt :: ty :: t => cmask μ c next s w x a tt ty t
      | ty :: .inside x a tt :: t => cmask μ c next s w x a tt ty t
      | _ => none)
  -- The witness names the `aget`. A test besides the index's is
  -- refused: where it fails the word read is 0 and the entry is not.
  | .mload =>
    (match s.tags, w with
      | .guarded j x a none :: t, r :: w' =>
        (match regionAt j s.mem 0, c.node r, lookupWord s.mem 0 with
          | some (_, .arr a'), some (.aget a'' x'), some (.lit 0) =>
            if a'' = a' ∧ x' = x ∧ a' < r ∧ x < r ∧ sameLen c a a' = true then
              some (⟨next, .is r :: t, s.mem⟩, w')
            else none
          | _, _, _ => none)
      | _, _ => none)
  -- The witness names the array the region then holds.
  | .mstore =>
    (match s.tags, w with
      | .guarded j x a tt :: .masked x' a2 tt' y :: t, r :: w' =>
        (match regionAt j s.mem 0, lookupWord s.mem 0 with
          | some (lo, .arr a'), some (.lit 0) =>
            if x' = x ∧ a2 = a ∧ tt' = tt ∧ sameLen c a a' = true ∧ setIs c r tt a' x y = true then
              some (⟨next, t, ⟨.region j lo, 0, .arr r, 0⟩ :: s.mem⟩, w')
            else none
          | _, _ => none)
      | _, _ => none)
  -- Of every entry of a region: the witness names the `hashOf`.
  | .keccak =>
    (match s.tags, w with
      | tb :: .size a :: t, r :: w' =>
        (match baseOf s.mem tb, c.node r with
          | some j, some (.hashOf [.arr a' st cnt wd]) =>
            (match regionAt j s.mem 0 with
              | some (_, .arr a'') =>
                if a'' = a' ∧ wd = 32 ∧ a' < r ∧ st < r ∧ cnt < r ∧ sameLen c a a' = true ∧ isNum c st 0 = true ∧
                    lenNode c cnt a' = true then
                  some (⟨next, .is r :: t, s.mem⟩, w')
                else none
              | _ => none)
          | _, _ => none)
      | _, _ => none)
  -- Of every word of a region, from the call's data at a literal
  -- offset: the witness names the `acopy`. The length is 32 times a
  -- node that is how many entries the region's array has, or the size
  -- of an array as long as it.
  | .cdcopy =>
    (match s.tags, w with
      | td :: .lit o :: .off x :: t, r :: w' =>
        (match baseOf s.mem td, c.node r with
          | some j, some (.acopy a' on) =>
            (match regionAt j s.mem 0 with
              | some (lo, .arr a'') =>
                if a'' = a' ∧ a' < r ∧ on < r ∧ o < 2 ^ 32 ∧ isNum c on o = true ∧ lenNode c x a' = true then
                  some (⟨next, t, ⟨.region j lo, 0, .arr r, 0⟩ :: s.mem⟩, w')
                else none
              | _ => none)
          | _, _ => none)
      | td :: .lit o :: .size a :: t, r :: w' =>
        (match baseOf s.mem td, c.node r with
          | some j, some (.acopy a' on) =>
            (match regionAt j s.mem 0 with
              | some (lo, .arr a'') =>
                if a'' = a' ∧ a' < r ∧ on < r ∧ o < 2 ^ 32 ∧ isNum c on o = true ∧ sameLen c a a' = true then
                  some (⟨next, t, ⟨.region j lo, 0, .arr r, 0⟩ :: s.mem⟩, w')
                else none
              | _ => none)
          | _, _ => none)
      | td :: .lit o :: .lit bytes :: t, r :: w' =>
        (match baseOf s.mem td, c.node r with
          | some j, some (.acopy a' on) =>
            (match regionAt j s.mem 0 with
              | some (lo, .arr a'') =>
                if a'' = a' ∧ a' < r ∧ on < r ∧ o < 2 ^ 32 ∧ isNum c on o = true ∧
                    bytes = 32 * (bytes / 32) % W ∧ lenIs μ c (.lit (bytes / 32)) a' = true then
                  some (⟨next, t, ⟨.region j lo, 0, .arr r, 0⟩ :: s.mem⟩, w')
                else none
              | _ => none)
          | _, _ => none)
      | _, _ => none)
  | _ => none

/-- A step: as `cstep`, and where that refuses, by the rules for regions. -/
def astep (μ : Nat) (c : Ctx) (s : CState) (w : List Nat) : CStep :=
  match cstep μ c s w with
  | .fail =>
    (match c.instr s.pc with
      | some (i, len) =>
        (match carr μ c i (s.pc + len) s w with
          | some (s', w') => .next s' w'
          | none => .fail)
      | none => .fail)
  | r => r

def arun (μ : Nat) (c : Ctx) : Nat → CState → List Nat → CRun
  | 0, s, _ => .at s
  | n + 1, s, w =>
    match astep μ c s w with
    | .next s' w' => arun μ c n s' w'
    | .done => .done
    | .fail => .fail

/-- `segOk`, `lastOk`, `revertOk`, `forkOk`, `forkValOk` and `refused`
    with the rules for regions. -/
def asegOk (μ : Nat) (c : Ctx) (n : Nat) (a b : CState) (w : List Nat) : Bool :=
  match arun μ c n a w with
  | .at s => decide (s = b)
  | _ => false

def alastOk (μ : Nat) (c : Ctx) (n : Nat) (a : CState) (w : List Nat) : Bool :=
  match arun μ c n a w with
  | .done => true
  | _ => false

def arevertOk (μ : Nat) (c : Ctx) (n : Nat) (a : CState) (w : List Nat) (data : List Nat) : Bool :=
  match arun μ c n a w with
  | .at s => decide (crevert c s = some data)
  | _ => false

def aforkOk (μ : Nat) (c : Ctx) (n : Nat) (a : CState) (k : Nat) (taken fall : CState) (w : List Nat) : Bool :=
  match arun μ c n a w with
  | .at s =>
    match cfork c k s with
    | some (t, f) => decide (t = taken) && decide (f = fall)
    | none => false
  | _ => false

def aforkValOk (μ : Nat) (c : Ctx) (n : Nat) (a : CState) (x : Nat) (taken fall : CState) (w : List Nat) : Bool :=
  match arun μ c n a w with
  | .at s =>
    match cforkVal μ c x s with
    | some (t, f) => decide (t = taken) && decide (f = fall)
    | none => false
  | _ => false

/-! ### An entry read or written with no test

Where an index is known to be below its array's length, the code reads
or writes at the entry's address as it is (`entry`): no test, no word 0.
What is known is given to the check, as a bit's value is to a read
(`Given`): pairs of an index node and an array node. The state does not
carry them; the rule that joins the segment owes each (`Facts.lean`).

These rules are tried where those above refuse (`fstep`), and an access
whose index is not given stays the tested one. -/

/-- Node `x` is given as below the length of an array as long as array
    node `a`. -/
def givenIn (c : Ctx) : List (Nat × Nat) → Nat → Nat → Bool
  | [], _, _ => false
  | (x', a') :: F, x, a => (Nat.beq x' x && sameLen c a' a) || givenIn c F x a

/-- A read and a write at an entry's address, the index given as inside. -/
def farr (μ : Nat) (c : Ctx) (F : List (Nat × Nat)) (i : Instr) (next : Nat) (s : CState) (w : List Nat) :
    Option (CState × List Nat) :=
  match i with
  -- The witness names the `aget`.
  | .mload =>
    (match s.tags, w with
      | .entry j x :: t, r :: w' =>
        (match regionAt j s.mem 0, c.node r with
          | some (_, .arr a'), some (.aget a'' x') =>
            if a'' = a' ∧ x' = x ∧ a' < r ∧ x < r ∧ givenIn c F x a' = true then
              some (⟨next, .is r :: t, s.mem⟩, w')
            else none
          | _, _ => none)
      | _, _ => none)
  -- The witness names the array the region then holds, and the node
  -- the word stored is.
  | .mstore =>
    (match s.tags, w with
      | .entry j x :: ty :: t, r :: y :: w' =>
        (match regionAt j s.mem 0 with
          | some (lo, .arr a') =>
            if exactIs μ c ty y = true ∧ setIs c r none a' x y = true ∧ givenIn c F x a' = true then
              some (⟨next, t, ⟨.region j lo, 0, .arr r, 0⟩ :: s.mem⟩, w')
            else none
          | _ => none)
      | _, _ => none)
  | _ => none

/-- A step: as `astep`, and where that refuses, by the two rules above. -/
def fstep (μ : Nat) (c : Ctx) (F : List (Nat × Nat)) (s : CState) (w : List Nat) : CStep :=
  match astep μ c s w with
  | .fail =>
    (match c.instr s.pc with
      | some (i, len) =>
        (match farr μ c F i (s.pc + len) s w with
          | some (s', w') => .next s' w'
          | none => .fail)
      | none => .fail)
  | r => r

def frun (μ : Nat) (c : Ctx) (F : List (Nat × Nat)) : Nat → CState → List Nat → CRun
  | 0, s, _ => .at s
  | n + 1, s, w =>
    match fstep μ c F s w with
    | .next s' w' => frun μ c F n s' w'
    | .done => .done
    | .fail => .fail

/-- `asegOk`, given `F`. A segment that ends in a fork, a return or a
    revert is cut before it, and that end checked as it was. -/
def fsegOk (μ : Nat) (c : Ctx) (F : List (Nat × Nat)) (n : Nat) (a b : CState) (w : List Nat) : Bool :=
  match frun μ c F n a w with
  | .at s => decide (s = b)
  | _ => false

end Adder.Kernel
