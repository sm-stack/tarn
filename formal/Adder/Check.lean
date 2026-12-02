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
def exactIs (c : Ctx) (t : Tag) (x : Nat) : Bool :=
  match t with
  | .is i => i == x
  | .val i b => i == x && decide (b < P)
  | .word o =>
    match c.node x with
    | some (.word o') => o' == o
    | _ => false
  | .lit k =>
    match c.node x with
    | some (.num k') => k' == k && decide (k < W)
    -- A field constant below p is its own residue.
    | some (.const k') => k' == k && decide (k < P)
    | _ => false
  | _ => false

/-- Node `x` is some word read as a field element, and the tagged word is exactly that word. -/
def viaWord (c : Ctx) (t : Tag) (x : Nat) : Bool :=
  match c.node x with
  | some (.ofWord y) => decide (y < x) && exactIs c t y
  | _ => false

/-- The tagged word stands for node `x` as a field element: it is congruent to it. -/
def tagIs (c : Ctx) (t : Tag) (x : Nat) : Bool :=
  match t with
  | .val i _ => i == x || viaWord c t x
  | .lit k =>
    match c.node x with
    | some (.const k') => k' == k
    | some (.ofWord y) => decide (y < x) && exactIs c t y
    | _ => false
  | .word o =>
    match c.node x with
    | some (.input o') => o' == o
    | some (.ofWord y) => decide (y < x) && exactIs c t y
    | _ => false
  | .is _ => viaWord c t x
  | _ => false

def exactPair (c : Ctx) (a b : Tag) (x y : Nat) : Bool :=
  (exactIs c a x && exactIs c b y) || (exactIs c a y && exactIs c b x)

def okPair (c : Ctx) (a b : Tag) (x y : Nat) : Bool :=
  (tagIs c a x && tagIs c b y) || (tagIs c a y && tagIs c b x)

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
def checkOuts (c : Ctx) (mem : List (Nat × Tag)) : Nat → List Nat → Bool
  | _, [] => true
  | off, o :: os =>
    match lookup mem off with
    | some t => exactIs c t o && checkOuts c mem (off + 32) os
    | none => false

/-- `copyWords` on tags: code bytes are literals. -/
def copyTags (src : List Nat) (dest : Nat) : Nat → List (Nat × Tag) → List (Nat × Tag)
  | 0, mem => mem
  | n + 1, mem => copyTags (drop 32 src) (dest + 32) n ((dest, .lit (takeWord 32 src 0)) :: mem)

/-- A jump to `d` lands on a JUMPDEST. -/
def Ctx.dest (c : Ctx) (d : Nat) : Bool :=
  match c.instr d with
  | some (.jumpdest, _) => true
  | _ => false

/-- Memory holds entry `i` of `table` as a literal at `base + 32 * i`, and the
    entry is below p. -/
def holdsEntry (mem : List (Nat × Tag)) (base : Nat) (table : List Nat) (i : Nat) : Bool :=
  decide (lookup mem (base + 32 * i) = some (.lit (nth table i))) && decide (nth table i < P)

/-- The same for every entry from 0 to `n`. -/
def holdsTable (mem : List (Nat × Tag)) (base : Nat) (table : List Nat) : Nat → Bool
  | 0 => holdsEntry mem base table 0
  | n + 1 => holdsEntry mem base table (n + 1) && holdsTable mem base table n

/-- The instructions that read a table by a region parameter: AND with a
    literal mask keeps the index within the table, SHL and ADD with literals
    make it an address, and MLOAD there gives the `pick` node the witness
    names, if memory holds the whole table as literals. Nothing where the
    instruction is not one of these. -/
def cslot (c : Ctx) (i : Instr) (next : Nat) (s : CState) (w : List Nat) : Option (CState × List Nat) :=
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
      if j = k ∧ mask = m ∧ sc = 32 ∧ base % 32 = 0 ∧ holdsTable s.mem base table m = true then
        some (⟨next, .val r (P - 1) :: t, s.mem⟩, w')
      else none
    | _ => none
  | _, _, _ => none

/-- Arithmetic on words. The witness names the node the instruction makes;
    the operands must be exactly the nodes it reads, and the result is exactly
    the node. Nothing where the witness names no such node: the same opcode
    may be field arithmetic, which `cexec` knows. -/
def cword (c : Ctx) (i : Instr) (next : Nat) (s : CState) (w : List Nat) : Option (CState × List Nat) :=
  match w with
  | [] => none
  | r :: w' =>
    match i, c.node r, s.tags with
    | .add, some (.wadd x y), a :: b :: t =>
      if exactPair c a b x y = true ∧ x < r ∧ y < r then some (⟨next, .is r :: t, s.mem⟩, w') else none
    | .mul, some (.wmul x y), a :: b :: t =>
      if exactPair c a b x y = true ∧ x < r ∧ y < r then some (⟨next, .is r :: t, s.mem⟩, w') else none
    | .or, some (.or x y), a :: b :: t =>
      if exactPair c a b x y = true ∧ x < r ∧ y < r then some (⟨next, .is r :: t, s.mem⟩, w') else none
    | .xor, some (.xor x y), a :: b :: t =>
      if exactPair c a b x y = true ∧ x < r ∧ y < r then some (⟨next, .is r :: t, s.mem⟩, w') else none
    | .sub, some (.wsub x y), a :: b :: t =>
      if exactIs c a x = true ∧ exactIs c b y = true ∧ x < r ∧ y < r then some (⟨next, .is r :: t, s.mem⟩, w')
      else none
    | .div, some (.wdiv x y), a :: b :: t =>
      if exactIs c a x = true ∧ exactIs c b y = true ∧ x < r ∧ y < r then some (⟨next, .is r :: t, s.mem⟩, w')
      else none
    | .mod, some (.wmod x y), a :: b :: t =>
      if exactIs c a x = true ∧ exactIs c b y = true ∧ x < r ∧ y < r then some (⟨next, .is r :: t, s.mem⟩, w')
      else none
    | .not, some (.not x), a :: t =>
      if exactIs c a x = true ∧ x < r then some (⟨next, .is r :: t, s.mem⟩, w') else none
    | .shl, some (.shl k x), .lit k' :: a :: t =>
      if k' = k ∧ k < 256 ∧ exactIs c a x = true ∧ x < r then some (⟨next, .is r :: t, s.mem⟩, w') else none
    | .addmod, some (.waddmod x y n), a :: b :: m :: t =>
      if exactPair c a b x y = true ∧ exactIs c m n = true ∧ x < r ∧ y < r ∧ n < r then
        some (⟨next, .is r :: t, s.mem⟩, w')
      else none
    | .mulmod, some (.wmulmod x y n), a :: b :: m :: t =>
      if exactPair c a b x y = true ∧ exactIs c m n = true ∧ x < r ∧ y < r ∧ n < r then
        some (⟨next, .is r :: t, s.mem⟩, w')
      else none
    -- A shift by a word: the amount on top.
    | .shl, some (.shlBy x y), a :: b :: t =>
      if exactIs c a x = true ∧ exactIs c b y = true ∧ x < r ∧ y < r then some (⟨next, .is r :: t, s.mem⟩, w')
      else none
    | .shr, some (.shrBy x y), a :: b :: t =>
      if exactIs c a x = true ∧ exactIs c b y = true ∧ x < r ∧ y < r then some (⟨next, .is r :: t, s.mem⟩, w')
      else none
    | .sar, some (.sar x y), a :: b :: t =>
      if exactIs c a x = true ∧ exactIs c b y = true ∧ x < r ∧ y < r then some (⟨next, .is r :: t, s.mem⟩, w')
      else none
    | .sdiv, some (.sdiv x y), a :: b :: t =>
      if exactIs c a x = true ∧ exactIs c b y = true ∧ x < r ∧ y < r then some (⟨next, .is r :: t, s.mem⟩, w')
      else none
    | .smod, some (.smod x y), a :: b :: t =>
      if exactIs c a x = true ∧ exactIs c b y = true ∧ x < r ∧ y < r then some (⟨next, .is r :: t, s.mem⟩, w')
      else none
    | .slt, some (.slt x y), a :: b :: t =>
      if exactIs c a x = true ∧ exactIs c b y = true ∧ x < r ∧ y < r then some (⟨next, .is r :: t, s.mem⟩, w')
      else none
    | .exp, some (.wexp x y), a :: b :: t =>
      if exactIs c a x = true ∧ exactIs c b y = true ∧ x < r ∧ y < r then some (⟨next, .is r :: t, s.mem⟩, w')
      else none
    | _, _, _ => none

/-- Instruction `i` on tags, where `next` is the offset of the instruction after it. -/
def cexec (c : Ctx) (i : Instr) (next : Nat) (s : CState) (w : List Nat) : CStep :=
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
    | a :: b :: t =>
      match w with
      | r :: w' =>
        match c.node r with
        | some (.add x y) =>
          if okPair c a b x y = true ∧ x < r ∧ y < r ∧ bnd a + bnd b < W then
            .next ⟨next, .val r (bnd a + bnd b) :: t, s.mem⟩ w'
          else .fail
        | _ => .fail
      | [] => .fail
    | _ => .fail
  | .sub =>
    -- p - y, the field element -y: no wrap-around while y is at most p.
    match s.tags, w with
    | .lit n :: b :: t, r :: w' =>
      match c.node r with
      | some (.neg y) =>
        if n = P ∧ tagIs c b y = true ∧ y < r ∧ bnd b ≤ P then .next ⟨next, .val r P :: t, s.mem⟩ w'
        else .fail
      | _ => .fail
    | _, _ => .fail
  | .eq =>
    match s.tags, w with
    | a :: b :: t, r :: w' =>
      match c.node r with
      | some (.eq x y) =>
        if exactPair c a b x y = true ∧ x < r ∧ y < r then .next ⟨next, .is r :: t, s.mem⟩ w' else .fail
      | _ => .fail
    | _, _ => .fail
  | .iszero =>
    match s.tags, w with
    | a :: t, r :: w' =>
      match c.node r with
      | some (.isZero x) => if exactIs c a x = true ∧ x < r then .next ⟨next, .is r :: t, s.mem⟩ w' else .fail
      | _ => .fail
    | _, _ => .fail
  | .and =>
    match s.tags, w with
    | a :: b :: t, r :: w' =>
      match c.node r with
      | some (.and x y) =>
        if exactPair c a b x y = true ∧ x < r ∧ y < r then .next ⟨next, .is r :: t, s.mem⟩ w' else .fail
      | _ => .fail
    | _, _ => .fail
  -- Of literals, as for the word a revert returns; `cslot` knows the SHL
  -- that scales a table index.
  | .shl =>
    match s.tags with
    | .lit sh :: .lit a :: t => .next ⟨next, .lit (if sh < 256 then (a * 2 ^ sh) % W else 0) :: t, s.mem⟩ w
    | _ => .fail
  | .shr =>
    match s.tags, w with
    | .lit k :: a :: t, r :: w' =>
      match c.node r with
      | some (.shr k' x) =>
        if k' = k ∧ k < 256 ∧ exactIs c a x = true ∧ x < r then .next ⟨next, .is r :: t, s.mem⟩ w' else .fail
      | _ => .fail
    | _, _ => .fail
  | .mod =>
    -- Reducing a word that stands for a field element leaves that element, below p.
    match s.tags with
    | .val i _ :: .lit n :: t => if n = P then .next ⟨next, .val i (P - 1) :: t, s.mem⟩ w else .fail
    | a :: .lit n :: t =>
      match w with
      | r :: w' => if n = P ∧ tagIs c a r = true then .next ⟨next, .val r (P - 1) :: t, s.mem⟩ w' else .fail
      | [] => .fail
    | _ => .fail
  | .addmod =>
    match s.tags, w with
    | a :: b :: .lit n :: t, r :: w' =>
      match c.node r with
      | some (.add x y) =>
        if n = P ∧ okPair c a b x y = true ∧ x < r ∧ y < r then
          .next ⟨next, .val r (P - 1) :: t, s.mem⟩ w'
        else .fail
      | _ => .fail
    | _, _ => .fail
  | .mulmod =>
    match s.tags, w with
    | a :: b :: .lit n :: t, r :: w' =>
      match c.node r with
      | some (.mul x y) =>
        if n = P ∧ okPair c a b x y = true ∧ x < r ∧ y < r then
          .next ⟨next, .val r (P - 1) :: t, s.mem⟩ w'
        else .fail
      | _ => .fail
    | _, _ => .fail
  | .lt =>
    match s.tags with
    | .lit a :: .lit b :: t => .next ⟨next, .lit (if a < b then 1 else 0) :: t, s.mem⟩ w
    | a :: b :: t =>
      match w with
      | r :: w' =>
        match c.node r with
        | some (.lt x y) =>
          if exactIs c a x = true ∧ exactIs c b y = true ∧ x < r ∧ y < r then .next ⟨next, .is r :: t, s.mem⟩ w'
          else .fail
        | _ => .fail
      | [] => .fail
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
    | .lit o :: v :: t => if o % 32 = 0 then .next ⟨next, t, (o, v) :: s.mem⟩ w else .fail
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
  -- Word arithmetic only: `cword` knows these.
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
      if o % 32 = 0 ∧ len = 32 * c.outs.length ∧ checkOuts c s.mem o c.outs = true then .done else .fail
    | _ => .fail

def cstep (c : Ctx) (s : CState) (w : List Nat) : CStep :=
  match c.instr s.pc with
  | some (i, len) =>
    match cslot c i (s.pc + len) s w with
    | some (s', w') => .next s' w'
    | none =>
      match cword c i (s.pc + len) s w with
      | some (s', w') => .next s' w'
      | none => cexec c i (s.pc + len) s w
  | none => .fail

inductive CRun where
  | at (s : CState)
  | done
  | fail

/-- `n` steps, or fewer if RETURN comes first. -/
def crun (c : Ctx) : Nat → CState → List Nat → CRun
  | 0, s, _ => .at s
  | n + 1, s, w =>
    match cstep c s w with
    | .next s' w' => crun c n s' w'
    | .done => .done
    | .fail => .fail

/-- `n` checked steps lead from state `a` to state `b`. -/
def segOk (c : Ctx) (n : Nat) (a b : CState) (w : List Nat) : Bool :=
  match crun c n a w with
  | .at s => decide (s = b)
  | _ => false

/-- Within `n` checked steps from state `a` the code returns the kernel's outputs. -/
def lastOk (c : Ctx) (n : Nat) (a : CState) (w : List Nat) : Bool :=
  match crun c n a w with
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
def revertOk (c : Ctx) (n : Nat) (a : CState) (w : List Nat) (data : List Nat) : Bool :=
  match crun c n a w with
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
def forkOk (c : Ctx) (n : Nat) (a : CState) (k : Nat) (taken fall : CState) (w : List Nat) : Bool :=
  match crun c n a w with
  | .at s =>
    match cfork c k s with
    | some (t, f) => decide (t = taken) && decide (f = fall)
    | none => false
  | _ => false

/-- A JUMPI whose condition is exactly node `x`, so that the word is zero
    exactly when the node is. -/
def cforkVal (c : Ctx) (x : Nat) (s : CState) : Option (CState × CState) :=
  match c.instr s.pc with
  | some (.jumpi, len) =>
    match s.tags with
    | .lit d :: a :: t =>
      if exactIs c a x = true ∧ c.dest d = true then some (⟨d, t, s.mem⟩, ⟨s.pc + len, t, s.mem⟩) else none
    | _ => none
  | _ => none

/-- `n` checked steps from `a` reach a JUMPI on node `x`, which leads to
    `taken` or to `fall`. -/
def forkValOk (c : Ctx) (n : Nat) (a : CState) (x : Nat) (taken fall : CState) (w : List Nat) : Bool :=
  match crun c n a w with
  | .at s =>
    match cforkVal c x s with
    | some (t, f) => decide (t = taken) && decide (f = fall)
    | none => false
  | _ => false

def all2 {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && all2 p as bs
  | _, _ => false

/-- On a path where node `x` is known nonzero (`nz`) or zero, slot `a` may be
    read as slot `b`: a word that stands for the chosen arm of an `ite` on `x`
    is that `ite` node too, as a field element or exactly. -/
def slotChoose (c : Ctx) (x : Nat) (nz : Bool) (b a : Tag) : Bool :=
  decide (a = b) ||
    match b with
    | .val o bb =>
      match c.node o with
      | some (.ite x' t e) =>
        decide (x' = x) && decide (x < o ∧ t < o ∧ e < o) && tagIs c a (if nz then t else e) &&
          decide (bnd a ≤ bb)
      | _ => false
    | .is o =>
      match c.node o with
      | some (.ite x' t e) =>
        decide (x' = x) && decide (x < o ∧ t < o ∧ e < o) && exactIs c a (if nz then t else e)
      | _ => false
    | _ => false

/-- State `a`, read as state `b` on such a path. -/
def chooseOk (c : Ctx) (x : Nat) (nz : Bool) (a b : CState) : Bool :=
  decide (b.pc = a.pc) && all2 (slotChoose c x nz) b.tags a.tags && decide (b.mem = a.mem)

/-- Within `n` steps from state `a` the checker meets an instruction it refuses. -/
def refused (c : Ctx) (n : Nat) (a : CState) (w : List Nat) : Bool :=
  match crun c n a w with
  | .fail => true
  | _ => false

end Adder
