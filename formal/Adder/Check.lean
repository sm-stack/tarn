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
  /-- Exactly the calldata word at this offset. -/
  | word (off : Nat)
  /-- Exactly parameter `k` of the region, as an integer below 2^256. -/
  | exact (k : Nat)
  /-- The same, on a path where it is known not to be zero. -/
  | pos (k : Nat)
  /-- One less than parameter `k`. -/
  | pred (k : Nat)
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

/-- The tagged word stands for node `x`. -/
def tagIs (c : Ctx) (t : Tag) (x : Nat) : Bool :=
  match t with
  | .val i _ => i == x
  | .lit k =>
    match c.node x with
    | some (.const k') => k' == k
    | _ => false
  | .word o =>
    match c.node x with
    | some (.input o') => o' == o
    | _ => false
  | _ => false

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

/-- The words from `off` on are the output nodes, each known to be below p. -/
def checkOuts (mem : List (Nat × Tag)) : Nat → List Nat → Bool
  | _, [] => true
  | off, o :: os =>
    match lookup mem off with
    | some (.val r b) => r == o && decide (b < P) && checkOuts mem (off + 32) os
    | _ => false

/-- `copyWords` on tags: code bytes are literals. -/
def copyTags (src : List Nat) (dest : Nat) : Nat → List (Nat × Tag) → List (Nat × Tag)
  | 0, mem => mem
  | n + 1, mem => copyTags (drop 32 src) (dest + 32) n ((dest, .lit (takeWord 32 src 0)) :: mem)

/-- A jump to `d` lands on a JUMPDEST. -/
def Ctx.dest (c : Ctx) (d : Nat) : Bool :=
  match c.instr d with
  | some (.jumpdest, _) => true
  | _ => false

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
  | .mod =>
    match s.tags with
    | .val i _ :: .lit n :: t => if n = P then .next ⟨next, .val i (P - 1) :: t, s.mem⟩ w else .fail
    | .word o :: .lit n :: t =>
      match w with
      | r :: w' =>
        if n = P ∧ c.node r = some (.input o) then .next ⟨next, .val r (P - 1) :: t, s.mem⟩ w' else .fail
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
  | .ret =>
    match s.tags with
    | .lit o :: .lit len :: _ =>
      if o % 32 = 0 ∧ len = 32 * c.outs.length ∧ checkOuts s.mem o c.outs = true then .done else .fail
    | _ => .fail

def cstep (c : Ctx) (s : CState) (w : List Nat) : CStep :=
  match c.instr s.pc with
  | some (i, len) => cexec c i (s.pc + len) s w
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

/-- A JUMPI whose condition is node `x`, held as a word below p so that the
    word is zero exactly when the node is. -/
def cforkVal (c : Ctx) (x : Nat) (s : CState) : Option (CState × CState) :=
  match c.instr s.pc with
  | some (.jumpi, len) =>
    match s.tags with
    | .lit d :: .val i b :: t =>
      if i = x ∧ b < P ∧ c.dest d = true then some (⟨d, t, s.mem⟩, ⟨s.pc + len, t, s.mem⟩) else none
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
    is that `ite` node too. -/
def slotChoose (c : Ctx) (x : Nat) (nz : Bool) (b a : Tag) : Bool :=
  decide (a = b) ||
    match b with
    | .val o bb =>
      match c.node o with
      | some (.ite x' t e) =>
        decide (x' = x) && decide (x < o ∧ t < o ∧ e < o) && tagIs c a (if nz then t else e) &&
          decide (bnd a ≤ bb)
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
