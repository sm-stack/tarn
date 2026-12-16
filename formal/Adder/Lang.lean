/-
The kernel language: a list of nodes, each naming earlier nodes by position.
`eval` is its meaning and the reference every bytecode theorem is stated against.

A node is a number. Most are field elements: `add`, `mul` and the like give a
residue of the kernel's modulus. That is one number for the whole kernel,
`Compiled.modulus`: the BN254 scalar field's order unless the kernel names
another. Nothing here asks that it be prime; the checker asks that it be
above 0 and below 2^256. Some are words, kept as they are: a calldata word,
at an offset that is fixed (`word`) or is itself a node (`read`), the two
other numbers a call brings (`size`, `value`: `Call`), the hash of some
words (`keccak`) or of some bytes of each of some words (`hash`), or what
one of the EVM's pure instructions (`Op`) leaves from other words. What tells them
apart is only what a node's operation does; a word used in field
arithmetic is first read as its residue with `ofWord`, and a field element
is already a word below p.

A kernel may also require some of its nodes to be nonzero. It is made of total
operations, so everything in it has a value whether or not a requirement
holds: `outcomeOf` says the call reverts if one fails, with the data of the
first that does, and returns the outputs if none does. When a requirement is
tested is not part of the meaning.

A node list may also be the body of a loop. Then `var` nodes name the body's
parameters, whose values come from an `Env`: the state carried from turn to
turn, and the number of turns left. A `pick` node is an entry of a table of
constants, chosen by a parameter. A `loop` node of the kernel is one
component of the state its loop ends in; `turns` says what that state is,
and the loop runs as many turns as the node it names for its count says.
A body may itself hold `loop` nodes: it sees the loops of the bodies
before it in the kernel's list, and none of its own or later ones
(`loopsBelow`), so no loop is defined by itself.

A body may also be a function. A `call` node of the kernel is one result
of a function on some arguments: the function is a body, its parameters
are the arguments, and what it returns is the values of its `next` nodes
(`applied`). It is taken once: it has no turns and no state. A body sees
the functions before it as it sees the loops before it, so no function
calls itself. `var` and `loop` read
a residue; `wvar` and `wloop` read the same parameter or component as the
word it is, so a loop's state may be words, residues or both: the state
itself is whatever the body's nodes leave.

A call's data is bytes: `Call.data` has one at every offset, and a word of
it is the 32 from an offset on, big end first (`Call.word`, which `cd o`
is). A read is total, as the EVM's is: nothing here says which offsets are
within the data. A kernel that must not read past the end requires so,
with `size`.

The hash is no function defined here. A call runs on a chain (`Chain`),
which gives the hash of any bytes, and a kernel's meaning takes whatever
function that is: every theorem holds for every hash function. On the EVM
it is Keccak-256.
-/

namespace Adder

/-- The BN254 scalar field's order: the modulus of a kernel that names none. -/
def P : Nat := 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001

/-- Words are the numbers below this. -/
def W : Nat := 2 ^ 256

/-! A word read as a signed number is in two's complement: negative from
    2^255 up, where it stands for itself minus 2^256. -/

def isNeg (x : Nat) : Bool := decide (2 ^ 255 ≤ x)

/-- The magnitude of a word read as a signed number. -/
def mag (x : Nat) : Nat := if 2 ^ 255 ≤ x then W - x else x

/-- The word for a magnitude and a sign. -/
def signed (negative : Bool) (m : Nat) : Nat := if negative then (W - m % W) % W else m % W

/-- Signed quotient, rounded toward zero; 0 where `y` is zero. -/
def sdivW (x y : Nat) : Nat := if y = 0 then 0 else signed (isNeg x != isNeg y) (mag x / mag y)

/-- Signed remainder, with the sign of `x`; 0 where `y` is zero. -/
def smodW (x y : Nat) : Nat := if y = 0 then 0 else signed (isNeg x) (mag x % mag y)

/-- 1 where `x` is below `y` as signed numbers, 0 where it is not. -/
def sltW (x y : Nat) : Nat :=
  if isNeg x = isNeg y then (if x < y then 1 else 0) else (if isNeg x = true then 1 else 0)

/-- `x` shifted right by `s` bits as a signed number: the sign fills in. -/
def sarW (s x : Nat) : Nat :=
  if 2 ^ 255 ≤ x then (if s < 256 then W - 1 - (W - 1 - x) / 2 ^ s else W - 1)
  else (if s < 256 then x / 2 ^ s else 0)

/-- EIP-7939 counts leading zero bits of the low word. -/
def clzW (x : Nat) : Nat :=
  let w := x % W
  if w = 0 then 256 else 255 - w.log2

/-- The EVM's instructions that take words from the stack and leave one word,
    with nothing else read or changed. -/
inductive Op where
  | add | mul | sub | div | sdiv | mod | smod | addmod | mulmod | exp
  | lt | slt | eq | iszero | and | or | xor | not | shl | shr | sar | byte | clz
  deriving DecidableEq, Repr

/-- How many words the instruction takes. -/
def Op.arity : Op → Nat
  | .iszero => 1
  | .not | .clz => 1
  | .addmod => 3
  | .mulmod => 3
  | _ => 2

/-- The word the instruction leaves, from the words it takes, the top of the
    stack first. Sums, differences, products and powers wrap at 2^256; a
    division or a remainder by zero is 0; a shift takes its amount first and
    gives 0 from 256 bits on; BYTE takes first which byte, the most
    significant being byte 0, and gives 0 from byte 32 on. Zero if the words
    are not as many as it takes. -/
def Op.eval : Op → List Nat → Nat
  | .add, [a, b] => (a + b) % W
  | .mul, [a, b] => (a * b) % W
  | .sub, [a, b] => (a + W - b) % W
  | .div, [a, b] => if b = 0 then 0 else a / b
  | .sdiv, [a, b] => sdivW a b
  | .mod, [a, b] => if b = 0 then 0 else a % b
  | .smod, [a, b] => smodW a b
  | .addmod, [a, b, n] => if n = 0 then 0 else (a + b) % n
  | .mulmod, [a, b, n] => if n = 0 then 0 else (a * b) % n
  | .exp, [a, b] => (a ^ b) % W
  | .lt, [a, b] => if a < b then 1 else 0
  | .slt, [a, b] => sltW a b
  | .eq, [a, b] => if a = b then 1 else 0
  | .iszero, [a] => if a = 0 then 1 else 0
  | .and, [a, b] => Nat.land a b
  | .or, [a, b] => Nat.lor a b
  | .xor, [a, b] => Nat.xor a b
  | .clz, [a] => clzW a
  | .not, [a] => W - 1 - a
  | .shl, [shift, a] => if shift < 256 then (a * 2 ^ shift) % W else 0
  | .shr, [shift, a] => if shift < 256 then a / 2 ^ shift else 0
  | .sar, [shift, a] => sarW shift a
  | .byte, [i, a] => if i < 32 then a / 256 ^ (31 - i) % 256 else 0
  | _, _ => 0

inductive Node where
  /-- The calldata word at byte offset `off`, read as its residue. -/
  | input (off : Nat)
  | const (c : Nat)
  | add (x y : Nat)
  | mul (x y : Nat)
  /-- `x` where `c` is not zero, `y` where it is. -/
  | ite (c x y : Nat)
  /-- The field element `-x`. -/
  | neg (x : Nat)
  /-- The calldata word at byte offset `off`, as it is. -/
  | word (off : Nat)
  /-- The calldata word at the byte offset that node `x` is, as it is. -/
  | read (x : Nat)
  /-- The length of the call's data in bytes, the word CALLDATASIZE leaves. -/
  | size
  /-- The value sent with the call, the word CALLVALUE leaves. -/
  | value
  /-- The hash of the words `args`, one after another. -/
  | keccak (args : List Nat)
  /-- The hash of bytes of the words `args`, one word's after another's: of
      each word the bytes its entry of `cuts` names, as many as the entry's
      second number from the byte that is its first, byte 0 being the most
      significant. -/
  | hash (args : List Nat) (cuts : List (Nat × Nat))
  /-- This number, as it is. -/
  | num (c : Nat)
  /-- A word read as a field element: its residue. -/
  | ofWord (x : Nat)
  /-- What instruction `o` leaves from the words `args`, the first on top. -/
  | op (o : Op) (args : List Nat)
  /-- Parameter `j` of the loop this list is the body of, read as its residue. -/
  | var (j : Nat)
  /-- The entry of `table` at the bits of parameter `j` that `mask` keeps, read
      as its residue; 0 past the table's end. -/
  | pick (table : List Nat) (mask j : Nat)
  /-- Component `j` of the state a loop ends in. The loop starts from the
      values of nodes `init` and runs body number `body` as many times as the
      value of node `count` says. -/
  | loop (body count : Nat) (init : List Nat) (j : Nat)
  /-- Parameter `j` of the loop this list is the body of, as it is. -/
  | wvar (j : Nat)
  /-- Component `j` of the state a loop ends in, as it is. -/
  | wloop (body count : Nat) (init : List Nat) (j : Nat)
  /-- Result `j` of function number `f` on the values of nodes `args`, read
      as its residue. -/
  | call (f : Nat) (args : List Nat) (j : Nat)
  /-- Result `j` of a function on some arguments, as it is. -/
  | wcall (f : Nat) (args : List Nat) (j : Nat)
  deriving DecidableEq, Repr

/-- The least 2^k - 1 that is at least `n`. -/
def maskFor (n : Nat) : Nat := go n 0
where
  go : Nat → Nat → Nat
    | 0, m => m
    | fuel + 1, m => if n ≤ m then m else go fuel (2 * m + 1)

/-- Pure stateless precompiles on Osaka. -/
inductive Precompile where
  | ecRecover
  | sha256
  | ripemd160
  | identity
  | modexp
  | bn254Add
  | bn254Mul
  | bn254Pairing
  | blake2f
  | kzgPointEval
  | bls12G1Add
  | bls12G1Msm
  | bls12G2Add
  | bls12G2Msm
  | bls12Pairing
  | bls12MapFpToG1
  | bls12MapFp2ToG2
  | p256Verify
  deriving DecidableEq, Repr

def Precompile.ofAddr : Nat → Option Precompile
  | 1 => some .ecRecover
  | 2 => some .sha256
  | 3 => some .ripemd160
  | 4 => some .identity
  | 5 => some .modexp
  | 6 => some .bn254Add
  | 7 => some .bn254Mul
  | 8 => some .bn254Pairing
  | 9 => some .blake2f
  | 10 => some .kzgPointEval
  | 11 => some .bls12G1Add
  | 12 => some .bls12G1Msm
  | 13 => some .bls12G2Add
  | 14 => some .bls12G2Msm
  | 15 => some .bls12Pairing
  | 16 => some .bls12MapFpToG1
  | 17 => some .bls12MapFp2ToG2
  | 0x100 => some .p256Verify
  | _ => none

/-- What the chain computes for a call, whoever makes it: the hash of some
    bytes. Nothing is asked of the function, so what is proved holds for
    any; the EVM's is Keccak-256. What a precompile computes belongs here
    too. -/
structure Chain where
  hash : List Nat → Nat
  precompile : Precompile → List Nat → Option (List Nat) := fun _ _ => none
  /-- Stateless satellite runtimes. Unknown addresses have no code. -/
  codeAt : Nat → List Nat := fun _ => []

/-- Big-endian bytes as a number. -/
def beNat : List Nat → Nat → Nat
  | [], acc => acc
  | b :: bs, acc => beNat bs (acc * 256 + b)

/-- The `n` bytes from offset `o` on, where `bytes` gives what lies at each
    offset: each is read as a byte, whatever number it is. -/
def bytesAt (bytes : Nat → Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | o, n + 1 => bytes o % 256 :: bytesAt bytes (o + 1) n

/-- The word that the 32 bytes from offset `o` on make, big end first. -/
def loadWord (bytes : Nat → Nat) (o : Nat) : Nat := beNat (bytesAt bytes o 32) 0

/-- What a call brings: its data, a byte at each offset, the length of that
    data in bytes, and the value sent with it; and the chain it runs on.
    `cd o` is the word of the data at offset `o`: the 32 bytes from there. -/
structure Call where
  data : Nat → Nat
  size : Nat
  value : Nat
  chain : Chain

/-- The word of a call's data at an offset, as CALLDATALOAD reads it. -/
def Call.word (cd : Call) (o : Nat) : Nat := loadWord cd.data o

instance : CoeFun Call (fun _ => Nat → Nat) := ⟨Call.word⟩

/-- The thirty-two bytes of a word, as the ABI writes it. -/
def wordBytes (n : Nat) : List Nat := (List.range 32).map fun i => n / 256 ^ (31 - i) % 256

/-- The hash of some words, as KECCAK256 leaves it: the chain's hash of
    their bytes, thirty-two a word and one word after another, as a word. -/
def Call.hashWords (cd : Call) (words : List Nat) : Nat := cd.chain.hash (words.flatMap wordBytes) % W

/-- The bytes of some words that a list of cuts names: of each word, in
    order, `len` bytes from its byte `start` on. A cut that runs past byte
    31 gives the bytes there are; words and cuts are taken in pairs, and
    what is left of the longer list is ignored. -/
def cutBytes : List Nat → List (Nat × Nat) → List Nat
  | w :: ws, (start, len) :: cuts => ((wordBytes w).drop start).take len ++ cutBytes ws cuts
  | _, _ => []

/-- The hash of such bytes, as KECCAK256 leaves it. -/
def Call.hashParts (cd : Call) (words : List Nat) (cuts : List (Nat × Nat)) : Nat :=
  cd.chain.hash (cutBytes words cuts) % W

/-- The values of a region's parameters. -/

abbrev Env := Nat → Nat

/-- For a node list with no parameters. -/
def noEnv : Env := fun _ => 0

/-- What the bodies of a kernel compute, for the nodes that name one:
    `turned b r σ` is the state body `b` reaches in `r` turns from `σ`, and
    `called f args` what body `f` returns as a function of `args`. -/
structure Loops where
  turned : Nat → Nat → List Nat → List Nat
  called : Nat → List Nat → List Nat

/-- For a node list with no loop and no call in it. -/
def noLoops : Loops := ⟨fun _ _ σ => σ, fun _ _ => []⟩

def nth : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i + 1 => nth l i

def nodeAt : List Node → Nat → Option Node
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, i + 1 => nodeAt l i

/-- Value of one node, given the values of the nodes before it. `μ` is the
    kernel's modulus: what its field arithmetic is modulo. -/
def evalNode (μ : Nat) (cd : Call) (L : Loops) (env : Env) (vals : List Nat) : Node → Nat
  | .input off => cd off % μ
  | .const c => c % μ
  | .add x y => (nth vals x + nth vals y) % μ
  | .mul x y => (nth vals x * nth vals y) % μ
  | .ite c x y => if nth vals c = 0 then nth vals y else nth vals x
  | .neg x => (μ - nth vals x % μ) % μ
  | .word off => cd off
  | .read x => cd (nth vals x)
  | .size => cd.size % W
  | .value => cd.value % W
  | .keccak args => cd.hashWords (args.map (nth vals))
  | .hash args cuts => cd.hashParts (args.map (nth vals)) cuts
  | .num c => c
  | .ofWord x => nth vals x % μ
  | .op o args => o.eval (args.map (nth vals))
  | .var j => env j % μ
  | .pick table mask j => nth table (Nat.land (env j) mask) % μ
  | .loop b count init j => nth (L.turned b (nth vals count) (init.map (nth vals))) j % μ
  | .wvar j => env j
  | .wloop b count init j => nth (L.turned b (nth vals count) (init.map (nth vals))) j
  | .call f args j => nth (L.called f (args.map (nth vals))) j % μ
  | .wcall f args j => nth (L.called f (args.map (nth vals))) j

def evalFrom (μ : Nat) (cd : Call) (L : Loops) (env : Env) : List Node → List Nat → List Nat
  | [], acc => acc
  | n :: ns, acc => evalFrom μ cd L env ns (acc ++ [evalNode μ cd L env acc n])

/-- Values of all nodes, in order. -/
def eval (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) : List Nat := evalFrom μ cd L env g []

/-- Value of node `i`. -/
def den (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (i : Nat) : Nat := nth (eval μ cd L env g) i

/-- A body: its nodes, and the positions of the nodes it gives. For a loop
    those are the next value of each component of the state, which has as
    many components as `next` has entries; for a function, its results. -/
structure Body where
  nodes : List Node
  next : List Nat
  deriving DecidableEq

/-- A body's parameters when the state is `σ` and `r` turns are left:
    parameter `size` is `r`, the ones below it are the state. -/
def loopEnv (size : Nat) (σ : List Nat) (r : Nat) : Env :=
  fun j => if j = size then r else nth σ j

/-- One turn: the next state is the values of nodes `next` of the body,
    whose own `loop` nodes mean the loops `inner`. -/
def turn (μ : Nat) (cd : Call) (inner : Loops) (body : List Node) (next : List Nat) (size r : Nat) (σ : List Nat) :
    List Nat :=
  next.map (den μ cd inner (loopEnv size σ r) body)

/-- `r` turns, counting down to zero. -/
def turns (μ : Nat) (cd : Call) (inner : Loops) (body : List Node) (next : List Nat) (size : Nat) :
    Nat → List Nat → List Nat
  | 0, σ => σ
  | r + 1, σ => turns μ cd inner body next size r (turn μ cd inner body next size (r + 1) σ)

def bodyAt : List Body → Nat → Option Body
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, i + 1 => bodyAt l i

/-- A function's parameters: its arguments, in order. -/
def callEnv (args : List Nat) : Env := fun j => nth args j

/-- CALL. What a body returns as a function of `args`: the values of its
    `next` nodes, where its parameters are the arguments. Its own `loop`
    and `call` nodes mean `inner`. -/
def applied (μ : Nat) (cd : Call) (inner : Loops) (body : List Node) (next : List Nat) (args : List Nat) :
    List Nat :=
  next.map (den μ cd inner (callEnv args) body)

/-- What the first `n` of these bodies compute. Body `b` below `n`, as a
    loop, is turned, and as a function, applied, with the bodies before it
    for its own `loop` and `call` nodes: so a body sees only earlier
    bodies, and the first sees none. -/
def loopsBelow (μ : Nat) (cd : Call) (bodies : List Body) : Nat → Loops
  | 0 => noLoops
  | n + 1 =>
    { turned := fun b r σ =>
        if b = n then
          match bodyAt bodies n with
          | some B => turns μ cd (loopsBelow μ cd bodies n) B.nodes B.next B.next.length r σ
          | none => σ
        else (loopsBelow μ cd bodies n).turned b r σ
      called := fun f args =>
        if f = n then
          match bodyAt bodies n with
          | some B => applied μ cd (loopsBelow μ cd bodies n) B.nodes B.next args
          | none => []
        else (loopsBelow μ cd bodies n).called f args }

/-- What the bodies of a kernel compute: all of them. -/
def loopsOf (μ : Nat) (cd : Call) (bodies : List Body) : Loops := loopsBelow μ cd bodies bodies.length

/-- What a call does: aligned successes use words, other successes and reverts use bytes. -/
inductive Outcome where
  | returns (out : List Nat)
  | raw (data : List Nat)
  | reverts (data : List Nat)

/-- The four bytes of a selector. -/
def selectorBytes (s : Nat) : List Nat := [s / 2 ^ 24 % 256, s / 2 ^ 16 % 256, s / 2 ^ 8 % 256, s % 256]

/-- A kernel with requirements, each a node and the data to revert with. It
    reverts with the data of the first whose node is zero, and returns the
    nodes `outs` if none is. -/
def outcomeOf (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (outs : List Nat) :
    List (Nat × List Nat) → Outcome
  | [] => .returns (outs.map (den μ cd L env g))
  | (r, data) :: reqs => if den μ cd L env g r = 0 then .reverts data else outcomeOf μ cd L env g outs reqs

/-- A kernel: its nodes, the positions of its outputs, its loop bodies, the
    positions of the nodes it requires to be nonzero, each with the data to
    revert with, and the modulus of its field arithmetic. A kernel that
    names no modulus has the BN254 scalar field's order, `P`. -/
structure Compiled where
  nodes : List Node
  outs : List Nat
  bodies : List Body
  requires : List (Nat × List Nat)
  modulus : Nat := P

/-- The kernel of nothing: its modulus is the one a kernel has by default. -/
def Compiled.empty : Compiled := { nodes := [], outs := [], bodies := [], requires := [] }

/-- Every position in the list is below `k`. -/
def allBelow (k : Nat) : List Nat → Prop
  | [] => True
  | x :: l => x < k ∧ allBelow k l

/-- A node reads only positions below `k`. -/
def ReadsBelow (k : Nat) : Node → Prop
  | .input _ => True
  | .const _ => True
  | .add x y => x < k ∧ y < k
  | .mul x y => x < k ∧ y < k
  | .ite c x y => c < k ∧ x < k ∧ y < k
  | .neg x => x < k
  | .word _ => True
  | .read x => x < k
  | .size => True
  | .value => True
  | .keccak args => allBelow k args
  | .hash args _ => allBelow k args
  | .call _ args _ => allBelow k args
  | .wcall _ args _ => allBelow k args
  | .num _ => True
  | .ofWord x => x < k
  | .op _ args => allBelow k args
  | .var _ => True
  | .pick _ _ _ => True
  | .loop _ count init _ => count < k ∧ allBelow k init
  | .wvar _ => True
  | .wloop _ count init _ => count < k ∧ allBelow k init

theorem nth_append_left : ∀ (l r : List Nat) (i : Nat), i < l.length → nth (l ++ r) i = nth l i
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, _ => rfl
  | _ :: l, r, i + 1, h => by
      have h' : i < l.length := by simpa using h
      simpa [nth] using nth_append_left l r i h'

theorem nth_append_length : ∀ (l : List Nat) (v : Nat), nth (l ++ [v]) l.length = v
  | [], _ => rfl
  | _ :: l, v => by simpa [nth] using nth_append_length l v

theorem evalFrom_prefix (μ : Nat) (cd : Call) (L : Loops) (env : Env) :
    ∀ (ns : List Node) (acc : List Nat) (i : Nat), i < acc.length → nth (evalFrom μ cd L env ns acc) i = nth acc i
  | [], _, _, _ => rfl
  | n :: ns, acc, i, h => by
      have h' : i < (acc ++ [evalNode μ cd L env acc n]).length := by simp; omega
      rw [evalFrom, evalFrom_prefix μ cd L env ns _ i h', nth_append_left _ _ _ h]

theorem map_nth_congr {l l' : List Nat} {k : Nat} (h : ∀ i, i < k → nth l i = nth l' i) :
    ∀ init : List Nat, allBelow k init → init.map (nth l) = init.map (nth l')
  | [], _ => rfl
  | x :: xs, ⟨hx, hxs⟩ => by simp [List.map, h x hx, map_nth_congr h xs hxs]

theorem evalNode_congr (μ : Nat) (cd : Call) (L : Loops) (env : Env) {l l' : List Nat} {k : Nat} (h : ∀ i, i < k → nth l i = nth l' i) :
    ∀ n : Node, ReadsBelow k n → evalNode μ cd L env l n = evalNode μ cd L env l' n
  | .input _, _ => rfl
  | .const _, _ => rfl
  | .var _, _ => rfl
  | .pick _ _ _, _ => rfl
  | .loop _ count init _, hr => by simp [evalNode, h count hr.1, map_nth_congr h init hr.2]
  | .wvar _, _ => rfl
  | .wloop _ count init _, hr => by simp [evalNode, h count hr.1, map_nth_congr h init hr.2]
  | .op _ args, hr => by simp [evalNode, map_nth_congr h args hr]
  | .ite c x y, ⟨hc, hx, hy⟩ => by simp [evalNode, h c hc, h x hx, h y hy]
  | .neg x, hx => by simp [evalNode, h x hx]
  | .word _, _ => rfl
  | .read x, hx => by simp [evalNode, h x hx]
  | .size, _ => rfl
  | .value, _ => rfl
  | .keccak args, hr => by simp [evalNode, map_nth_congr h args hr]
  | .hash args _, hr => by simp [evalNode, map_nth_congr h args hr]
  | .call _ args _, hr => by simp [evalNode, map_nth_congr h args hr]
  | .wcall _ args _, hr => by simp [evalNode, map_nth_congr h args hr]
  | .num _, _ => rfl
  | .ofWord x, hx => by simp [evalNode, h x hx]
  | .add x y, ⟨hx, hy⟩ => by simp [evalNode, h x hx, h y hy]
  | .mul x y, ⟨hx, hy⟩ => by simp [evalNode, h x hx, h y hy]

theorem evalFrom_at (μ : Nat) (cd : Call) (L : Loops) (env : Env) :
    ∀ (ns : List Node) (acc : List Nat) (j : Nat) (n : Node),
      nodeAt ns j = some n → ReadsBelow (acc.length + j) n →
      nth (evalFrom μ cd L env ns acc) (acc.length + j) = evalNode μ cd L env (evalFrom μ cd L env ns acc) n
  | [], _, _, _, h, _ => by simp [nodeAt] at h
  | m :: ms, acc, 0, n, h, hr => by
      have hm : m = n := by simpa [nodeAt] using h
      subst hm
      have hlen : acc.length < (acc ++ [evalNode μ cd L env acc m]).length := by simp
      have hpre : ∀ i, i < acc.length → nth acc i = nth (evalFrom μ cd L env (m :: ms) acc) i := by
        intro i hi
        have hi' : i < (acc ++ [evalNode μ cd L env acc m]).length := by simp; omega
        rw [evalFrom, evalFrom_prefix μ cd L env ms _ i hi', nth_append_left _ _ _ hi]
      rw [← evalNode_congr μ cd L env hpre m (by simpa using hr)]
      rw [evalFrom, Nat.add_zero, evalFrom_prefix μ cd L env ms _ _ hlen, nth_append_length]
  | m :: ms, acc, j + 1, n, h, hr => by
      have h' : nodeAt ms j = some n := by simpa [nodeAt] using h
      have hl : (acc ++ [evalNode μ cd L env acc m]).length + j = acc.length + (j + 1) := by simp; omega
      have := evalFrom_at μ cd L env ms (acc ++ [evalNode μ cd L env acc m]) j n h' (by rw [hl]; exact hr)
      rw [hl] at this
      simpa [evalFrom] using this

/-- A node's value is its operation applied to the values it names. -/
theorem den_eq (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (r : Nat) (n : Node)
    (h : nodeAt g r = some n) (hr : ReadsBelow r n) :
    den μ cd L env g r = evalNode μ cd L env (eval μ cd L env g) n := by
  have := evalFrom_at μ cd L env g [] r n h (by simpa using hr)
  simpa [den, eval] using this

theorem den_add (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r x y : Nat}
    (h : nodeAt g r = some (.add x y)) (hx : x < r) (hy : y < r) :
    den μ cd L env g r = (den μ cd L env g x + den μ cd L env g y) % μ := by
  rw [den_eq μ cd L env g r _ h ⟨hx, hy⟩]; rfl

theorem den_mul (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r x y : Nat}
    (h : nodeAt g r = some (.mul x y)) (hx : x < r) (hy : y < r) :
    den μ cd L env g r = (den μ cd L env g x * den μ cd L env g y) % μ := by
  rw [den_eq μ cd L env g r _ h ⟨hx, hy⟩]; rfl

theorem den_const (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r c : Nat}
    (h : nodeAt g r = some (.const c)) : den μ cd L env g r = c % μ := by
  rw [den_eq μ cd L env g r _ h trivial]; rfl

theorem den_input (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r off : Nat}
    (h : nodeAt g r = some (.input off)) : den μ cd L env g r = cd off % μ := by
  rw [den_eq μ cd L env g r _ h trivial]; rfl

theorem den_ite (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r c x y : Nat}
    (h : nodeAt g r = some (.ite c x y)) (hc : c < r) (hx : x < r) (hy : y < r) :
    den μ cd L env g r = if den μ cd L env g c = 0 then den μ cd L env g y else den μ cd L env g x := by
  rw [den_eq μ cd L env g r _ h ⟨hc, hx, hy⟩]; rfl

theorem den_neg (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r x : Nat}
    (h : nodeAt g r = some (.neg x)) (hx : x < r) : den μ cd L env g r = (μ - den μ cd L env g x % μ) % μ := by
  rw [den_eq μ cd L env g r _ h hx]; rfl

theorem den_word (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r off : Nat}
    (h : nodeAt g r = some (.word off)) : den μ cd L env g r = cd off := by
  rw [den_eq μ cd L env g r _ h trivial]; rfl

theorem den_read (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r x : Nat}
    (h : nodeAt g r = some (.read x)) (hx : x < r) : den μ cd L env g r = cd (den μ cd L env g x) := by
  rw [den_eq μ cd L env g r _ h hx]; rfl

theorem den_size (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r : Nat}
    (h : nodeAt g r = some .size) : den μ cd L env g r = cd.size % W := by
  rw [den_eq μ cd L env g r _ h trivial]; rfl

theorem den_value (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r : Nat}
    (h : nodeAt g r = some .value) : den μ cd L env g r = cd.value % W := by
  rw [den_eq μ cd L env g r _ h trivial]; rfl

theorem den_keccak (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r : Nat} {args : List Nat}
    (h : nodeAt g r = some (.keccak args)) (ha : allBelow r args) :
    den μ cd L env g r = cd.hashWords (args.map (den μ cd L env g)) := by
  rw [den_eq μ cd L env g r _ h ha]; rfl

theorem den_hash (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r : Nat} {args : List Nat}
    {cuts : List (Nat × Nat)} (h : nodeAt g r = some (.hash args cuts)) (ha : allBelow r args) :
    den μ cd L env g r = cd.hashParts (args.map (den μ cd L env g)) cuts := by
  rw [den_eq μ cd L env g r _ h ha]; rfl

theorem den_num (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r c : Nat}

    (h : nodeAt g r = some (.num c)) : den μ cd L env g r = c := by
  rw [den_eq μ cd L env g r _ h trivial]; rfl

theorem den_ofWord (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r x : Nat}
    (h : nodeAt g r = some (.ofWord x)) (hx : x < r) : den μ cd L env g r = den μ cd L env g x % μ := by
  rw [den_eq μ cd L env g r _ h hx]; rfl

theorem den_var (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r j : Nat}
    (h : nodeAt g r = some (.var j)) : den μ cd L env g r = env j % μ := by
  rw [den_eq μ cd L env g r _ h trivial]; rfl

theorem den_op (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r : Nat} {o : Op} {args : List Nat}
    (h : nodeAt g r = some (.op o args)) (ha : allBelow r args) :
    den μ cd L env g r = o.eval (args.map (den μ cd L env g)) := by
  rw [den_eq μ cd L env g r _ h ha]; rfl

theorem den_pick (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r mask j : Nat} {table : List Nat}
    (h : nodeAt g r = some (.pick table mask j)) :
    den μ cd L env g r = nth table (Nat.land (env j) mask) % μ := by
  rw [den_eq μ cd L env g r _ h trivial]; rfl

theorem den_loop (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r b count j : Nat} {init : List Nat}
    (h : nodeAt g r = some (.loop b count init j)) (hcount : count < r) (hinit : allBelow r init) :
    den μ cd L env g r = nth (L.turned b (den μ cd L env g count) (init.map (den μ cd L env g))) j % μ := by
  rw [den_eq μ cd L env g r _ h ⟨hcount, hinit⟩]; rfl

theorem den_wvar (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r j : Nat}
    (h : nodeAt g r = some (.wvar j)) : den μ cd L env g r = env j := by
  rw [den_eq μ cd L env g r _ h trivial]; rfl

theorem den_wloop (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r b count j : Nat} {init : List Nat}
    (h : nodeAt g r = some (.wloop b count init j)) (hcount : count < r) (hinit : allBelow r init) :
    den μ cd L env g r = nth (L.turned b (den μ cd L env g count) (init.map (den μ cd L env g))) j := by
  rw [den_eq μ cd L env g r _ h ⟨hcount, hinit⟩]; rfl

theorem bodyAt_lt : ∀ (bodies : List Body) (b : Nat) (B : Body), bodyAt bodies b = some B → b < bodies.length
  | [], _, _, h => by simp [bodyAt] at h
  | _ :: _, 0, _, _ => by simp
  | _ :: l, b + 1, B, h => by
      have := bodyAt_lt l b B (by simpa [bodyAt] using h)
      simp
      omega

/-- Among the loops of the first `n` bodies, body `b` below `n` is turned
    with the loops of the bodies before it. -/
theorem loopsBelow_at (μ : Nat) (cd : Call) {bodies : List Body} {b : Nat} {B : Body} (h : bodyAt bodies b = some B) :
    ∀ (n : Nat), b < n → ∀ (r : Nat) (σ : List Nat),
      (loopsBelow μ cd bodies n).turned b r σ =
        turns μ cd (loopsBelow μ cd bodies b) B.nodes B.next B.next.length r σ
  | 0, hb, _, _ => by omega
  | n + 1, hb, r, σ => by
      simp only [loopsBelow]
      by_cases hn : b = n
      · subst hn
        simp [h]
      · rw [ite_eq_right hn]
        exact loopsBelow_at μ cd h n (by omega) r σ

/-- Among the first `n` bodies, body `f` below `n` as a function is applied
    with the bodies before it. -/
theorem calledBelow_at (μ : Nat) (cd : Call) {bodies : List Body} {f : Nat} {B : Body} (h : bodyAt bodies f = some B) :
    ∀ (n : Nat), f < n → ∀ (args : List Nat),
      (loopsBelow μ cd bodies n).called f args = applied μ cd (loopsBelow μ cd bodies f) B.nodes B.next args
  | 0, hf, _ => by omega
  | n + 1, hf, args => by
      simp only [loopsBelow]
      by_cases hn : f = n
      · subst hn
        simp [h]
      · rw [ite_eq_right hn]
        exact calledBelow_at μ cd h n (by omega) args

/-- A kernel's function `f`: its body applied, seeing the bodies before it. -/
theorem calledOf_at (μ : Nat) (cd : Call) {bodies : List Body} {f : Nat} {B : Body} (h : bodyAt bodies f = some B)
    (args : List Nat) :
    (loopsOf μ cd bodies).called f args = applied μ cd (loopsBelow μ cd bodies f) B.nodes B.next args :=
  calledBelow_at μ cd h bodies.length (bodyAt_lt bodies f B h) args

theorem den_call (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r f j : Nat} {args : List Nat}
    (h : nodeAt g r = some (.call f args j)) (ha : allBelow r args) :
    den μ cd L env g r = nth (L.called f (args.map (den μ cd L env g))) j % μ := by
  rw [den_eq μ cd L env g r _ h ha]; rfl

theorem den_wcall (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r f j : Nat} {args : List Nat}
    (h : nodeAt g r = some (.wcall f args j)) (ha : allBelow r args) :
    den μ cd L env g r = nth (L.called f (args.map (den μ cd L env g))) j := by
  rw [den_eq μ cd L env g r _ h ha]; rfl

/-- A kernel's loop of body `b`: its turns, the body seeing the loops of the
    bodies before it. -/
theorem loopsOf_at (μ : Nat) (cd : Call) {bodies : List Body} {b : Nat} {B : Body} (h : bodyAt bodies b = some B)
    (r : Nat) (σ : List Nat) :
    (loopsOf μ cd bodies).turned b r σ = turns μ cd (loopsBelow μ cd bodies b) B.nodes B.next B.next.length r σ :=
  loopsBelow_at μ cd h bodies.length (bodyAt_lt bodies b B h) r σ

end Adder
