/-
Writing kernels: each operation appends a node and returns its position, so a
kernel written with `do` is its own node list.
-/
import Adder.Lang

namespace Adder

/-- A value in a kernel under construction: the position of its node. -/
structure V where
  id : Nat

structure Build where
  /-- Nodes so far, newest first. -/
  rev : List Node
  count : Nat
  /-- Loop bodies so far, oldest first. -/
  bodies : List Body
  /-- Nodes required to be nonzero, each with the data to revert with, newest first. -/
  requires : List (Nat × List Nat) := []
  /-- What the field arithmetic is modulo. `compile` starts from the
      modulus a kernel has by default (`Lang.lean`); `modulo` names another. -/
  modulus : Nat
  /-- Functions are written in place where they are called (`inPlace`). -/
  flat : Bool := false

abbrev K := StateM Build

def emit (n : Node) : K V := fun s => (⟨s.count⟩, { s with rev := n :: s.rev, count := s.count + 1 })

/-- This kernel's field arithmetic is modulo `m`. Without it the modulus is
    the BN254 scalar field's order. It is said before any node: what a
    kernel already holds was written for the modulus it had (a table's
    entries are reduced as they are written), so after a node `modulo`
    leaves the modulus 0. Nothing is proved of a kernel whose modulus is 0,
    and neither the exporter nor the generator takes one. -/
def modulo (m : Nat) : K Unit := fun s => ((), { s with modulus := if s.count == 0 then m else 0 })

/-- Call word `k` of a call with no selector. -/
def input (k : Nat) : K V := emit (.input (32 * k))

/-- Argument `k` of a Solidity call: the words start after the four selector bytes. -/
def arg (k : Nat) : K V := emit (.input (4 + 32 * k))

def const (c : Nat) : K V := emit (.const c)

instance : HAdd V V (K V) := ⟨fun x y => emit (.add x.id y.id)⟩

instance : HMul V V (K V) := ⟨fun x y => emit (.mul x.id y.id)⟩

/-- A word in a kernel under construction: a node kept as it is, not reduced.
    Comparisons and shifts work on words. -/
structure Word where
  id : Nat

def emitWord (n : Node) : K Word := fun s => (⟨s.count⟩, { s with rev := n :: s.rev, count := s.count + 1 })

/-- Argument `k` of a Solidity call, as the word it is. -/
def argWord (k : Nat) : K Word := emitWord (.word (4 + 32 * k))

/-- The calldata word at byte offset `off`, as it is. -/
def wordAt (off : Nat) : K Word := emitWord (.word off)

/-- The calldata word at the byte offset the word `x` is. The read is the
    EVM's: past the end of the data it finds what the call's data function
    has there, zeros in a real call. A kernel that must not read past the
    end requires so, with `calldataSize`. -/
def read (x : Word) : K Word := emitWord (.read x.id)

/-- The length of the call's data, in bytes. -/
def calldataSize : K Word := emitWord .size

/-- The value sent with the call. -/
def sentValue : K Word := emitWord .value

/-- The hash of these words, one after another: the chain's, Keccak-256 on
    the EVM. -/
def hashWords (words : List Word) : K Word := emitWord (.keccak (words.map (·.id)))

/-- This number as a word. -/
def num (c : Nat) : K Word := emitWord (.num c)

/-- A word read as a field element: its residue. -/
def Word.toField (x : Word) : K V := emit (.ofWord x.id)

/-- A field element is a word below p. -/
def V.asWord (x : V) : Word := ⟨x.id⟩

/-- A word among a kernel's outputs, which are listed as `V`. -/
def Word.asOutput (x : Word) : V := ⟨x.id⟩

/-- The field element `-x`. -/
def neg (x : V) : K V := emit (.neg x.id)

instance : HSub V V (K V) := ⟨fun x y => do
  let minus ← neg y
  emit (.add x.id minus.id)⟩

/-- `x` shifted right by `k` bits. -/
def shr (k : Nat) (x : Word) : K Word := do
  emitWord (.op .shr [(← emitWord (.num k)).id, x.id])

/-- 1 where the two are equal, 0 where they are not. -/
def equal (x y : Word) : K Word := emitWord (.op .eq [x.id, y.id])

/-- 1 where `x` is below `y`, 0 where it is not. -/
def below (x y : Word) : K Word := emitWord (.op .lt [x.id, y.id])

/-- 1 where `x` is zero, 0 where it is not: also the negation of a 0-or-1 word. -/
def isZero (x : Word) : K Word := emitWord (.op .iszero [x.id])

/-- Bitwise and: on 0-or-1 words, both. -/
def both (x y : Word) : K Word := emitWord (.op .and [x.id, y.id])

/-! Arithmetic on words is the EVM's (`Op.eval`): it wraps at 2^256 and asks
    nothing. A kernel that must not wrap says so with `require`. Each
    function here is one instruction, with its first argument on top of the
    stack; a shift by a constant first makes the constant a word. -/

instance : HAdd Word Word (K Word) := ⟨fun x y => emitWord (.op .add [x.id, y.id])⟩

instance : HSub Word Word (K Word) := ⟨fun x y => emitWord (.op .sub [x.id, y.id])⟩

instance : HMul Word Word (K Word) := ⟨fun x y => emitWord (.op .mul [x.id, y.id])⟩

/-- The quotient, 0 where `y` is zero. -/
instance : HDiv Word Word (K Word) := ⟨fun x y => emitWord (.op .div [x.id, y.id])⟩

/-- The remainder, 0 where `y` is zero. -/
instance : HMod Word Word (K Word) := ⟨fun x y => emitWord (.op .mod [x.id, y.id])⟩

/-- Bitwise or: on 0-or-1 words, either. -/
def either (x y : Word) : K Word := emitWord (.op .or [x.id, y.id])

/-- Bitwise exclusive or. -/
def xor (x y : Word) : K Word := emitWord (.op .xor [x.id, y.id])

/-- Every bit flipped. -/
def flip (x : Word) : K Word := emitWord (.op .not [x.id])

def clz (x : Word) : K Word := emitWord (.op .clz [x.id])

/-- `x` shifted left by `k` bits, within 2^256. -/
def shl (k : Nat) (x : Word) : K Word := do
  emitWord (.op .shl [(← emitWord (.num k)).id, x.id])

/-- `x` shifted left by as many bits as the word `s` says: 0 from 256 on. -/
def shlBy (s x : Word) : K Word := emitWord (.op .shl [s.id, x.id])

/-- `x` shifted right by as many bits as the word `s` says: 0 from 256 on. -/
def shrBy (s x : Word) : K Word := emitWord (.op .shr [s.id, x.id])

/-- The same for a signed number: the sign fills in from the left. -/
def sar (s x : Word) : K Word := emitWord (.op .sar [s.id, x.id])

/-- Quotient of signed numbers, rounded toward zero; 0 where `y` is zero. -/
def sdiv (x y : Word) : K Word := emitWord (.op .sdiv [x.id, y.id])

/-- Remainder of signed numbers, with the sign of `x`; 0 where `y` is zero. -/
def smod (x y : Word) : K Word := emitWord (.op .smod [x.id, y.id])

/-- 1 where `x` is below `y` as signed numbers, 0 where it is not. -/
def sbelow (x y : Word) : K Word := emitWord (.op .slt [x.id, y.id])

/-- `x` to the power `y`, within 2^256. -/
def pow (x y : Word) : K Word := emitWord (.op .exp [x.id, y.id])

/-- `(x + y) mod n` on the whole sum; 0 where `n` is zero. -/
def addmod (x y n : Word) : K Word := emitWord (.op .addmod [x.id, y.id, n.id])

/-- `(x * y) mod n` on the whole product; 0 where `n` is zero. -/
def mulmod (x y n : Word) : K Word := emitWord (.op .mulmod [x.id, y.id, n.id])

/-- `x` where `c` is not zero, `y` where it is. Both are part of the kernel;
    the bytecode may compute only the one it needs. -/
def ite (c : Word) (x y : V) : K V := emit (.ite c.id x.id y.id)

/-- The same, choosing between words. -/
def iteWord (c x y : Word) : K Word := emitWord (.ite c.id x.id y.id)

/-- Revert with no data unless `c` is not zero. A loop body cannot require
    anything: a kernel whose body tries always reverts. -/
def require (c : Word) : K Unit := fun s => ((), { s with requires := (c.id, []) :: s.requires })

/-- Revert with these bytes unless `c` is not zero. Where several
    requirements fail, the call reverts with the first one made. -/
def requireWith (c : Word) (data : List Nat) : K Unit := fun s =>
  ((), { s with requires := (c.id, data) :: s.requires })

/-- Revert unless `c` is not zero, with a Solidity custom error that takes no
    arguments: the four bytes of its selector `error`. -/
def requireElse (c : Word) (error : Nat) : K Unit := requireWith c (selectorBytes error)

/-- Revert unless `c` is not zero, as Solidity does where one of its own
    checks fails: with `Panic(uint256)` and this code. -/
def requirePanic (c : Word) (code : Nat) : K Unit :=
  requireWith c (selectorBytes 0x4e487b71 ++ wordBytes code)

/-! Solidity's checked arithmetic: the same operations, with the requirement
    Solidity 0.8 adds, `Panic(0x11)` where the result does not fit and
    `Panic(0x12)` for a division by zero. -/

def checkedAdd (x y : Word) : K Word := do
  let sum ← x + y
  requirePanic (← isZero (← below sum x)) 0x11
  return sum

def checkedSub (x y : Word) : K Word := do
  requirePanic (← isZero (← below x y)) 0x11
  x - y

def checkedMul (x y : Word) : K Word := do
  let product ← x * y
  requirePanic (← either (← isZero x) (← equal (← product / x) y)) 0x11
  return product

def checkedDiv (x y : Word) : K Word := do
  requirePanic y 0x12
  x / y

/-- The turn a loop body is in, known by the number of turns left. -/
structure Turn where
  /-- The body's parameter that holds the turns left. -/
  param : Nat

/-- This turn's constant from a table: `xs[r - 1]` when `r` turns are left, so
    the last turn reads `xs[0]`. That holds while the loop has at most
    `xs.length` turns. With more, the entry is 0 up to the next power of two,
    and from there the index wraps around (`Node.pick`): require a bound on
    the count if that must not happen. -/
def Turn.entry (t : Turn) (xs : List Nat) : K V := fun s =>
  emit (.pick (0 :: xs.map (· % s.modulus)) (maskFor xs.length) t.param) s

/-- The turns left, as a word: the first turn of `n` reads `n`, the last 1. -/
def Turn.left (t : Turn) : K Word := emitWord (.wvar t.param)

/-- A loop: start from a state and apply `body` to it as many times as the
    word `n` says; the result is the final state. The state is the field
    elements `init`, kept as residues, and after them the words `winit`,
    kept as they are. The body is built on its own, and sees nothing but
    the state it is given and which turn it is in: whatever else it needs
    must be a component of the state. It must return as many values of each
    kind as it receives. -/
def loopOf (n : Word) (init : List V) (winit : List Word)
    (body : Turn → List V → List Word → K (List V × List Word)) : K (List V × List Word) := fun s =>
  let k := init.length
  let size := k + winit.length
  -- The body's first nodes are its parameters: residues, then words.
  let params := (List.range k).map Node.var ++ (List.range' k winit.length).map Node.wvar
  let start : Build := { rev := params.reverse, count := size, bodies := s.bodies, modulus := s.modulus, flat := s.flat }
  let (next, inner) := body ⟨size⟩ ((List.range k).map V.mk) ((List.range' k winit.length).map Word.mk) start
  let b := inner.bodies.length
  let bodies := inner.bodies ++ [⟨inner.rev.reverse, next.1.map (·.id) ++ next.2.map (·.id)⟩]
  -- One node of the kernel for each component of the final state.
  let from_ := init.map (·.id) ++ winit.map (·.id)
  let nodes := ((List.range k).map fun j => Node.loop b n.id from_ j) ++
    ((List.range' k winit.length).map fun j => Node.wloop b n.id from_ j)
  -- A requirement made inside the body becomes one that never holds.
  let (nodes, requires) :=
    if inner.requires.isEmpty then (nodes, s.requires)
    else (nodes ++ [Node.num 0], (s.count + size, []) :: s.requires)
  -- A body has the kernel's modulus: `modulo` inside one leaves the kernel 0.
  let modulus := if inner.modulus == s.modulus then s.modulus else 0
  (((List.range k).map fun j => ⟨s.count + j⟩, (List.range' k winit.length).map fun j => ⟨s.count + j⟩),
    { rev := nodes.reverse ++ s.rev, count := s.count + nodes.length, bodies := bodies, requires := requires,
      modulus := modulus, flat := s.flat })

/-- A loop whose state is field elements alone. -/
def loopWith (n : Word) (init : List V) (body : Turn → List V → K (List V)) : K (List V) := do
  let out ← loopOf n init [] fun turn s _ => do return (← body turn s, [])
  return out.1

/-- A loop whose body does not ask which turn it is in. -/
def loop (n : Word) (init : List V) (body : List V → K (List V)) : K (List V) :=
  loopWith n init fun _ => body

/-- A function of the kernel: the number of its body, how many field
    elements and how many words it gives, and the function itself, to write
    in place where the kernel is built with no calls. -/
structure Fn where
  body : Nat
  outs : Nat × Nat
  inline : List V → List Word → K (List V × List Word)

/-- A function of `k` field elements and `w` words. Its body is built on
    its own, like a loop's, and sees nothing but its arguments; it may hold
    loops and call functions made before it. A call of it is a `call` node
    for each field element it gives and a `wcall` node for each word
    (`Fn.call`). A requirement inside a function, like `modulo` there,
    leaves the kernel's modulus 0. -/
def fnOf (k w : Nat) (body : List V → List Word → K (List V × List Word)) : K Fn := fun s =>
  let params := (List.range k).map Node.var ++ (List.range' k w).map Node.wvar
  let start : Build := { rev := params.reverse, count := k + w, bodies := s.bodies, modulus := s.modulus, flat := s.flat }
  let (next, inner) := body ((List.range k).map V.mk) ((List.range' k w).map Word.mk) start
  if s.flat then (⟨0, (next.1.length, next.2.length), body⟩, s)
  else
    let bodies := inner.bodies ++ [⟨inner.rev.reverse, next.1.map (·.id) ++ next.2.map (·.id)⟩]
    let modulus := if inner.modulus == s.modulus && inner.requires.isEmpty then s.modulus else 0
    (⟨inner.bodies.length, (next.1.length, next.2.length), body⟩, { s with bodies := bodies, modulus := modulus })

/-- The function's results on some arguments. -/
def Fn.call (f : Fn) (xs : List V) (ws : List Word) : K (List V × List Word) := fun s =>
  if s.flat then f.inline xs ws s
  else
    let args := xs.map (·.id) ++ ws.map (·.id)
    let nodes := ((List.range f.outs.1).map fun j => Node.call f.body args j) ++
      ((List.range' f.outs.1 f.outs.2).map fun j => Node.wcall f.body args j)
    (((List.range f.outs.1).map fun j => ⟨s.count + j⟩, (List.range' f.outs.1 f.outs.2).map fun j => ⟨s.count + j⟩),
      { s with rev := nodes.reverse ++ s.rev, count := s.count + nodes.length })

/-- The one field element of a function that gives one and no word. -/
def Fn.one (f : Fn) (xs : List V) (ws : List Word) : K V := do
  let (out, _) ← f.call xs ws
  match out with
  | [v] => return v
  | _ => const 0

/-- The same kernel with every function written in place where it is
    called: the nodes of its body there, and no `call`. -/
def inPlace {α : Type} (k : K α) : K α := fun s => k { s with flat := true }

/-- What a kernel builds (`Compiled`, in `Lang.lean`)
: its nodes, the
    positions of its outputs, its loop bodies, what it requires, and its
    modulus, which is the default of `Lang.lean` unless `modulo` named one. -/
def compile (k : K (List V)) : Compiled :=
  let r := k { rev := [], count := 0, bodies := [], modulus := Compiled.empty.modulus }
  ⟨r.2.rev.reverse, r.1.map (·.id), r.2.bodies, r.2.requires.reverse, r.2.modulus⟩

/-- What a kernel computes: its output values on the given calldata, which a
    call returns unless a requirement fails. -/
def denote (k : K (List V)) (cd : Call) : List Nat :=
  (compile k).outs.map
    (den (compile k).modulus cd (loopsOf (compile k).modulus cd (compile k).bodies) noEnv (compile k).nodes)

/-- What a call of a kernel does: it reverts if a requirement fails, with the
    data of the first that does, and returns the outputs if none does. -/
def outcome (k : K (List V)) (cd : Call) : Outcome :=
  outcomeOf (compile k).modulus cd (loopsOf (compile k).modulus cd (compile k).bodies) noEnv (compile k).nodes
    (compile k).outs (compile k).requires

/-- A contract: its functions, each with the selector a call names it by. -/
abbrev Contract := List (Nat × K (List V))

/-- The selector of a call: the first four bytes of its calldata. -/
def selector (cd : Call) : Nat := cd 0 / 2 ^ 224

/-- What a call of a contract does: what the first function with the call's
    selector does, and a revert with no data if no function has it. -/
def dispatch : Contract → Call → Outcome
  | [], _ => .reverts []
  | (sel, k) :: rest, cd => if selector cd = sel then outcome k cd else dispatch rest cd

end Adder
