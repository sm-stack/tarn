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

abbrev K := StateM Build

def emit (n : Node) : K V := fun s => (⟨s.count⟩, { s with rev := n :: s.rev, count := s.count + 1 })

/-- Calldata word `k` of a call with no selector. -/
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
def shr (k : Nat) (x : Word) : K Word := emitWord (.shr k x.id)

/-- 1 where the two are equal, 0 where they are not. -/
def equal (x y : Word) : K Word := emitWord (.eq x.id y.id)

/-- 1 where `x` is below `y`, 0 where it is not. -/
def below (x y : Word) : K Word := emitWord (.lt x.id y.id)

/-- 1 where `x` is zero, 0 where it is not: also the negation of a 0-or-1 word. -/
def isZero (x : Word) : K Word := emitWord (.isZero x.id)

/-- Bitwise and: on 0-or-1 words, both. -/
def both (x y : Word) : K Word := emitWord (.and x.id y.id)

/-- `x` where `c` is not zero, `y` where it is. Both are part of the kernel;
    the bytecode may compute only the one it needs. -/
def ite (c : Word) (x y : V) : K V := emit (.ite c.id x.id y.id)

/-- The same, choosing between words. -/
def iteWord (c x y : Word) : K Word := emitWord (.ite c.id x.id y.id)

/-- A calldata word used as it is, not as a field element: a number of turns. -/
structure Count where
  off : Nat

/-- Argument `k` of a Solidity call, as a count. -/
def argCount (k : Nat) : Count := ⟨4 + 32 * k⟩

/-- A loop: start from `init` and apply `body` to the state `n` times; the
    result is the final state. The body is built on its own, and sees nothing
    but the state it is given: whatever it needs must be a component of the
    state. It must return as many values as it receives. -/
def loop (n : Count) (init : List V) (body : List V → K (List V)) : K (List V) := fun s =>
  let size := init.length
  -- The body's first nodes are its parameters.
  let start : Build := ⟨((List.range size).map Node.var).reverse, size, s.bodies⟩
  let (next, inner) := body ((List.range size).map V.mk) start
  let b := inner.bodies.length
  let bodies := inner.bodies ++ [⟨inner.rev.reverse, next.map (·.id)⟩]
  -- One node of the kernel for each component of the final state.
  let nodes := (List.range size).map fun j => Node.loop b n.off (init.map (·.id)) j
  ((List.range size).map fun j => ⟨s.count + j⟩,
    { rev := nodes.reverse ++ s.rev, count := s.count + size, bodies := bodies })

/-- What a kernel builds: its nodes, the positions of its outputs, its loop bodies. -/
structure Compiled where
  nodes : List Node
  outs : List Nat
  bodies : List Body

def compile (k : K (List V)) : Compiled :=
  let r := k ⟨[], 0, []⟩
  ⟨r.2.rev.reverse, r.1.map (·.id), r.2.bodies⟩

/-- What a kernel computes: its output values on the given calldata. -/
def denote (k : K (List V)) (cd : Calldata) : List Nat :=
  (compile k).outs.map (den cd (loopsOf cd (compile k).bodies) noEnv (compile k).nodes)

end Adder
