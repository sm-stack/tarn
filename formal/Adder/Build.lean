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

/-- `x` where `c` is not zero, `y` where it is. Both are part of the kernel;
    the bytecode may compute only the one it needs. -/
def ite (c x y : V) : K V := emit (.ite c.id x.id y.id)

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
