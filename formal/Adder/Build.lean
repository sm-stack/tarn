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

abbrev K := StateM Build

def emit (n : Node) : K V := fun s => (⟨s.count⟩, ⟨n :: s.rev, s.count + 1⟩)

/-- Calldata word `k` of a call with no selector. -/
def input (k : Nat) : K V := emit (.input (32 * k))

/-- Argument `k` of a Solidity call: the words start after the four selector bytes. -/
def arg (k : Nat) : K V := emit (.input (4 + 32 * k))

def const (c : Nat) : K V := emit (.const c)

instance : HAdd V V (K V) := ⟨fun x y => emit (.add x.id y.id)⟩

instance : HMul V V (K V) := ⟨fun x y => emit (.mul x.id y.id)⟩

/-- The node list a kernel builds, and the positions of its outputs. -/
def compile (k : K (List V)) : List Node × List Nat :=
  let r := Id.run (k.run ⟨[], 0⟩)
  (r.2.rev.reverse, r.1.map (·.id))

/-- What a kernel computes: its output values on the given calldata. -/
def denote (k : K (List V)) (cd : Calldata) : List Nat :=
  (compile k).2.map (den cd noEnv (compile k).1)

end Adder
