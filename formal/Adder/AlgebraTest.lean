import Adder.GenArr
import Adder.Gen
import Adder.Simplify
import Adder.PackLow

namespace Adder.Kernel.AlgebraTest
open Simplify
def ctx (nodes : List Node) : Ctx :=
  ⟨Gen.ofList nodes, nodes.length, (Gen.tableOf []).1, 0, [], []⟩

-- One and the same pair of inputs, reduced and unreduced. A replacement
-- in one operand must not change the value at any other use.
def products (m : Nat) := ctx [
  .word 0, .word 32, .num m, .op .mod [0,2], .op .mod [1,2],
  .op .mulmod [3,4,2], .op .mul [3,4], .op .addmod [6,6,2],
  .op .addmod [3,4,2], .op .add [3,4], .op .addmod [9,9,2],
  .num 7, .op .addmod [6,6,11], .op .mulmod [6,6,2], .num 255,
  .op .mul [3,3], .op .addmod [6,15,2]]
example : Simplify.step (products (2^64)) none 7 .addmod [5,5,2] = true := by decide +kernel
example : Simplify.step (products 0) none 7 .addmod [5,5,2] = true := by decide +kernel
example : Simplify.step (products (2^254)) none 10 .addmod [8,8,2] = true := by decide +kernel
example : Simplify.step (products (2^128+1)) none 7 .addmod [5,5,2] = false := by decide +kernel
example : Simplify.step (products (2^255+1)) none 10 .addmod [8,8,2] = false := by decide +kernel
example : Simplify.step (products 17) none 12 .addmod [5,5,2] = false := by decide +kernel
example : Simplify.step (products 17) none 13 .addmod [5,5,2] = false := by decide +kernel
example : Simplify.step (products 17) none 16 .addmod [5,5,2] = false := by decide +kernel
example : Simplify.step (products 128) none 9 .and [9,14] = true := by decide +kernel
example : Simplify.step (products 129) none 9 .and [9,14] = false := by decide +kernel
example : Simplify.step (products 128) none 9 .mod [9,14] = true := by decide +kernel
example : Simplify.step (products 129) none 9 .mod [9,14] = false := by decide +kernel

def lanes := ctx [
  .word 0, .word 32, .word 64, .num 255, .num 8, .num 16,
  .op .and [0,3], .op .and [1,3], .op .shl [4,7], .op .or [6,8],
  .op .shl [5,2], .op .or [9,10], .op .shr [4,11]]
example : Simplify.step lanes none 7 .and [12,3] = true := by decide +kernel
example : Simplify.step lanes none 6 .and [12,3] = false := by decide +kernel
example : Simplify.step lanes none 7 .shr [4,11] = false := by decide +kernel

#print axioms step_ok
#print axioms PackLow.lightBack

-- PUSH0, joining JUMPDEST, a packed copy of 8-byte elements and the
-- short hash suffix. Mutate both the back jump and the final rotation.
def code := bytesOf 44 0x5f5b82809101919061001c565b815160c01b815260080190602001905b8281141561000c5750505091509020
def count (bs : List Nat) (joinPC endPC : Nat) : Option Nat := do
  let c : Ctx := ⟨.nil,0,(Gen.tableOf bs).1,bs.length,bs,[]⟩
  let b ← (GenArr.ForkBlock.packed c 0 0 joinPC 0 ⟨0,[],[]⟩ ⟨endPC,[],[]⟩ `proof).toOption
  return b.consumed
example : count code 1 44 = some 36 := by decide +kernel
example : count code 2 44 = none := by decide +kernel
example : count code 1 43 = none := by decide +kernel
example : count (code.set 35 13) 1 44 = none := by decide +kernel
example : count (code.set 40 0x92) 1 44 = none := by decide +kernel
end Adder.Kernel.AlgebraTest
