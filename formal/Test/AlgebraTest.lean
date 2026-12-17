import Adder.Gen.GenArr
import Adder.Gen.Gen
import Adder.Proof.Rewrite
import Adder.Proof.PackLow

namespace Adder.Kernel.AlgebraTest
open Simplify
def ctx (nodes : List Node) : Ctx :=
  ⟨Gen.ofList nodes, nodes.length, (Gen.tableOf []).1, 0, [], []⟩

-- A fork on a Boolean also settles the complementary frame. A
-- nonzero word alone cannot justify a single turn.
private def guardCounts := ctx [.wvar 0, .num 1, .op .lt [0,1], .op .iszero [2],
  .op .and [0,1], .op .or [2,3], .op .add [0,1], .op .eq [0,7]]
example : [2,3,4,5].all (isBit guardCounts) = true := by decide +kernel
example : [0,6,7].any (isBit guardCounts) = false := by decide +kernel
example : knowsOk guardCounts [(2,true)] 9 3 false = true := by decide +kernel
example : knowsOk guardCounts [(2,false)] 9 3 true = true := by decide +kernel
#print axioms singleTurn
#print axioms skippedTurn

private def squareCtx (shift : Nat) := ctx [
  .wvar 0, .op .mul [0,0], .op .iszero [0], .op .iszero [2],
  .op .div [1,0], .op .eq [4,0], .op .iszero [5], .num shift,
  .op .shr [7,0], .op .iszero [8], .op .iszero [9],
  .wvar 1, .op .iszero [11], .op .or [8,11], .op .iszero [13]]
example : basic (squareCtx 128) none 10 .and [3,6] = true := by decide +kernel
example : basic (squareCtx 127) none 10 .and [3,6] = false := by decide +kernel
example : basic (squareCtx 128) none 10 .and [3,12] = false := by decide +kernel

private def overflow := Req.nonzero 9 [17] [0]
private def carry := Req.nonzero 12 [17] [0]
example : coalesce (squareCtx 128) [15] [overflow,carry] = [.nonzero 14 [17] [0]] := by decide +kernel
example : coalesce (squareCtx 128) [15] [overflow,.nonzero 12 [18] [0]] =
    [overflow,.nonzero 12 [18] [0]] := by decide +kernel
example : coalesce (squareCtx 128) [15] [overflow,.nonzero 12 [17] [1]] =
    [overflow,.nonzero 12 [17] [1]] := by decide +kernel
example : coalesce (squareCtx 128) [15] [overflow,.ranIf 2 3,carry] =
    [overflow,.ranIf 2 3,carry] := by decide +kernel
example : coalesce (squareCtx 128) [10] [overflow,carry] = [overflow,carry] := by decide +kernel

-- The squeeze turn extracts the top half of a digest through SHL 0.
-- Dropping that truncation needs a word bound on the original input.
private def squeeze (src : Node) (d : Nat := 128) := ctx [
  .wvar 0, .wvar 1, .wvar 2, .wvar 3, .num 128, .op .eq [3,4],
  .num 1, .op .iszero [1], src, .num 0, .op .shl [9,8], .op .shr [4,8], .num d]
example : basic (squeeze (.keccak [0])) none 11 .shr [4,10] = true := by decide +kernel
example : basic (squeeze (.hash [0] [(0,16)])) none 11 .shr [4,10] = true := by decide +kernel
example : basic (squeeze (.wvar 4)) none 11 .shr [4,10] = false := by decide +kernel
example : basic (squeeze (.keccak [0]) 127) none 11 .shr [12,10] = false := by decide +kernel

-- The first array was forwarded by a loop. Its old length is still
-- live under the second base. A different call site or a hidden region
-- must not supply a replacement length.
private def forwarded : CState :=
  ⟨57, [.lit 1, .is 0, .addr 0, .addr 2, .len 1, .len 3],
   [⟨.region 0 32, 0, .arr 2, 0⟩, ⟨.region 2 32, 0, .kept 6, 0⟩]⟩
example : GenArr.callLengths 17 (ctx []) forwarded [([0],[1,3]), ([0],[2,4])] =
    [(4,2)] := by decide +kernel
example : GenArr.callLengths 17 (ctx []) forwarded [([0],[1,2])] = [] := by decide +kernel

-- Returning a new header and payload preserves all caller regions.
-- Even a parked address into the new payload invalidates this prefix.
example : WordCopy.prefixOk 3 32 forwarded = true := by decide +kernel
example : WordCopy.prefixOk 2 32 forwarded = false := by decide +kernel
example : WordCopy.prefixOk 3 32
    { forwarded with mem := Seg.word 0 (.addr 4) :: forwarded.mem } = false := by decide +kernel
#print axioms WordCopy.afterAllocCall

private def extracted (m s : Nat) := ctx [
  .word 0, .num m, .num s, .op .shr [2,0], .op .and [3,1],
  .op .not [0], .op .shr [2,5], .op .and [6,1]]
example : basic (extracted 15 0) none 7 .sub [1,4] = true := by decide +kernel
example : basic (extracted 15 252) none 7 .sub [1,4] = true := by decide +kernel
example : basic (extracted 15 253) none 7 .sub [1,4] = false := by decide +kernel
example : basic (extracted 14 252) none 7 .sub [1,4] = false := by decide +kernel
example : basic (extracted 15 252) none 4 .sub [1,4] = false := by decide +kernel

private def patched (byte : Nat) := recut (ctx [.num 0x123456,.num 0x120056,.num byte])
  [0] [(29,3)] [1,2,1] [(29,1),(31,1),(31,1)]
example : patched 0x34 = true := by decide +kernel
example : patched 0x35 = false := by decide +kernel

-- A turn reads its table and merely carries the other array through.
private def carried : List Node := [.avar 0,.alit [5,6],.num 0,.aget 1 2]
example : GenArr.usesArray carried 0 = false := by decide +kernel
example : GenArr.usesArray carried 1 = true := by decide +kernel
example : GenArr.usesArray (carried ++ [.alen 0]) 0 = true := by decide +kernel

private def masked := ctx [.wvar 0, .num 31, .op .and [0,1], .num 0,
  .op .iszero [0], .op .iszero [4], .op .add [2,1], .op .addmod [2,1,3],
  .word 0, .op .add [8,1], .op .addmod [8,1,3], .op .and [0,0]]
example : countWord masked 2 = true := by decide +kernel
example : allowed masked [7] (.loop 7 2 [] [] (.word 0)) = true := by decide +kernel
example : allowed masked [7] (.loop 7 11 [] [] (.word 0)) = false := by decide +kernel

private def counts := ctx [.wvar 0, .word 0, .num 31,
  .op .and [2,0], .op .or [1,2], .op .xor [1,2], .op .mod [0,2],
  .op .div [1,0], .op .shr [0,1], .op .lt [0,2], .op .eq [0,2],
  .op .iszero [0], .op .addmod [0,0,2], .op .mulmod [0,0,2], .op .byte [0,0],
  .op .or [0,2], .op .xor [0,2], .op .div [0,2], .op .shr [2,0], .op .mod [0,0]]
example : [3,4,5,6,7,8,9,10,11,12,13,14].all (wraps counts) = true := by decide +kernel
example : [15,16,17,18,19].any (wraps counts) = false := by decide +kernel

example : wraps masked 11 = false := by decide +kernel
example : basic masked none 4 .eq [0,3] = true := by decide +kernel
example : basic masked none 4 .eq [3,0] = true := by decide +kernel
example : basic masked none 4 .iszero [5] = true := by decide +kernel
example : basic masked none 0 .iszero [4] = false := by decide +kernel
example : basic masked none 7 .mod [6,3] = true := by decide +kernel
example : basic masked none 10 .mod [9,3] = false := by decide +kernel

-- Exercise the scheduled instructions in the Osaka interpreter, including
-- the surviving copies beneath the result and the modulus below two inputs.
private def stackAfter (code : List Nat) (initial : List Nat) : Option (List Nat) :=
  let cd : Call := ⟨fun _ => 0, 0, 0, { hash := fun _ => 0 }⟩
  let rec go : Nat → Machine → Option (List Nat)
    | 0, m => if m.pc == code.length then some m.stack else none
    | n+1, m => if m.pc == code.length then some m.stack else
      match Adder.step cd code m with
      | .next next => go n next
      | _ => none
  go code.length ⟨0,initial,fun _ => 0⟩

example : stackAfter [0x60,9,0x81,0x90,3] [7] = some [2,7] := by decide +kernel
example : stackAfter [0x80,0x60,9,3] [7] = some [2,7] := by decide +kernel
example : stackAfter [0x60,5,0x80,0x82,0x91,8] [7] = some [3,7] := by decide +kernel
example : stackAfter [0x80,0x60,5,0x80,8] [7] = some [3,7] := by decide +kernel
example : stackAfter [0x91,0x60,7] [2,1,0] = some [7,0,1,2] := by decide +kernel
example : stackAfter [0x91,0x81] [2,1,0] = some [1,0,1,2] := by decide +kernel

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
-- The scheduler must leave the scratch reload adjacent to the code copy.
private def reload (extra : List Nat) : Option Nat :=
  let bs := [0x60,1,0x01,0x60,2,0x90,0x60,32,0x39] ++ extra ++ [0x60,32,0x51]
  let c : Ctx := ⟨.nil,0,(Gen.tableOf bs).1,bs.length,bs,[]⟩
  Rom.trace c (Rom.readCode none 1 32 2) 0
example : reload [] = some 12 := by decide +kernel
example : reload [0x61,48,1] = none := by decide +kernel
private def scaled (k p : Nat) := ctx [.word 0,.num k,.num p,.op .shl [1,0]]
example : strength (scaled 255 (2^255)) 3 .mul [0,2] = true := by decide +kernel
example : strength (scaled 3 8) 3 .mul [2,0] = true := by decide +kernel
example : strength (scaled 3 9) 3 .mul [0,2] = false := by decide +kernel
example : strength (scaled 256 (2^256)) 3 .mul [0,2] = false := by decide +kernel

private def reuse (size index value bytes : Nat) := ctx [
  .num 0,.num 1,.num 2,.word 0,.word 32,.anew 2 0,.aset 5 0 3,.aset 6 1 4,
  .num size,.anew 8 0,.aset 9 1 3,.aset 10 0 3,.aset 11 index value,.num bytes]
example : samePrefix (reuse 4 1 4 33) 7 12 13 = true := by decide +kernel
example : samePrefix (reuse 1 1 4 33) 7 12 13 = false := by decide +kernel
example : samePrefix (reuse 4 0 4 33) 7 12 13 = false := by decide +kernel
example : samePrefix (reuse 4 1 3 33) 7 12 13 = false := by decide +kernel
example : samePrefix (reuse 4 1 4 65) 7 12 13 = false := by decide +kernel

example : stackAfter [0x91,3,0x90,0x95,0x90] [1,2,3,4,5,6,7,8] =
    stackAfter [0x96,0x91,3] [1,2,3,4,5,6,7,8] := by decide +kernel
end Adder.Kernel.AlgebraTest
