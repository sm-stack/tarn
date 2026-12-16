import Adder.Proof.SatelliteArray
import Adder.Proof.HeapRegion
import Adder.Gen.Gen

namespace Adder.Kernel

-- Mask high address bits, copy from offset one and pad beyond the code.
private def external : Call :=
  ⟨fun _ => 0, 0, 0, { hash := fun _ => 0, codeAt := fun a => if a = 257 then [1,2,3] else [] }⟩
example : (match step external [0x3c] ⟨0,[2^160+257,1,1,3],fun _ => 7⟩ with
  | .next m => (List.range 5).map m.mem
  | _ => []) = [7,2,3,0,7] := by decide +kernel

example : (List.range 5).map (copyMem id 1 0 4) = [0,0,1,2,3] := by decide +kernel
example : (List.range 5).map (copyMem id 0 1 4) = [1,2,3,4,4] := by decide +kernel

/-- info: 'Adder.Kernel.turnJump_to' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms turnJump_to
/-- info: 'Adder.Kernel.Snapshot.bulk_to' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Snapshot.bulk_to

private def route : Satellite := ⟨257, [0x5f,0x5f,0xf3], 42, 2, 1⟩
example : satelliteOk route route = true := by decide +kernel
example : satelliteOk route { route with code := [0xfe] } = false := by decide +kernel
example : satelliteOk route { route with addr := 258 } = false := by decide +kernel
example : satelliteOk route { route with id := 43 } = false := by decide +kernel
example : satelliteOk route { route with outputs := 2 } = false := by decide +kernel
example : satelliteOk route { route with inputs := 3 } = false := by decide +kernel
example : let p := { route with addr := 256 }; satelliteOk p p = false := by decide +kernel

-- Change the actual PUSH operands while keeping the proved descriptor
-- fixed. This is the same instruction trace required by Dense.stub.
private def callSite (addrLo id width : Nat) : Bool :=
  let code := [0x5b,0x60,id,0x90, 0x90,0x5f,0x52, 0x90,0x60,32,0x52,
    0x90,0x60,64,0x52, 0x60,width,0x5f,0x60,96,0x5f,0x61,1,addrLo,0x5f,0x19,0xfa]
  let c : Ctx := ⟨.nil, 0, (Gen.tableOf code).1, code.length, code, []⟩
  tableOk c.table c.stop code 0 0 && decide (Rom.trace c (Dense.send route 0) 0 = some 26)
    && decide (c.instr 26 = some (.staticcall,1))

example : callSite 1 42 32 = true := by decide +kernel
example : callSite 2 42 32 = false := by decide +kernel
example : callSite 1 43 32 = false := by decide +kernel
example : callSite 1 42 64 = false := by decide +kernel

-- Return the success flag and the word copied from the child. The
-- parent's nonzero call value must not reach the child.
private def nested (child : List Nat) :=
  let cd : Call := ⟨fun _ => 0,0,7,{hash := fun _ => 0, codeAt := fun _ => child}⟩
  exec cd [0xfa,0x5f,0x52,0x60,64,0x5f,0xf3] 20
    ⟨0,[W-1,257,0,32,32,32],fun i => if i = 31 then 42 else 0⟩

private def echoValue := [0x5f,0x35,0x34,0x01,0x5f,0x52,0x60,32,0x5f]

private def returned : Option Outcome → List Nat
  | some (.returns ws) => ws
  | _ => []

example : returned (nested (echoValue ++ [0xf3])) = [1,42] := by decide +kernel
example : returned (nested (echoValue ++ [0xfd])) = [0,42] := by decide +kernel
example : nested [0xfe] = none := rfl
example : nested [] = none := rfl

-- Two live words surround the destination. The child hashes the copied
-- input, then passes that hash to SHA-256 using the same abstract chain.
private def sharedChain (width : Nat) :=
  let child := [0x5f,0x35,0x5f,0x52,0x60,32,0x5f,0x20,0x5f,0x52,
    0x60,32,0x5f,0x60,32,0x5f,0x60,2,0x5f,0x19,0xfa,0x50,0x60,32,0x5f,0xf3]
  let chain : Chain := {
    hash := fun xs => beNat xs 0 + 1
    precompile := fun p xs =>
      if p = .sha256 then some (wordBytes (beNat xs 0 + 2)) else none
    codeAt := fun _ => child }
  let cd : Call := ⟨fun _ => 0,0,0,chain⟩
  let mem := fun i => if i = 31 then 42 else if i = 95 then 7 else 0
  returned (exec cd [0xfa,0x50,0x60,96,0x5f,0xf3] 32 ⟨0,[W-1,257,0,32,32,width],mem⟩)

example : sharedChain 32 = [42,45,7] := by decide +kernel
example : sharedChain 31 ≠ [42,45,7] := by decide +kernel

/-- info: 'Adder.Kernel.satellite_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms satellite_sound
end Adder.Kernel

/-- info: 'Adder.Kernel.Dense.stub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Kernel.Dense.stub
/-- info: 'Adder.Kernel.Dense.frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Kernel.Dense.frame

namespace Adder.Kernel.Dense

-- Scratch behind the satellite input can be opened in a nested loop.
-- The generator needs adjacency by reduction, even for symbolic slots.
example (lo n i : Nat) :
    (regionEnv lo n).base (i+1) = (regionEnv lo n).base i + 32 * (regionEnv lo n).cap i := rfl

example {μ : Nat} {cd : Call} {L : Loops} {g : List Node} {ρ : Nat → Nat}
    {bs : List Bound} {lo n size : Nat} {st : St} {r : Nat}
    (h : BoundsHold μ cd L (aenv (regionEnv lo n) 2 st r) g ρ bs) :
    BoundsHold μ cd L (WordCopy.extend (aenv (regionEnv lo n) 2 st r) 1 lo size) g ρ bs :=
  WordCopy.boundsAt h rfl rfl

-- An array update is not a borrow. Only the original parameter at its
-- own index can be restored from a retained root.
private def input : Ctx := ⟨Gen.ofList [.avar 0, .avar 1], 2, .nil, 0, [], []⟩
example : fixedArray input [7,8] [0,1] 7 0 = true := by decide +kernel
example : fixedArray input [7,8] [1,0] 7 0 = false := by decide +kernel
example : fixedArray input [7,8] [0,1] 8 0 = false := by decide +kernel

-- Hashing and precompiles see the parent's chain. Only the copied
-- calldata window, if present, may be read from the child call.
example : ([.keccak [0], .hashOf [.word 0 0 32],
    .pre .sha256 false [.word 0 0 32], .pre .modexp true [],
    .pre .ecRecover false [], .pre .p256Verify true []] : List Node).all closed = true :=
  by decide +kernel
example : closed (.hashOf [.data 0 1]) = false := by decide +kernel
example : closed (.pre .sha256 true [.data 0 1]) = false := by decide +kernel
example : closed .value = false := by decide +kernel

-- Length after stores into a loop's borrowed input. Changing the
-- loop to return a different array must invalidate the stub premise.
private def throughLoop : List Node :=
  [.avar 0, .num 1, .loop 0 1 [] [0] (.arr 0), .aset 2 1 1]
private def loopCtx : Ctx := ⟨Gen.ofList throughLoop, 4, .nil, 0, [], []⟩
private def borrow (i : Nat) : Body := ⟨[.avar i], [], [0], [], none⟩
example : sameLen loopCtx 3 0 = false := by decide +kernel
example : transformLen [borrow 0] 1 throughLoop loopCtx 3 0 = true := by decide +kernel
example : transformLen [borrow 1] 1 throughLoop loopCtx 3 0 = false := by decide +kernel

private def window : List Node := [.num 68, .num 32, .hashOf [.data 0 1]]
example : covered window 64 100 0 window = true := by decide +kernel
example : covered window 64 99 0 window = false := by decide +kernel
example : covered window 69 100 0 window = false := by decide +kernel
example : covered window 64 100 0 [.hashOf [.data 0 1]] = false := by decide +kernel

private def masked : List Node :=
  [.num 68, .wvar 0, .num 31, .op .and [1,2], .hashOf [.data 0 3]]
example : covered masked 64 99 0 masked = true := by decide +kernel
example : covered masked 64 98 0 masked = false := by decide +kernel
example : covered masked 64 99 4 [.hashOf [.data 0 1]] = false := by decide +kernel
private def nested (i : Nat) : List Node := [.call i [] [] (.word 0)]
private def siblings : List Body :=
  [.plain window [2], .plain [.num 1] [0], .plain (nested 0) [0], .plain (nested 1) [0]]
example : safeBelow siblings 4 (nested 2) = false := by decide +kernel
example : safeBelow siblings 4 (nested 3) = true := by decide +kernel
example : safeBelow siblings 4 [.loop 3 0 [] [] (.word 0)] = true := by decide +kernel
example : safeBelow siblings 4 [.loop 2 0 [] [] (.word 0)] = false := by decide +kernel
example : safeBelow [.plain window [2]] 1 masked = true := by decide +kernel
example : safeBelow [.plain window [2]] 1 [.call 0 [] [] (.word 0)] = false :=
  by decide +kernel

/-- info: 'Adder.Kernel.Dense.sameEval' depends on axioms: [propext] -/
#guard_msgs in
#print axioms sameEval

/-- info: 'Adder.Kernel.Dense.windowEval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms windowEval

/-- info: 'Adder.Kernel.Dense.stubArr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms stubArr

/-- info: 'Adder.Kernel.Dense.arrayFrame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms arrayFrame

/-- info: 'Adder.Kernel.Dense.packArray' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms packArray

/-- info: 'Adder.Kernel.Dense.packetWords' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms packetWords

/-- info: 'Adder.Kernel.Dense.stubArray' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms stubArray

/-- info: 'Adder.Kernel.Dense.finishArray' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms finishArray
end Adder.Kernel.Dense
