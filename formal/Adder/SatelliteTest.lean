import Adder.Satellite
import Adder.Gen

namespace Adder.Kernel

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
