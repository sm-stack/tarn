/-
The limit of `addWithin`: what it refuses, and that it counts one equation
alone. It says nothing of how long an equation takes.
-/
import Tarn.Surface.Read.Link

namespace Test.KernelLimit
open Lean Elab Command Tarn.Read

def slow : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => slow n ((a * 7 + n) % 1000003)

/-- `slow n 1 = r` by reflexivity. -/
def equation (n : Nat) (r := slow n 1) : Declaration :=
  let nat := mkConst ``Nat
  let type := mkApp3 (.const ``Eq [1]) nat (mkApp2 (mkConst ``slow) (mkRawNatLit n) (mkRawNatLit 1)) (mkRawNatLit r)
  .thmDecl {name := `Test.KernelLimit.t, levelParams := [], type, value := mkApp2 (.const ``Eq.refl [1]) nat (mkRawNatLit r)}

/-- With a limit in thousands of heartbeats. -/
def within (limit n : Nat) (r := slow n 1) : CoreM (Option Exception) :=
  withOptions (tarn.kernelHeartbeats.set · limit) <| addWithin (equation n r)

def passes (limit n : Nat) : CoreM Bool := do
  let env ← getEnv
  try return (← within limit n).isNone catch _ => return false finally setEnv env

/-- The least limit up to `high` that the equation passes. -/
partial def least (n low high : Nat) : CoreM Nat := do
  if high - low ≤ 1 then return high
  let mid := (low + high) / 2
  if ← passes mid n then least n low mid else least n mid high

-- What the kernel checked in this thread before changes nothing. `addDecl` starts
-- the count again by itself today, so this would pass without a thread for each
-- equation too: it is here for the day when it does not.
run_cmd liftCoreM do
  let env ← getEnv
  let first ← least 500 0 1000
  withOptions (Elab.async.set · false) <| addDecl (equation 5000)
  setEnv env
  let again ← least 500 0 1000
  unless first == again && 1 < first && first < 1000 do throwError "{first}, then {again}"

-- A limit that is passed is said, and leaves no name behind.
/--
error: Lean's kernel did not finish an equation in 10 thousand heartbeats (`set_option tarn.kernelHeartbeats`). Try splitting the function into smaller `internal` helpers.
-/
#guard_msgs in
run_cmd liftCoreM do discard <| within 10 2000

/--
error: Lean's kernel did not finish an equation in 1 million heartbeats (`set_option tarn.kernelHeartbeats`). Try splitting the function into smaller `internal` helpers.
-/
#guard_msgs in
run_cmd liftCoreM do discard <| within 1000 20000

run_cmd liftCoreM do
  let env ← getEnv
  try discard <| within 10 2000 catch _ => pure ()
  if (← getEnv).contains `Test.KernelLimit.t then throwError "the name stayed"
  setEnv env

-- A false equation is an error of the kernel and not of the limit.
run_cmd liftCoreM do
  let env ← getEnv
  let some e ← within 100000 20 0 | throwError "accepted"
  let text ← e.toMessageData.toString
  unless text.startsWith "(kernel) declaration type mismatch" do throwError text
  setEnv env

-- What an equation took counts for the command that asked for it.
run_cmd liftCoreM do
  let env ← getEnv
  let before ← IO.getNumHeartbeats
  discard <| within 100000 2000
  unless (← IO.getNumHeartbeats) - before > 100000 do throwError "not counted"
  setEnv env

end Test.KernelLimit
