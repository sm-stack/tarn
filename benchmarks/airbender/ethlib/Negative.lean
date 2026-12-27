/- Codes that `guarded` refuses. Each differs from `served` in one place that
   the theorem rests on, so a scan that stopped looking there fails here. -/
import Composition

namespace AirFrame

/-- `PUSH20 satellite, PUSH0, NOT`: the operands on top. -/
def operands (sat : Nat) : List Nat := 0x73 :: Tarn.bytesOf 20 sat ++ [0x5f,0x19]

/-- A call of the satellite as the compiler writes it, then STOP. -/
def served : List Nat := operands sat ++ [0xfa,0x61,0x00,0x20,0x57,0x5f,0x5f,0xfd,0x5b,0x00]

example : guarded sat served 0 false 0 = true := by decide +kernel

/-- The call goes to another account. -/
example : guarded sat (operands (sat+1) ++ served.drop 23) 0 false 0 = false := by decide +kernel
/-- The gas operand is 0 and not all of it. -/
example : guarded sat (served.take 22 ++ [0x5f] ++ served.drop 23) 0 false 0 = false := by decide +kernel
/-- The account is a word that the code computed. -/
example : guarded sat ([0x5f,0x35,0x5f,0x19] ++ served.drop 23) 0 false 0 = false := by decide +kernel
/-- Another instruction stands between the operands and the call. -/
example : guarded sat (served.take 23 ++ [0x90] ++ served.drop 23) 0 false 0 = false := by decide +kernel
/-- A call that answers zero goes on to a STOP. -/
example : guarded sat (served.take 24 ++ [0x50,0x00]) 0 false 0 = false := by decide +kernel
/-- It ends in RETURN and not in REVERT. -/
example : guarded sat (served.take 30 ++ [0xf3,0x5b,0x00]) 0 false 0 = false := by decide +kernel
/-- A jump lands on the call with operands of its own. -/
example : guarded sat ([0x00,0x5b] ++ served.drop 23) 0 false 0 = false := by decide +kernel
/-- The code reads that of an account. -/
example : guarded sat (served ++ [0x5b,0x3c]) 0 false 0 = false := by decide +kernel

/-- The real runtime, asked for a satellite at the next address. -/
example : guarded (sat+1) Verified.code 0 false 0 = false := by decide +kernel

/-- Bytes that no jump reaches are data: they may spell a call. -/
example : guarded sat (served ++ [0xfa,0x3c]) 0 false 0 = true := by decide +kernel

end AirFrame
