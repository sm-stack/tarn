import Exp64.Pow

open Adder
namespace Scalar

-- Two independent failures and enough conditional arithmetic to split
-- the instruction table across several proofs.
def logarithm (x : Nat) := Exp64.log2 x

def forks : Prog :=
  .req (.op1 .iszero .value) [] <|
  .req (.op1 .iszero (.op2 .lt .size (.num 100))) [] <|
  (show Nat × Prog from reify% logarithm).2

-- State is the accumulator and cursor. The captured limit is slot 2.
-- Return a stop bit, a checked requirement, then the two state words.
def turn : Prog :=
  .let_ (.read (.var 1)) <|
  .let_ (.op1 .iszero (.var 3)) <|
  .let_ (.op2 .and (.var 3) (.num 1)) <|
  .let_ (.op2 .add (.var 0) (.var 3)) <|
  .let_ (.ite (.var 5) (.var 6) (.var 0)) <|
  .let_ (.op2 .add (.var 1) (.num 32)) <|
  .let_ (.ite (.var 4) (.num 1) (.num 0)) <|
  .let_ (.ite (.var 4) (.var 0) (.var 7)) <|
  .let_ (.ite (.var 4) (.var 1) (.var 8)) <|
  .ret [.var 9, .ite (.var 4) (.num 1)
      (.ite (.var 5) (.op1 .iszero (.op2 .lt (.var 2) (.var 3))) (.num 1)),
    .var 10, .var 11]

def stop : Prog :=
  .let_ (.arg 4) <|
  .let_ (.arg 36) <|
  .let_ (.op2 .add (.var 0) (.num 4)) <|
  .let_ (.op2 .add (.var 2) (.num 32)) <|
  .let_ (.read (.var 2)) <|
  .loopE (.var 4) [.num 0, .var 3] [.var 1] [] [[0x8a, 0xa0, 0xe1, 0x8c]]
    none turn (.ret [.var 5])

def forksKernel := Prog.kernel P forks
def stopKernel := Prog.kernel P stop
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
example : forks.checked P = true := by decide +kernel
example : stop.checked P = true := by decide +kernel
end Scalar
