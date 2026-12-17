import ForksProof
import StopProof

open Adder Adder.Kernel

namespace Scalar.forks

-- Shift the first table piece, exchange the combined failure paths,
-- and exchange the successors of a reversed jump.
example : pieceOk tableT (bytesOf 1025 (codeNat >>> (8 * 1187))) 1 0 = false := by decide +kernel
example : bothZero μ ctx 12 16 s1 ≠ some (s3,s2) := by decide +kernel
example : reversedForkOk μ ctx 10 s92 75 s95 s94 w96 = false := by decide +kernel

end Scalar.forks

namespace Scalar.stop

-- A stop on the continuing path, a continuation on the stopping path,
-- and refinement with the stop node omitted.
example : leaveOk μ inside0 next0 3 (some 17) [(6, false)] 21 s6 s13 = false := by decide +kernel
example : goesOk inside0 (some 17) [(6, true), (11, true)] 21 = false := by decide +kernel
example : endsOk μ srcB0 bfactT0 20 [(21, [0x8a, 0xa0, 0xe1, 0x8c])]
    [(11, [0x8a, 0xa0, 0xe1, 0x8c])] [19] none (some 17) [13] = false := by decide +kernel

-- Wrong successors at both kinds of jump and a dropped loop requirement.
example : turnJumpOk μ inside0 5 s5 6 s10 s9 w11 = false := by decide +kernel
example : forkValOk μ inside0 5 s10 7 s17 s16 w18 = false := by decide +kernel
example : asksOk μ frame src ctx factT 10 Scalar.stopKernel.requires [] [[7, 8, 6, 2]] = false := by
  decide +kernel

end Scalar.stop
