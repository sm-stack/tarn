import Adder.Gen.GenArr

namespace Adder.Kernel.FrameLengthTest
open GenArr

-- A conditional call is a guarded turn. Its callee forwards the result
-- of another call through a loop and writes one more slot before returning.
private def nodes : List Node :=
  [.avar 0, .num 0, .call 0 [] [0] (.arr 0), .loop 1 1 [] [2] (.arr 0), .aset 3 1 1]

private def ctx : Ctx := ⟨Gen.ofList nodes, nodes.length, .nil, 0, [], []⟩

private def snapshot (r x : Nat) : CState :=
  ⟨0, [.addr 1, .len 2], [⟨.region r 64, 0, .arr x, 0⟩]⟩

private def callee : View :=
  { env := .root, c := ctx, name := "callee", id := 1, nodes, body := some 2,
    prior := [(snapshot 1 2, "before", "h")] }

example : sameLen ctx 2 4 = false := by decide +kernel
example : resultLengths callee (snapshot 1 4) 2 [4] = [(1, .len 4)] := by decide +kernel
example : WordCopy.rebindOk ctx 1 2 4 (snapshot 1 2) (snapshot 1 4)
    { snapshot 1 4 with tags := [.addr 1, .len 4] } = true := by decide +kernel
-- Neither another region nor a slot below the results is a witness.
example : resultLengths callee (snapshot 2 4) 2 [4] = [] := by decide +kernel
example : resultLengths callee (snapshot 1 4) 1 [4] = [] := by decide +kernel

-- Neutral bitwise operations can expose a hash as a scalar result.
private def hashCtx : Ctx := ⟨Gen.ofList [.num 0, .hash [0] [(0,32)]], 2, .nil, 0, [], []⟩
example : Simplify.matchesNode hashCtx none 1 (.op .or [1,0]) (.hash [0] [(0,32)]) = true := by
  decide +kernel

end Adder.Kernel.FrameLengthTest
