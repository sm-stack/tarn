import Tarn.Check
import Tarn.Surface.Expr

namespace Tarn.Kernel.DecodeGapTest

-- PUSH0, [undecoded CALLER], PUSH0, RETURN. The gap is reachable with
-- a nonempty stack. Neither omitting it nor forging a PUSH0 can pass.
private def good : Ctx :=
  ⟨.nil, 0, ((Trie.nil.put 1 0 (.push 0, 1)).put 2 1 (.push 0, 1)).put 3 2 (.ret, 1),
    3, [0x5f, 0x5f, 0xf3], []⟩

private def gap : Ctx :=
  ⟨.nil, 0, ((Trie.nil.put 1 0 (.push 0, 1)).put 3 2 (.push 0, 1)).put 4 3 (.ret, 1),
    4, [0x5f, 0x33, 0x5f, 0xf3], []⟩

example : tableOk good.table good.stop good.code 0 0 = true := by decide +kernel
example : tableOk gap.table gap.stop gap.code 0 0 = false := by decide +kernel
example : tableOk (gap.table.put 2 1 (.push 0, 1)) gap.stop gap.code 0 0 = false := by decide +kernel

end Tarn.Kernel.DecodeGapTest
