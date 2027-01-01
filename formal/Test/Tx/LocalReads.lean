import Tarn.Tx.LocalCall

namespace Test.Tx.LocalReads
open Tarn Tarn.Tx Tarn.Tx.DAG Tarn.Kernel Tarn.Tx.Procedure.ArrayCall
open Tarn.Tx.Procedure.ArrayCall.Local

-- The word at 32 supplies the address of the second load. Both the
-- load and the calldata size contribute to the value written.
private def rows : Nodes :=
  [.wvar 0, .num 0, .num 1, .word 32, .read 3, .size, .op .add [4,5]]

private def accepts (nodes : Nodes) :=
  let body := Grow.poke 0 1 2 1 6 (.done 2)
  let child : Child := ⟨nodes,⟨[],[],[],[],[],[]⟩,layout [],0,1,2,2,0,[],[],body,none,[]⟩
  let site : Site := ⟨child,0,1,[],{},[1,2,3,4,5,6],1,[]⟩
  site.valid rows [0x56,0x5b,0x5b] 0 2 0 body

#guard accepts rows
#guard !accepts (rows.set 4 (.read 1))
#guard !accepts (rows.set 3 (.word 64))
#guard !accepts (rows.set 5 (.num 32))

-- An account boundary still requires the shifted calldata wrapper.
#guard !projected ⟨0,1⟩ rows rows false 0 [1,2,3,4,5,6] [6]

end Test.Tx.LocalReads
