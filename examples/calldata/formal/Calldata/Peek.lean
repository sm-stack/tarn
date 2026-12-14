/-
What a function may read of the call, in a straight line: `peek(i)` returns
the calldata word `i` words after the first argument, the length of the
call's data, and the value sent with it.

The read is the EVM's: past the end of the data it finds zeros in a real
call, and the offset wraps at 2^256 as the EVM's arithmetic does.
-/
import Adder.Prelude

open Adder
open scoped Adder.Prelude

namespace Calldata

def peek (cd : Call) (i : Nat) : List Nat :=
  [cd (36 + i * 32), dataSize cd, callValue cd]

plain_kernel peek

end Calldata
