import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

private def copyWords := [0x81,0x60,5,0x1b,0x90,0x61,0xff,0xff,0x90,0x39]
private def refused := refuses tidied.nodes witness cuts code infos fillBlock fillInfo copyWords

example : stands tidied.nodes witness cuts code infos fillBlock fillInfo copyWords = true := by decide +kernel

-- Read from the last byte of the runtime, scale by 16, or copy to the count.
example : refused (copyWords.set 6 ((code.length-1)/256) |>.set 7 ((code.length-1)%256)) = true := by decide +kernel
example : refused (copyWords.set 2 4) = true := by decide +kernel
example : refused (copyWords.set 8 0x92) = true := by decide +kernel

-- The constructor check discards even a witness that claims a fixed length.
example : checkWith none tidied.nodes witness cuts code fillBlock.body fillInfo.entry fillInfo.out = true := by
  decide +kernel
example : DAG.check tidied.nodes witness cuts code fillBlock.body fillInfo.entry fillInfo.out = false := by
  decide +kernel

end Verified

-- The copy can be a single stride in a proof split into small parts.
namespace Parted

set_option tarn.parts 8 in
tx_segments Zeros.dispatch Verified.code Verified.witness Verified.cuts Verified.states

-- A whole-block fallback would have no proof of the starting position.
example := fillAt

/-- info: 'Parted.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Parted.bytecode

end Parted
