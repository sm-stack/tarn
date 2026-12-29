/- Words that are kept below the list, each stored or read back in another
   place. The check refuses them. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

private def refused :=
  refuses tidied.nodes witness cuts code infos program.at0Block program.at0Info
private def stood :=
  stands tidied.nodes witness cuts code infos program.at0Block program.at0Info

/-- The optimizer asked for the room: the source has the list at byte 0. -/
theorem raised : under = [256] := rfl

-- The last of three words that go to memory before the list opens, and the
-- write to the storage that runs between that and their loads.
private def before_ := [0x60,0x80,0x52,0x5f,0x90,0x9f,0x55]
-- Its load, once the list is open.
private def after_ := [0x60,0x80,0x51]
-- The highest word that is kept while the list is open: 0xe0 to 0xff.
private def highest := [0x60,0xe0,0x52]
private def loaded := [0x60,0xe0,0x51]

theorem originalWords : [before_,after_,highest,loaded].all stood = true := by decide +kernel

/-- One byte of the word is where the list begins. -/
theorem rejectOver :
    (refused highest [0x60,0xe1,0x52] && refused highest [0x60,0xff,0x52]) = true := by decide +kernel
/-- So is one of a word that is stored before the list opens. -/
theorem rejectBefore : refused before_ [0x60,0xe1,0x52,0x5f,0x90,0x9f,0x55] = true := by decide +kernel
/-- The place of another word, for the store and for each load. -/
theorem rejectOther :
    (refused highest [0x60,0xc0,0x52] && refused loaded [0x60,0xc0,0x51] &&
     refused after_ [0x60,0x60,0x51]) = true := by decide +kernel

end Verified
