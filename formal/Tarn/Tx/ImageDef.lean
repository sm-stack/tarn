/- Bytes around a frame's checked code, as a source names them: the words of
   what a frame returns, what a constructor installs and the initcode an entry
   embeds. Statement definitions only. Their lemmas are in Image. -/
import Tarn.Tx.Run
import Tarn.Lang
import Tarn.Proof.WordBounds

namespace Tarn.Tx
open Kernel

/-- Word `i` of some bytes, zeros past their end. -/
def wordAt (bs : List Nat) (i : Nat) : Nat := loadWord (fun k => bs.getD k 0) (32*i)

/-- What RETURN of these bytes ends in: words where they are whole words. -/
def output (bs : List Nat) (s : Own) : Run :=
  if bs.length % 32 = 0 then .pure (readWords (fun k => bs.getD k 0) 0 (bs.length/32)) s
  else .raw bs s

/-- The bytes a successful run returns, whichever form it ends in. -/
def returnedBytes : Run → Option (List Nat × Own)
  | .pure ws s => some (wordsBytes ws,s)
  | .raw bs s => some (bs,s)
  | _ => none

/-- Word `i` of a frame's own bytes past its code. Past their end it reads
    zeros, as CODECOPY does. -/
def codeArg (args : List Nat) (i : Nat) : Tx U256 := fun _ s =>
  .pure ⟨wordAt args i,loadWord_lt _ _⟩ s

/-- What a constructor returns: the image and then the immutable words. -/
def deploy (image words : List Nat) : Tx (List Nat) := fun _ s =>
  output (image.map (· % 256) ++ wordsBytes words) s

/-- Bytes that follow the code, such as another contract's initcode, and
    then ABI words. -/
def embed (image words : List Nat) : List Nat := image.map (· % 256) ++ wordsBytes words

end Tarn.Tx
