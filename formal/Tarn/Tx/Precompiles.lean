/- Public ordered calls use the same precompileWord and precompileBytes
   semantics as the pure helpers. A successful call preserves the store. -/
import Tarn.Tx.Run

namespace Tarn.Tx

/-- A closed call on whole words. Short output is padded on the right.
    Failure reverts even when the continuation ignores the result. -/
def precompile (p : Precompile) (xs : List Nat) : Tx Nat := fun cd own =>
  match precompileWord cd.toCall p (wordsBytes xs) with
  | none => .reverts []
  | some w => .pure w own

/-- ECRecover on the four ABI words of a signature check. -/
def recover (h v r s : Nat) : Tx Nat := fun cd own =>
  match precompileWord cd.toCall .ecRecover ([h,v,r,s].flatMap wordBytes) with
  | none => .reverts []
  | some w => .pure w own

def precompileSlice (p : Precompile) (off len : Nat) : Tx Nat := fun cd own =>
  match precompileWord cd.toCall p (bytesAt cd.data off len) with
  | none => .reverts []
  | some w => .pure w own

/-- Keep the complete response available to relay, replySize and replyWord.
    A second call invalidates this response just as for an external call. -/
def precompileReply (p : Precompile) (xs : List Nat) : Tx (List Nat) := fun cd own =>
  match precompileBytes cd.toCall p (wordsBytes xs) with
  | none => .reverts []
  | some bs => .pure bs own

def precompileSliceReply (p : Precompile) (off len : Nat) : Tx (List Nat) := fun cd own =>
  match precompileBytes cd.toCall p (bytesAt cd.data off len) with
  | none => .reverts []
  | some bs => .pure bs own

end Tarn.Tx
