/- Word reads, offsets and validation for ABI arguments. -/
import Tarn.Plain

namespace Tarn.Prelude

/-- ABI argument i after the four-byte selector, zero padded like CALLDATALOAD. -/
def argWord (cd : Call) (i : Nat) := cd (wadd 4 (wmul 32 i))

def selector (cd : Call) := wshr 224 (cd 0)

/-- A word flag for a nonpayable call with at least n static argument words. -/
def matchSelector (cd : Call) (sig n : Nat) :=
  wand (weq (selector cd) sig)
    (wand (wiszero (callValue cd)) (wiszero (wlt (dataSize cd) (4 + 32 * n))))

-- Check head and tail independently of any wrapped address. The head
-- must contain the slot, and the aligned offset must point past that slot
-- with a full length word remaining. Only a valid offset can reach success.
def abiTail (cd : Call) (slot : Nat) (capacity : Nat → Nat) : May (Nat × Nat) :=
  let size := dataSize cd
  let rel := argWord cd slot
  let head := wand (wiszero (wlt size 36)) (wlt slot (wdiv (wsub size 4) 32))
  let aligned := wand (wiszero (wmod rel 32)) (wlt slot (wdiv rel 32))
  let valid := wand (wand head aligned) (wiszero (wlt (wsub size 36) rel))
  let start := wadd rel 36
  let len := cd (wadd rel 4)
  -- Count complete words of room. Never multiply an untrusted count.
  let room := capacity (wdiv (wsub size start) 32)
  let fits := wand valid (wiszero (wlt room len))
  if fits = 0 then throw []
  -- Branchless layouts can execute an unselected route's hash too.
  -- Mask invalid lengths even on paths that skip the requirement.
  else .ok (start, wmul len fits)

/-- Absolute byte offset and length. Require the entire padded tail. -/
def abiBytes (cd : Call) (slot : Nat) : May (Nat × Nat) := abiTail cd slot (fun n => wmul n 32)

/-- Absolute byte offset and number of complete elements. -/
def abiUintArray (cd : Call) (slot : Nat) : May (Nat × Nat) := abiTail cd slot (fun n => n)

-- Validate the parent head before accepting a relative pointer. The
-- subtraction bounds the addition even for a malicious 256-bit offset.
def withAbiPointer (cd : Call) (base slot width : Nat) (k : Nat → May α) : May α :=
  let size := dataSize cd
  let rel := cd (wadd base (wmul slot 32))
  let room := wsub size base
  let head := wand (wiszero (wlt size base)) (wlt slot width)
  let aligned := wand (wiszero (wmod rel 32)) (wiszero (wlt (wdiv rel 32) width))
  let valid := wand (wand head aligned) (wiszero (wlt room rel))
  if valid = 0 then .error [] else
  -- An unselected branch may still compute a hash. At the end of the
  -- input there is no length word, so the tail check masks its length.
  k (choose valid (wadd base rel) size)

def abiPointer (cd : Call) (base slot width : Nat) : May Nat :=
  withAbiPointer cd base slot width Except.ok

def abiTailAt (cd : Call) (base slot : Nat) (capacity : Nat → Nat)
    (width : Nat := wadd slot 1) : May (Nat × Nat) :=
  withAbiPointer cd base slot width fun ptr =>
  let size := dataSize cd
  let start := wadd ptr 32
  let len := cd ptr
  let fits := wand (wiszero (wlt (wsub size ptr) 32))
    (wiszero (wlt (capacity (wdiv (wsub size start) 32)) len))
  if fits = 0 then .error [] else .ok (start, wmul len fits)

def checkedBool (x : Nat) : May Nat := do
  if wlt x 2 = 0 then throw []
  return x

def checkedWord (x bound : Nat) : May Nat :=
  if wlt x bound = 0 then .error [] else .ok x

-- Bias the signed interval across zero into [0, 2^bits) modulo W.
-- Keep the constant on the left. Nat.add recurses on its right argument,
-- so reduction on a symbolic word stops before unfolding a huge literal.
def signedFits (w bits : Nat) : Nat :=
  wlt (wadd (1 <<< (bits - 1)) w) (1 <<< bits)

def checkedSigned (w bits : Nat) : May Nat :=
  if bits = 256 then .ok w
  else if signedFits w bits = 0 then throw []
  else .ok w

def checkedAddress (x : Nat) : May Nat := checkedWord x (1 <<< 160)

end Tarn.Prelude
