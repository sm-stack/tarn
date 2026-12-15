import Main
import Parity

-- Independent decoder for the Mode 3 fixture and its mutations. Only the
-- reconstructed raw call enters the bytecode theorem.
namespace Replay

def word (b : ByteArray) (pos len : Nat) : Nat :=
  (b.extract pos (pos+len)).data.foldl (fun n x => n * 256 + x.toNat) 0

def unpack (b : ByteArray) : Option ByteArray := do
  guard (b.size >= 138 && word b 0 4 == Ziren.selector && word b 4 32 == 64 && b[105]! == 3)
  let stop := 100 + word b 68 32
  guard (138 <= stop && stop <= b.size)
  let mut raw := (b.extract 0 68) ++ (ByteArray.mk (Array.replicate 32 0))
  for i in [0:3] do raw := raw.set! (99-i) (Ziren.packetBytes >>> (8*i)).toUInt8
  raw := (raw ++ b.extract 100 138).set! 105 0
  let mut pos := 138
  let hashes := 138 + 4 * Ziren.fieldCount
  for _ in [0:Ziren.fieldCount] do
    if raw.size == hashes then break
    guard (pos+2 <= stop)
    let cmd := word b pos 2
    let n := 4 * (cmd % 32768)
    pos := pos + 2
    guard (n > 0 && raw.size+n <= hashes)
    if cmd >= 32768 then
      guard (pos+n <= stop)
      raw := raw ++ b.extract pos (pos+n)
      pos := pos+n
    else
      raw := raw ++ ByteArray.mk (Array.replicate n 0)
  let endPos := 100 + Ziren.packetBytes
  for _ in [0:3835] do
    if raw.size == endPos then break
    guard (pos+2 <= stop)
    let cmd := word b pos 2
    pos := pos+2
    if cmd >= 32768 then
      let n := 32 * (cmd-32768)
      guard (n > 0 && pos+n <= stop && raw.size+n <= endPos)
      raw := raw ++ b.extract pos (pos+n)
      pos := pos+n
    else
      let src := hashes + 32*cmd
      guard (src+32 <= raw.size)
      raw := raw ++ raw.extract src (src+32)
  guard (pos == stop && raw.size == endPos)
  return raw ++ ByteArray.mk (Array.replicate (Ziren.callBytes-endPos) 0)

def check (data : ByteArray) (accept : Bool) : IO Unit := do
  let cd : Adder.Call := {
    data := fun i => (data[i]?.getD 0).toNat
    size := data.size
    value := 0
    chain := { hash := Adder.ABI.keccak256 }
  }
  match verify cd, accept with
  | .ok [1], true | .error [], false => pure ()
  | _, _ => throw (IO.userError "unexpected Lean verdict")

def flip (data : ByteArray) (pos : Nat) := data.set! pos (data[pos]! ^^^ 1)

def fixture : IO Unit := do
  let raw ← IO.FS.readBinFile ".adder/raw.abi"
  let encoded ← IO.FS.readBinFile "test/mode3.abi"
  unless unpack encoded == some raw do throw (IO.userError "Mode 3 round trip failed")
  check raw true
  for i in [0,36,100,105,106,206825,138,1062,9302,46298,60298,80786,100000,206730] do
    check (flip raw i) false
  let bad := (((raw.set! 1062 1).set! 1063 0).set! 1064 0).set! 1065 127
  check bad false
  check (raw.extract 0 (raw.size-32)) false
  for i in [36,100,106,181613] do
    let some forwarded := unpack (flip encoded i) | throw (IO.userError s!"decoder rejected {i}")
    check forwarded false
  for b in [flip encoded 0, flip encoded 105, flip encoded 138,
            encoded.extract 0 (encoded.size-32)] do
    unless (unpack b).isNone do throw (IO.userError "decoder forwarded malformed call")
  IO.println "Both encodings match. Lean rejected 16 raw and 4 forwarded mutations. Decoder rejected 4."

end Replay

def main : IO Unit := do
  Parity.fixture
  Parity.randomized
  Replay.fixture
