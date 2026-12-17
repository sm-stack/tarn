import Adder.Prelude

namespace PackedExample
open Adder.Surface Adder.Surface.View

-- The scalar fields are values. The opaque fields are byte offsets.
packedLayout! Packet from 4 [
  version : u8, len : u16, node : bytes 18, owner : bytes 20,
  slice body : len max 64, checksum : u32] exact

def decode : View (List Nat) := adder_do
  let p : Packet ← Packet.read
  return [p.version, p.node, p.owner, p.body, p.len, p.checksum]

-- The same packet, advancing a checked byte cursor at each step.
def sequential : View (List Nat) := adder_do
  let (version, pos) ← Cursor.u8 Cursor.afterSelector
  let (len, node) ← Cursor.u16 pos
  let owner ← Cursor.skip node 18
  let pos ← Cursor.skip owner 20
  let (slice, pos) ← Cursor.takeBytes pos len 64
  let (body, count) := slice
  let (checksum, pos) ← Cursor.u32 pos
  require! (← View.calldataLength) == pos
  return [version, node, owner, body, count, checksum]

plain_kernel decode
plain_kernel sequential

private def packet (size len : Nat) : Call :=
  ⟨fun i => if i == 4 then 7 else if i == 6 then len else
    if i == 48 then 0x12 else if i == 49 then 0x34 else
    if i == 50 then 0x56 else if i == 51 then 0x78 else 0,
    size, 0, {hash := fun _ => 0}⟩

set_option maxRecDepth 4096

example : decode (packet 52 3) = .ok [7,7,25,45,3,0x12345678] := by rfl'
example : sequential (packet 52 3) = decode (packet 52 3) := by rfl'
example : decode (packet 51 3) = .error [] := by rfl'
example : decode (packet 53 3) = .error [] := by rfl'
example : decode (packet 113 64) = .ok [7,7,25,45,64,0] := by rfl'
example : decode (packet 114 65) = .error [] := by rfl'
example : sequential (packet 114 65) = .error [] := by rfl'

end PackedExample
