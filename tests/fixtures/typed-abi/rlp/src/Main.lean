import Adder.Prelude
open Adder
open Adder.Prelude (BytesSlice)

inductive RlpItem where
  | bytes (s : BytesSlice)
  | list (s : BytesSlice)

section
variable [CallCtx]

-- One canonical short item. Lists are framed without decoding their children.
def parseShort (s : BytesSlice) : Option RlpItem :=
  let tag := s.readByte 0
  let tail : BytesSlice := ⟨wadd s.off 1, wsub s.len 1⟩
  if s.len = 0 then none
  else if tag < 128 then
    if s.len = 1 then some (.bytes s) else none
  else if tag < 184 then
    if tail.len ≠ wsub tag 128 then none
    else if tail.len = 1 ∧ tail.readByte 0 < 128 then none
    else some (.bytes tail)
  else if tag < 192 then none
  else if tag < 248 ∧ tail.len = wsub tag 192 then some (.list tail)
  else none

@[external "parse(bytes)(uint256)"]
def parse (s : BytesSlice) : May Nat := kernel_do
  match parseShort s with
  | none => throw []
  | some item =>
    match item with
    | .bytes b => return b.len
    | .list l => return wadd 256 l.len
end
