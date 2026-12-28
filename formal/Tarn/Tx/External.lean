/- The Tx specialization of the shared ABI interpreter. A handler is an
   action. Decoding cannot touch the frame, even on a failing call.
   Without a `receive` or a `fallback` what no method takes reverts, empty
   calldata with value too. encodedCall covers
   the handler's returned word list. String ABI encoding is proved separately
   by comparing those bytes with SolidityABI.encodeTuple. -/
import Tarn.Tx.Actions
import Tarn.Surface.Dispatch

namespace Tarn.Tx.External

abbrev Entry := Tx (List Nat)
abbrev Method := ABI.MethodOf Entry

def run (r : May Entry) : Entry :=
  match r with
  | .ok f => f
  | .error e => throw e

def dispatch (ms : List Method) : Entry := fun cd =>
  run (ABI.dispatch ms cd.toCall (.perMethod (.error []))) cd

/-- Replace only calldata. The incoming value is already in the frame balance. -/
def input (m : Method) (vs : List SolidityABI.AbiValue) (cd : TxCall) : TxCall :=
  {cd with toCall := m.input cd.chain vs cd.value}

def invoked (m : Method) (vs : List SolidityABI.AbiValue) (cd : TxCall) : Entry :=
  run (m.handler (input m vs cd).toCall (ABI.decodeArgs m.params vs))

-- What the ordered reader accepts: static scalar heads, and arrays of
-- words or addresses and `bytes` as views of the calldata. The decoder
-- checks where one lies and its length. `CallArray.item` checks elements.
-- It is stricter than Solidity: an offset that is no multiple of 32, or
-- `bytes` whose padding to whole words is cut off, reverts. Of a struct with
-- a dynamic member and of an array of structs the handler gets the place, and
-- `Tx/Place` says what is checked where a part of one is read.
inductive Scalar where
  | word | addr | flag | digest | byte | words | addrs | bytes
  | int (bits : Nat)
  | uint (bits : Nat)
  | tuple (ts : List SolidityABI.AbiType)
  | array (t : SolidityABI.AbiType)

def param : Scalar → ABI.AbiParam
  | .word => .uint256
  | .addr => .address
  | .flag => .bool
  | .digest => .bytes32
  -- A uint8 is a word below 2^8. The table's selector names the type.
  | .byte => .field 256
  | .words => .tail (some .uint256) false
  | .addrs => .tail (some .address) false
  | .bytes => .tail none false
  -- A word that is no number of that width, extended by its sign, reverts.
  | .int bits => .int bits
  -- A uint8 to a uint248: a word that is too large reverts, as for .byte.
  | .uint bits => @ABI.AbiParam.field (2^bits) ⟨Nat.ne_of_gt (Nat.two_pow_pos bits)⟩
  -- One word of the head, the offset. `layoutsOK` refuses a static tuple here.
  | .tuple ts => .tuple ts 1 true
  | .array t => .tail (some t) false

def small (x : Fp 256) : U256 := ⟨x.val,Nat.lt_trans x.bound (by decide)⟩

/-- A decoded `uint` of `bits` bits. -/
def narrow {bits : Nat} (fits : 2^bits ≤ 2^256) (x : Fp (2^bits)) : U256 := ⟨x.val,Nat.lt_of_lt_of_le x.bound fits⟩

/-- The decoded view of an array. -/
def list {α : Type} (x : Nat × Nat) : CallArray α := ⟨x.1,x.2⟩

/-- The same for a method: an array or `bytes` with a length of 2^64 or more
    reverts with no data, as Solidity's decoder has it. -/
def sized {α : Type} (x : Nat × Nat) : View (CallArray α) :=
  View.need (decide (x.2 < 2^64)) >>= fun _ => pure (list x)

abbrev method (sel : BitVec 32) (pay : Bool) (ps : List Scalar)
    (k : ABI.ParamsType (ps.map param) → Entry) : Method :=
  ⟨sel, ps.map param, fun _ xs => .ok (k xs), pay⟩

/-- A handler that takes no value, as Solidity's functions without `payable`. -/
def unpaid (f : Entry) : Entry := Core.callValue >>= fun v => Core.req (decide (v = 0)) [] >>= fun _ => f

/-- A handler that returns nothing. -/
def quiet (f : Tx Unit) : Entry := f >>= fun _ => pure []

/-- Whether the calldata has a selector and the table has it too. -/
def named (ms : List Method) (cd : Call) : Bool :=
  decide (4 ≤ dataSize cd) && ms.any fun m => Prelude.selector cd == m.selector.toNat

/-- Solidity's order: `receive` for empty calldata where there is one, then
    the method the selector names, then `fallback`. -/
def route (ms : List Method) (receive : Option Entry) (fallback : Entry) : Entry := fun cd =>
  let rest := if named ms cd.toCall then dispatch ms cd else fallback cd
  match receive with
  | some f => if dataSize cd.toCall = 0 then f cd else rest
  | none => rest

end Tarn.Tx.External
