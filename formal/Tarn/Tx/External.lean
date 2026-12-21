/- The Tx specialization of the shared ABI interpreter. A handler is an
   action. Decoding cannot touch the frame, even on a failing call.
   Empty calldata reverts even with value (no receive). encodedCall covers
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

-- Static scalar heads accepted by the ordered reader.
inductive Scalar where
  | word | addr | flag

def param : Scalar → ABI.AbiParam
  | .word => .uint256
  | .addr => .address
  | .flag => .bool

abbrev method (sel : BitVec 32) (pay : Bool) (ps : List Scalar)
    (k : ABI.ParamsType (ps.map param) → Entry) : Method :=
  ⟨sel, ps.map param, fun _ xs => .ok (k xs), pay⟩

end Tarn.Tx.External
