import Adder.Prelude
open Adder.Surface

namespace Inbox

structure Receipt where
  owner : Address
  digest : Bytes32
  accepted : Bool

@[external]
def inspect [CallCtx] (owner : Address) (expected : Bytes32) (enabled : Bool)
    (payload : BytesSlice) (proof : Array Bytes32) (index : U256) : May (Receipt × Bytes32) := do
  require! index.val < proof.size
  let digest := payload.keccak
  let node := proof[index.val]?.getD 0
  return (⟨owner, digest, enabled && (node == expected)⟩, node)

end Inbox
