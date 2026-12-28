-- SPDX-License-Identifier: MIT
/- MerkleProofLib.sol of Solady: whether a leaf is in a tree, where each pair
   is hashed with the lower word first. README.md says why the two functions
   for many leaves at once are not here. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Merkle

/-- KECCAK256 of the two words, the lower one first. -/
def pair (a b : Bytes32) : Tx Bytes32 := do
  let h ← if b.val < a.val then Core.hashPacked [(b.val,0,32),(a.val,0,32)] else Core.hashPacked [(a.val,0,32),(b.val,0,32)]
  return Word256.ofNat h

/-- The root that a proof leads to from a leaf. -/
def climb (proof : CallArray Bytes32) (leaf : Bytes32) : Tx Bytes32 := do
  let mut node := leaf
  for i in [0:proof.len] do
    node ← pair node (← proof.item i)
  return node

@[external "verify(bytes32[],bytes32,bytes32)(bool)"]
def verify (proof : CallArray Bytes32) (root leaf : Bytes32) : Tx Bool := do
  return decide ((← climb proof leaf) = root)

@[external "verifyCalldata(bytes32[],bytes32,bytes32)(bool)"]
def verifyCalldata (proof : CallArray Bytes32) (root leaf : Bytes32) : Tx Bool := do
  return decide ((← climb proof leaf) = root)

end Merkle

open Merkle

tx_dispatch dispatch [verify, verifyCalldata]
