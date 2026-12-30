import Tarn
open Tarn.Surface
error! InvalidNode (index : U256) (got : Bytes32)

structure Proof where
  header : CallBytes
  nodes : BytesArray

def inspect [CallCtx] (proof : Proof) : May Bytes32 := kernel_do
  let node ← proof.nodes.getUnchecked 0
  let first := byteAt proof.header.off
  let valid : Bool := first == 1 && !(node.len == 0 || proof.header.len == 0)
  require! valid, InvalidNode 0 node.keccak
  return keccakBytes node.off node.len

def nodeAt [CallCtx] (nodes : BytesArray) (i : U256) : May Bytes32 := kernel_do
  let node ← nodes.getUnchecked i.val
  return node.keccak

def row [CallCtx] (rows : CallArray (CallArray U256)) : May U256 := kernel_do
  let xs ← rows.getUnchecked 0
  require! xs.len > 0
  return xs.getUnchecked 0

open scoped Tarn.Surface.Unchecked in
def count [CallCtx] (seed : U256) : May U256 := kernel_do
  let mut n := seed
  for i in [0:64] do
    n := n + byteAt i
  return n

contract [inspect "inspect((bytes header,bytes[] nodes) proof)(bytes32)", nodeAt "nodeAt(bytes[],uint256)(bytes32)", row "row(uint256[][])(uint256)", count "count(uint256)(uint256)"]
