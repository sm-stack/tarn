import Tarn.Tx.Flow
namespace Created
@[irreducible] def code : _root_.List _root_.Nat := _root_.Tarn.bytesOf 135 0x73ffffffffffffffffffffffffffffffffffffffff341561001e575f5ffd5b60206104c85f395f5180821015610033575f5ffd5b60206104e85f395f51805f559116805f52600160205260405f20829055905f525f7fddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef60205fa36104416100875f396104415ff3
end Created
open Tarn.Tx.DAG
namespace Created
set_option maxRecDepth 65536
def states : List Tarn.Kernel.CState := []
def witness : Witness := ⟨[.num 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001, .num 0x0, .num 0xffffffffffffffffffffffffffffffffffffffff, .value, .op .iszero [3], .wvar 2, .wvar 3, .op .lt [2, 6], .op .iszero [7], .wvar 7, .wvar 8, .wvar 10, .op .and [6, 2], .num 0x1, .keccak [12, 13], .wvar 15, .num 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, .wvar 20, .wvar 21],[3, 4, 5, 6, 2, 7, 8, 9, 10, 1, 11, 2, 12, 13, 14, 15, 16, 1, 2, 12, 17, 18],
  [.value, .op .iszero [0], .wvar 2, .wvar 3, .num 0xffffffffffffffffffffffffffffffffffffffff, .op .lt [4, 3], .op .iszero [5], .wvar 7, .wvar 8, .num 0x0, .wvar 10, .num 0xffffffffffffffffffffffffffffffffffffffff, .op .and [3, 11], .num 0x1, .keccak [12, 13], .wvar 15, .num 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, .num 0x0, .num 0xffffffffffffffffffffffffffffffffffffffff, .op .and [3, 18], .wvar 20, .wvar 21],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21],
  [.node ⟨0, .lit 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001, []⟩, .node ⟨3, .is 0, []⟩, .node ⟨4, .is 1, [1]⟩, .node ⟨5, .is 2, []⟩, .node ⟨6, .is 3, []⟩, .node ⟨2, .lit 0xffffffffffffffffffffffffffffffffffffffff, []⟩, .node ⟨7, .is 5, [5, 4]⟩, .node ⟨8, .is 6, [6]⟩, .node ⟨9, .is 7, []⟩, .node ⟨10, .is 8, []⟩, .node ⟨1, .lit 0x0, []⟩, .node ⟨11, .is 10, []⟩, .node ⟨12, .is 12, [4, 5]⟩, .node ⟨13, .lit 0x1, []⟩, .node ⟨14, .is 14, [12, 13]⟩, .node ⟨15, .is 15, []⟩, .node ⟨16, .lit 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, []⟩, .node ⟨12, .is 19, [4, 5]⟩, .node ⟨17, .is 20, []⟩, .node ⟨18, .is 21, []⟩],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 5, 12, 13, 14, 15, 16, 10, 5, 17, 18, 19]⟩
def back : Nat := 0
def cuts : Layout := layout [(0,⟨4,[3, 4]⟩), (27,⟨2,[]⟩), (30,⟨4,[]⟩), (40,⟨5,[7, 8]⟩), (48,⟨2,[]⟩), (51,⟨4,[]⟩), (61,⟨2,[]⟩), (64,⟨13,[12, 14]⟩), (81,⟨7,[]⟩), (122,⟨3,[]⟩)] [] 1089
end Created
