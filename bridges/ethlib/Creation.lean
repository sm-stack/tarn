import Tarn.Tx.Flow
namespace Created
@[irreducible] def code : _root_.List _root_.Nat := _root_.Tarn.bytesOf 140 0x73ffffffffffffffffffffffffffffffffffffffff341561001e575f5ffd5b602061050f5f395f5180821015610033575f5ffd5b602061052f5f395f516001600155805f559116805f52600260205260405f20829055905f525f7fddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef60205fa361048361008c5f396104835ff3
end Created
open Tarn.Tx.DAG
namespace Created
def states : List Tarn.Kernel.CState := []
def witness : Witness := ⟨[.num 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001, .num 0x0, .num 0x1, .num 0xffffffffffffffffffffffffffffffffffffffff, .value, .op .iszero [4], .wvar 2, .wvar 3, .op .lt [3, 7], .op .iszero [8], .wvar 7, .wvar 8, .wvar 11, .wvar 13, .op .and [7, 3], .num 0x2, .keccak [14, 15], .wvar 18, .num 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, .wvar 23, .wvar 24],[4, 5, 6, 7, 3, 8, 9, 10, 11, 2, 2, 12, 1, 13, 3, 14, 15, 16, 17, 18, 1, 3, 14, 19, 20],
  [.value, .op .iszero [0], .wvar 2, .wvar 3, .num 0xffffffffffffffffffffffffffffffffffffffff, .op .lt [4, 3], .op .iszero [5], .wvar 7, .wvar 8, .num 0x1, .num 0x1, .wvar 11, .num 0x0, .wvar 13, .num 0xffffffffffffffffffffffffffffffffffffffff, .op .and [3, 14], .num 0x2, .keccak [15, 16], .wvar 18, .num 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, .num 0x0, .num 0xffffffffffffffffffffffffffffffffffffffff, .op .and [3, 21], .wvar 23, .wvar 24],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24],
  [.node ⟨0, .lit 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001, []⟩, .node ⟨4, .is 0, []⟩, .node ⟨5, .is 1, [1]⟩, .node ⟨6, .is 2, []⟩, .node ⟨7, .is 3, []⟩, .node ⟨3, .lit 0xffffffffffffffffffffffffffffffffffffffff, []⟩, .node ⟨8, .is 5, [5, 4]⟩, .node ⟨9, .is 6, [6]⟩, .node ⟨10, .is 7, []⟩, .node ⟨11, .is 8, []⟩, .node ⟨2, .lit 0x1, []⟩, .node ⟨12, .is 11, []⟩, .node ⟨1, .lit 0x0, []⟩, .node ⟨13, .is 13, []⟩, .node ⟨14, .is 15, [4, 5]⟩, .node ⟨15, .lit 0x2, []⟩, .node ⟨16, .is 17, [14, 15]⟩, .node ⟨17, .is 18, []⟩, .node ⟨18, .lit 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, []⟩, .node ⟨14, .is 22, [4, 5]⟩, .node ⟨19, .is 23, []⟩, .node ⟨20, .is 24, []⟩],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 12, 13, 5, 14, 15, 16, 17, 18, 12, 5, 19, 20, 21]⟩
def back : Nat := 0
def cuts : Layout := layout [(0,⟨4,[4, 5]⟩), (27,⟨2,[]⟩), (30,⟨4,[]⟩), (40,⟨5,[8, 9]⟩), (48,⟨2,[]⟩), (51,⟨4,[]⟩), (61,⟨2,[]⟩), (66,⟨2,[]⟩), (69,⟨13,[14, 16]⟩), (86,⟨7,[]⟩), (127,⟨3,[]⟩)] [] 1155
end Created
