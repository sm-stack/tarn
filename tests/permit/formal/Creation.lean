import Tarn.Tx.Flow
namespace Created
@[irreducible] def code : _root_.List _root_.Nat := _root_.Tarn.bytesOf 124 0x3461007857602061042e5f395f518073ffffffffffffffffffffffffffffffffffffffff1061007857602061044e5f395f5180805f55825f52600160205260405f20555f525f7fddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef60205fa36103b261007c5f396103b25ff35b5f5ffd
end Created
open Tarn.Tx.DAG
namespace Created
set_option maxRecDepth 65536
def states : List Tarn.Kernel.CState := []
def witness : Witness := ⟨[.num 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001, .num 0x0, .value, .op .iszero [2], .wvar 2, .wvar 3, .num 0xffffffffffffffffffffffffffffffffffffffff, .op .lt [6, 5], .op .iszero [7], .wvar 7, .wvar 8, .wvar 10, .num 0x1, .keccak [5, 12], .wvar 13, .num 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, .wvar 15, .wvar 16],[2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 11, 12, 13, 14, 15, 16, 17],
  [.value, .op .iszero [0], .wvar 2, .wvar 3, .num 0xffffffffffffffffffffffffffffffffffffffff, .op .lt [4, 3], .op .iszero [5], .wvar 7, .wvar 8, .num 0x0, .wvar 10, .num 0x1, .keccak [3, 11], .wvar 13, .num 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, .wvar 15, .wvar 16],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16],
  [.node ⟨0, .lit 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001, []⟩, .node ⟨2, .is 0, []⟩, .node ⟨3, .is 1, [1]⟩, .node ⟨4, .is 2, []⟩, .node ⟨5, .is 3, []⟩, .node ⟨6, .lit 0xffffffffffffffffffffffffffffffffffffffff, []⟩, .node ⟨7, .is 5, [5, 4]⟩, .node ⟨8, .is 6, [6]⟩, .node ⟨9, .is 7, []⟩, .node ⟨10, .is 8, []⟩, .node ⟨1, .lit 0x0, []⟩, .node ⟨11, .is 10, []⟩, .node ⟨12, .lit 0x1, []⟩, .node ⟨13, .is 12, [4, 12]⟩, .node ⟨14, .is 13, []⟩, .node ⟨15, .lit 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, []⟩, .node ⟨16, .is 15, []⟩, .node ⟨17, .is 16, []⟩],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩
def back : Nat := 0
def cuts : Layout := layout [(0,⟨2,[2]⟩), (120,⟨3,[]⟩), (5,⟨3,[]⟩), (14,⟨4,[7]⟩), (41,⟨3,[]⟩), (50,⟨3,[]⟩), (54,⟨9,[13]⟩), (67,⟨6,[]⟩), (107,⟨3,[]⟩)] [] 946
end Created
