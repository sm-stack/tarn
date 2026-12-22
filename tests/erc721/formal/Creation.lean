import Tarn.Tx.Flow
namespace Created
@[irreducible] def code : _root_.List _root_.Nat := _root_.Tarn.bytesOf 70 0x73ffffffffffffffffffffffffffffffffffffffff341561001e575f5ffd5b602061036a5f395f5180821015610033575f5ffd5b16610324526103246100465f396103445ff3
end Created
open Tarn.Tx.DAG
namespace Created
set_option maxRecDepth 65536
def states : List Tarn.Kernel.CState := []
def witness : Witness := ⟨[.num 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001, .num 0xffffffffffffffffffffffffffffffffffffffff, .value, .op .iszero [2], .wvar 2, .wvar 3, .op .lt [1, 5], .op .iszero [6], .wvar 7, .op .and [5, 1], .wvar 10],[2, 3, 4, 5, 1, 6, 7, 8, 1, 9, 10],
  [.value, .op .iszero [0], .wvar 2, .wvar 3, .num 0xffffffffffffffffffffffffffffffffffffffff, .op .lt [4, 3], .op .iszero [5], .wvar 7, .num 0xffffffffffffffffffffffffffffffffffffffff, .op .and [3, 8], .wvar 10],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],
  [.node ⟨0, .lit 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001, []⟩, .node ⟨2, .is 0, []⟩, .node ⟨3, .is 1, [1]⟩, .node ⟨4, .is 2, []⟩, .node ⟨5, .is 3, []⟩, .node ⟨1, .lit 0xffffffffffffffffffffffffffffffffffffffff, []⟩, .node ⟨6, .is 5, [5, 4]⟩, .node ⟨7, .is 6, [6]⟩, .node ⟨8, .is 7, []⟩, .node ⟨9, .is 9, [4, 5]⟩, .node ⟨10, .is 10, []⟩],[1, 2, 3, 4, 5, 6, 7, 8, 5, 9, 10]⟩
def back : Nat := 0
def cuts : Layout := layout [(0,⟨4,[2, 3]⟩), (27,⟨2,[]⟩), (30,⟨4,[]⟩), (40,⟨5,[6, 7]⟩), (48,⟨2,[]⟩), (51,⟨7,[9]⟩)] [] 804
end Created
