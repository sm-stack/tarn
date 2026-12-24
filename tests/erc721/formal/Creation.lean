import Tarn.Tx.Flow
namespace Created
@[irreducible] def code : _root_.List _root_.Nat := _root_.Tarn.bytesOf 60 0x3460385760206102d45f395f518073ffffffffffffffffffffffffffffffffffffffff106038576102985261029861003c5f396102b85ff35b5f5ffd
end Created
open Tarn.Tx.DAG
namespace Created
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000
def states : List Tarn.Kernel.CState := []
def witness : Witness := ⟨[.num 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001, .value, .op .iszero [1], .wvar 2, .wvar 3, .num 0xffffffffffffffffffffffffffffffffffffffff, .op .lt [5, 4], .op .iszero [6], .wvar 7, .wvar 8],[1, 2, 3, 4, 5, 6, 7, 8, 9],
  [.value, .op .iszero [0], .wvar 2, .wvar 3, .num 0xffffffffffffffffffffffffffffffffffffffff, .op .lt [4, 3], .op .iszero [5], .wvar 7, .wvar 8],[0, 1, 2, 3, 4, 5, 6, 7, 8],
  [.node ⟨0, .lit 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001, []⟩, .node ⟨1, .is 0, []⟩, .node ⟨2, .is 1, [1]⟩, .node ⟨3, .is 2, []⟩, .node ⟨4, .is 3, []⟩, .node ⟨5, .lit 0xffffffffffffffffffffffffffffffffffffffff, []⟩, .node ⟨6, .is 5, [5, 4]⟩, .node ⟨7, .is 6, [6]⟩, .node ⟨8, .is 7, []⟩, .node ⟨9, .is 8, []⟩],[1, 2, 3, 4, 5, 6, 7, 8, 9]⟩
def back : Nat := 0
def cuts : Layout := layout [(0,⟨2,[1]⟩), (56,⟨3,[]⟩), (4,⟨3,[]⟩), (13,⟨4,[6]⟩), (39,⟨5,[]⟩)] [] 664
end Created
