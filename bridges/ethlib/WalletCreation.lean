import Tarn.Tx.Flow
namespace WalletMade
@[irreducible] def code : _root_.List _root_.Nat := _root_.Tarn.bytesOf 66 0x73ffffffffffffffffffffffffffffffffffffffff341561001e575f5ffd5b60206101315f395f5180821015610033575f5ffd5b165f5560ef6100425f3960ef5ff3
end WalletMade
open Tarn.Tx.DAG
namespace WalletMade
def states : List Tarn.Kernel.CState := []
def witness : Witness := ⟨[.num 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001, .num 0xffffffffffffffffffffffffffffffffffffffff, .value, .op .iszero [2], .wvar 2, .wvar 3, .op .lt [1, 5], .op .iszero [6], .wvar 7, .op .and [5, 1], .num 0x0, .wvar 11, .wvar 12],[2, 3, 4, 5, 1, 6, 7, 8, 10, 1, 9, 11, 12],
  [.value, .op .iszero [0], .wvar 2, .wvar 3, .num 0xffffffffffffffffffffffffffffffffffffffff, .op .lt [4, 3], .op .iszero [5], .wvar 7, .num 0x0, .num 0xffffffffffffffffffffffffffffffffffffffff, .op .and [3, 9], .wvar 11, .wvar 12],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
  [.node ⟨0, .lit 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001, []⟩, .node ⟨2, .is 0, []⟩, .node ⟨3, .is 1, [1]⟩, .node ⟨4, .is 2, []⟩, .node ⟨5, .is 3, []⟩, .node ⟨1, .lit 0xffffffffffffffffffffffffffffffffffffffff, []⟩, .node ⟨6, .is 5, [5, 4]⟩, .node ⟨7, .is 6, [6]⟩, .node ⟨8, .is 7, []⟩, .node ⟨10, .lit 0x0, []⟩, .node ⟨9, .is 10, [4, 5]⟩, .node ⟨11, .is 11, []⟩, .node ⟨12, .is 12, []⟩],[1, 2, 3, 4, 5, 6, 7, 8, 9, 5, 10, 11, 12]⟩
def back : Nat := 0
def cuts : Layout := layout [(0,⟨4,[2, 3]⟩), (27,⟨2,[]⟩), (30,⟨4,[]⟩), (40,⟨5,[6, 7]⟩), (48,⟨2,[]⟩), (51,⟨3,[9]⟩), (55,⟨3,[]⟩)] [] 239
end WalletMade
