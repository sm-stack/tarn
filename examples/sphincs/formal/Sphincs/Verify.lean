/-
The leanSPHINCS verifier (EthLib's scheme at its layered parameters, as
`LeanSphincsLayeredAsm.sol` computes it), whole, as one ordinary function
of words: the message's digest, the 24 FORS trees, and the three layers of
the hypertree, each a one-time signature of 64 chains and a tree's climb.

It is built from the pieces of `Pieces.lean`: `chainBlock`, four chains,
and `level`, one level of a tree. A FORS tree is the function `forsTree`,
called 24 times, and a layer the function `layer8`, called three times:
the 16 calls of `chainBlock`, the one-time leaf and eight levels. The top
layer's tree has ten, and the last two are written out after the call.
Each of the two writes its results where the hash that takes them reads
them, the optimizer's choice: a FORS tree its pair of nodes into the
bottom layer's encoding, 804 bytes, and `chainBlock` its four ends into
the one-time leaf's 1,056.

Three shapes of this source are for gas and not the scheme's: a chain is
a `choose` of four cases where the scheme has a loop of at most three
steps (`chainIn`), a FORS tree's nine levels are written one by one
(`forsLevel`), and four chains are a function (`chainBlock`). They are a
defect of the optimizer, open in `docs/design/testing.md`.

`verify` first requires what the verifier's code requires of a call, in
that code's order: what the decoder solc made for `verify(bytes32,
bytes32, bytes32, bytes)` checks, each a revert with no data, and then
the verifier's own two, a signature that is not 7,740 bytes and a key
whose low halves are not zero, each a revert with Solidity's
`Error(string)`. Two things of that code are not here. The selector is
not looked at: this is one function, not a contract, and a call with
another selector is answered like any. And solc compares the data's
length as a signed number where this compares it as it is, which is the
same while a call's data is shorter than 2^255 bytes.

Where the verifier ends the call with `false` as soon as an encoding is no
codeword, this computes every layer and says so at the end: the same
answer, at another cost for a signature that is refused.

What a word of the digest means, which bytes each hash takes and where
the signature's fields lie are the verifier's, whose comments say them at
length; nothing here is proved to be EthLib's definition.
-/
import Adder.Read
import Sphincs.Pieces

open Adder

namespace Sphincs

/-- `x` where the bit is 1 and `y` where it is 0, with no branch. -/
def either (bit x y : Nat) : Nat := wxor y (wand (wsub 0 bit) (wxor x y))

/-- One level of a FORS tree, `lam` and `mask` known: the node over `node`
    and its sibling, the 16 bytes of the call's data at `treePtr + 16 +
    16 lam`, in the order bit `lam - 1` of the leaf's index `u` says, under
    the address of a FORS node at level `lam`. `w` is `u * 0x40004`, two
    copies of `u` from which the address's index is cut. -/
def forsLevel (cd : Call) (treeAdrs u w treePtr : Nat) (lam mask : Nat) (node : Nat) : Nat :=
  let bit := wand (wshr (lam - 1) u) 1
  let sibling := cd (wadd treePtr (16 + 16 * lam))
  let fields := wor (wor 17 (wor (wshl 30 (lam % 4)) (wshl 16 (lam / 4)))) (wand (wshr lam w) mask)
  keccakOf cd [(wor treeAdrs fields, 8, 24), (0, 0, 8), (choose bit sibling node, 0, 16), (choose bit node sibling, 0, 16)]

/-- A FORS tree: the pair of nodes its secret and path lead to, in the
    order bit 9 of the leaf's index `u` says. `treeAdrs` is the prefix
    word with the tree's number; the secret is the 16 bytes of the call's
    data at `treePtr + 16`, and the path follows it. -/
@[plain_fn] def forsTree (cd : Call) (treeAdrs u treePtr : Nat) : Nat × Nat :=
  let w := wmul u 0x40004
  let n0 := keccakOf cd [(wor treeAdrs (wor 15 (wor (wshl 30 (wand u 3)) (wshl 14 (wand u 0x3FC)))), 8, 24), (0, 0, 8),
    (cd (wadd treePtr 16), 0, 16)]
  let n1 := forsLevel cd treeAdrs u w treePtr 1 0xFC0700 n0
  let n2 := forsLevel cd treeAdrs u w treePtr 2 0xFC0300 n1
  let n3 := forsLevel cd treeAdrs u w treePtr 3 0xFC0100 n2
  let n4 := forsLevel cd treeAdrs u w treePtr 4 0xFC0000 n3
  let n5 := forsLevel cd treeAdrs u w treePtr 5 0xFC0000 n4
  let n6 := forsLevel cd treeAdrs u w treePtr 6 0xFC0000 n5
  let n7 := forsLevel cd treeAdrs u w treePtr 7 0xFC0000 n6
  let n8 := forsLevel cd treeAdrs u w treePtr 8 0xFC0000 n7
  let n9 := forsLevel cd treeAdrs u w treePtr 9 0xFC0000 n8
  let bit := wand (wshr 9 u) 1
  let last := cd (wadd treePtr 176)
  (either bit last n9, either bit n9 last)

/-- A layer of the hypertree, up to the eighth level of its tree: the 64
    chains of the one-time signature at `layerPtr + 4` under the encoding
    `h`, their leaf, and eight levels up the path at `layerPtr + 1028`;
    and whether the encoding is a codeword, its 64 digits of two bits
    coming to 128. `leaf` is the key's leaf in its tree and `tw` the word
    whose first 8 bytes are the layer and the tree. -/
@[plain_fn] def layer8 (cd : Call) (pkSeed h leaf tw layerPtr : Nat) : Nat × Nat :=
  let seed := wshr 64 pkSeed
  let leafLo := wor (wshl 56 (wand leaf 255)) (wshl 48 (wshr 8 leaf))
  let chainAdrs := wor seed (wor leafLo 1)
  let leafAdrs := wor seed (wor leafLo 2)
  let wots := wadd layerPtr 4
  let (e0, e1, e2, e3) := chainBlock cd h chainAdrs tw wots 0
  let (e4, e5, e6, e7) := chainBlock cd h chainAdrs tw wots 64
  let (e8, e9, e10, e11) := chainBlock cd h chainAdrs tw wots 128
  let (e12, e13, e14, e15) := chainBlock cd h chainAdrs tw wots 192
  let (e16, e17, e18, e19) := chainBlock cd h chainAdrs tw wots 256
  let (e20, e21, e22, e23) := chainBlock cd h chainAdrs tw wots 320
  let (e24, e25, e26, e27) := chainBlock cd h chainAdrs tw wots 384
  let (e28, e29, e30, e31) := chainBlock cd h chainAdrs tw wots 448
  let (e32, e33, e34, e35) := chainBlock cd h chainAdrs tw wots 512
  let (e36, e37, e38, e39) := chainBlock cd h chainAdrs tw wots 576
  let (e40, e41, e42, e43) := chainBlock cd h chainAdrs tw wots 640
  let (e44, e45, e46, e47) := chainBlock cd h chainAdrs tw wots 704
  let (e48, e49, e50, e51) := chainBlock cd h chainAdrs tw wots 768
  let (e52, e53, e54, e55) := chainBlock cd h chainAdrs tw wots 832
  let (e56, e57, e58, e59) := chainBlock cd h chainAdrs tw wots 896
  let (e60, e61, e62, e63) := chainBlock cd h chainAdrs tw wots 960
  let cur := keccakOf cd [(leafAdrs, 8, 24), (tw, 0, 8),
    (e0, 0, 16), (e1, 0, 16), (e2, 0, 16), (e3, 0, 16), (e4, 0, 16), (e5, 0, 16), (e6, 0, 16), (e7, 0, 16), 
    (e8, 0, 16), (e9, 0, 16), (e10, 0, 16), (e11, 0, 16), (e12, 0, 16), (e13, 0, 16), (e14, 0, 16), (e15, 0, 16), 
    (e16, 0, 16), (e17, 0, 16), (e18, 0, 16), (e19, 0, 16), (e20, 0, 16), (e21, 0, 16), (e22, 0, 16), (e23, 0, 16), 
    (e24, 0, 16), (e25, 0, 16), (e26, 0, 16), (e27, 0, 16), (e28, 0, 16), (e29, 0, 16), (e30, 0, 16), (e31, 0, 16), 
    (e32, 0, 16), (e33, 0, 16), (e34, 0, 16), (e35, 0, 16), (e36, 0, 16), (e37, 0, 16), (e38, 0, 16), (e39, 0, 16), 
    (e40, 0, 16), (e41, 0, 16), (e42, 0, 16), (e43, 0, 16), (e44, 0, 16), (e45, 0, 16), (e46, 0, 16), (e47, 0, 16), 
    (e48, 0, 16), (e49, 0, 16), (e50, 0, 16), (e51, 0, 16), (e52, 0, 16), (e53, 0, 16), (e54, 0, 16), (e55, 0, 16), 
    (e56, 0, 16), (e57, 0, 16), (e58, 0, 16), (e59, 0, 16), (e60, 0, 16), (e61, 0, 16), (e62, 0, 16), (e63, 0, 16)]
  let d := wshr 128 h
  let t := wadd (wand d 0x33333333333333333333333333333333) (wand (wshr 2 d) 0x33333333333333333333333333333333)
  let t := wand (wadd t (wshr 4 t)) 0x0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F
  let sum := wand (wshr 120 (wmul t 0x01010101010101010101010101010101)) 255
  ((iterate 8 (cur, leaf, wadd layerPtr 1028, 1) fun _ s => level cd (nodeWord pkSeed) tw s).1, weq sum 128)

/-- 1 where the 7,740 bytes of the call's data from `sig` on are a
    signature of the message under the key, and 0. A function that is
    called: with the checks of `verify` in the same code, the words they
    read stay on the stack under what this computes, out of reach. -/
@[plain_fn] def accepts (cd : Call) (pkSeed pkRoot message sig : Nat) : Nat :=
  let seed := wshr 64 pkSeed
  let rho := cd sig
  -- The digest, two hashes of 80 bytes.
  let d0 := keccakOf cd [(wor seed 12, 8, 24), (0, 0, 8), (message, 0, 32), (rho, 0, 16)]
  let d1 := keccakOf cd [(wor seed (wor 12 (wshl 24 1)), 8, 24), (0, 0, 8), (message, 0, 32), (rho, 0, 16)]
  -- The index of the key, as the low bytes of a prefix word.
  let idxLo := wand (wshr 192 d0) 0xFFFFFF0300000000
  -- The 24 leaves: `d0` with its bytes reversed, then ten bits a tree.
  let m := 0x00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF
  let y := wor (wand (wshr 8 d0) m) (wshl 8 (wand d0 m))
  let m := 0x0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF
  let y := wor (wand (wshr 16 y) m) (wshl 16 (wand y m))
  let m := 0x00000000FFFFFFFF00000000FFFFFFFF00000000FFFFFFFF00000000FFFFFFFF
  let y := wor (wand (wshr 32 y) m) (wshl 32 (wand y m))
  let m := 0x0000000000000000FFFFFFFFFFFFFFFF0000000000000000FFFFFFFFFFFFFFFF
  let y := wor (wand (wshr 64 y) m) (wshl 64 (wand y m))
  let y := wor (wshr 128 y) (wshl 128 y)
  let uu := wor (wshr 26 y) (wshl 230 (wor (wbyte 0 d1) (wshl 8 (wand (wbyte 1 d1) 3))))
  -- The bottom layer: its key's leaf and tree, and its encoding's prefix.
  let leaf0 := wbyte 0 d0
  let tw0 := wand d0 (0xFFFF03 * 2 ^ 224)
  let enc0 := wor seed (wor (wshl 56 leaf0) 4)
  let forsAdrs := wor seed idxLo
  let (l0, r0) := forsTree cd (wor forsAdrs (wshl 24 0)) (wand (wshr 0 uu) 0x3FF) (wadd sig 0)
  let (l1, r1) := forsTree cd (wor forsAdrs (wshl 24 1)) (wand (wshr 10 uu) 0x3FF) (wadd sig 176)
  let (l2, r2) := forsTree cd (wor forsAdrs (wshl 24 2)) (wand (wshr 20 uu) 0x3FF) (wadd sig 352)
  let (l3, r3) := forsTree cd (wor forsAdrs (wshl 24 3)) (wand (wshr 30 uu) 0x3FF) (wadd sig 528)
  let (l4, r4) := forsTree cd (wor forsAdrs (wshl 24 4)) (wand (wshr 40 uu) 0x3FF) (wadd sig 704)
  let (l5, r5) := forsTree cd (wor forsAdrs (wshl 24 5)) (wand (wshr 50 uu) 0x3FF) (wadd sig 880)
  let (l6, r6) := forsTree cd (wor forsAdrs (wshl 24 6)) (wand (wshr 60 uu) 0x3FF) (wadd sig 1056)
  let (l7, r7) := forsTree cd (wor forsAdrs (wshl 24 7)) (wand (wshr 70 uu) 0x3FF) (wadd sig 1232)
  let (l8, r8) := forsTree cd (wor forsAdrs (wshl 24 8)) (wand (wshr 80 uu) 0x3FF) (wadd sig 1408)
  let (l9, r9) := forsTree cd (wor forsAdrs (wshl 24 9)) (wand (wshr 90 uu) 0x3FF) (wadd sig 1584)
  let (l10, r10) := forsTree cd (wor forsAdrs (wshl 24 10)) (wand (wshr 100 uu) 0x3FF) (wadd sig 1760)
  let (l11, r11) := forsTree cd (wor forsAdrs (wshl 24 11)) (wand (wshr 110 uu) 0x3FF) (wadd sig 1936)
  let (l12, r12) := forsTree cd (wor forsAdrs (wshl 24 12)) (wand (wshr 120 uu) 0x3FF) (wadd sig 2112)
  let (l13, r13) := forsTree cd (wor forsAdrs (wshl 24 13)) (wand (wshr 130 uu) 0x3FF) (wadd sig 2288)
  let (l14, r14) := forsTree cd (wor forsAdrs (wshl 24 14)) (wand (wshr 140 uu) 0x3FF) (wadd sig 2464)
  let (l15, r15) := forsTree cd (wor forsAdrs (wshl 24 15)) (wand (wshr 150 uu) 0x3FF) (wadd sig 2640)
  let (l16, r16) := forsTree cd (wor forsAdrs (wshl 24 16)) (wand (wshr 160 uu) 0x3FF) (wadd sig 2816)
  let (l17, r17) := forsTree cd (wor forsAdrs (wshl 24 17)) (wand (wshr 170 uu) 0x3FF) (wadd sig 2992)
  let (l18, r18) := forsTree cd (wor forsAdrs (wshl 24 18)) (wand (wshr 180 uu) 0x3FF) (wadd sig 3168)
  let (l19, r19) := forsTree cd (wor forsAdrs (wshl 24 19)) (wand (wshr 190 uu) 0x3FF) (wadd sig 3344)
  let (l20, r20) := forsTree cd (wor forsAdrs (wshl 24 20)) (wand (wshr 200 uu) 0x3FF) (wadd sig 3520)
  let (l21, r21) := forsTree cd (wor forsAdrs (wshl 24 21)) (wand (wshr 210 uu) 0x3FF) (wadd sig 3696)
  let (l22, r22) := forsTree cd (wor forsAdrs (wshl 24 22)) (wand (wshr 220 uu) 0x3FF) (wadd sig 3872)
  let (l23, r23) := forsTree cd (wor forsAdrs (wshl 24 23)) (wand (wshr 230 uu) 0x3FF) (wadd sig 4048)
  let h0 := keccakOf cd [(enc0, 8, 24), (tw0, 0, 8),
    (l0, 0, 16), (r0, 0, 16), (l1, 0, 16), (r1, 0, 16), (l2, 0, 16), (r2, 0, 16), (l3, 0, 16), (r3, 0, 16), (l4, 0, 16), (r4, 0, 16), (l5, 0, 16), (r5, 0, 16), 
    (l6, 0, 16), (r6, 0, 16), (l7, 0, 16), (r7, 0, 16), (l8, 0, 16), (r8, 0, 16), (l9, 0, 16), (r9, 0, 16), (l10, 0, 16), (r10, 0, 16), (l11, 0, 16), (r11, 0, 16), 
    (l12, 0, 16), (r12, 0, 16), (l13, 0, 16), (r13, 0, 16), (l14, 0, 16), (r14, 0, 16), (l15, 0, 16), (r15, 0, 16), (l16, 0, 16), (r16, 0, 16), (l17, 0, 16), (r17, 0, 16), 
    (l18, 0, 16), (r18, 0, 16), (l19, 0, 16), (r19, 0, 16), (l20, 0, 16), (r20, 0, 16), (l21, 0, 16), (r21, 0, 16), (l22, 0, 16), (r22, 0, 16), (l23, 0, 16), (r23, 0, 16),
    (cd (wadd sig 4240), 0, 4)]
  let (root0, ok0) := layer8 cd pkSeed h0 leaf0 tw0 (wadd sig 4240)
  -- The middle layer signs the bottom layer's root.
  let leaf1 := wbyte 1 d0
  let tw1 := wor (wshl 248 1) (wand (wshl 8 d0) (0xFF03 * 2 ^ 232))
  let h1 := keccakOf cd [(wor seed (wor (wshl 56 leaf1) 4), 8, 24), (tw1, 0, 8), (root0, 0, 16), (cd (wadd sig 5396), 0, 4)]
  let (root1, ok1) := layer8 cd pkSeed h1 leaf1 tw1 (wadd sig 5396)
  -- The top layer signs the middle layer's; its tree has two levels more.
  let b2 := wbyte 2 d0
  let b3 := wand (wbyte 3 d0) 3
  let leaf2 := wor b2 (wshl 8 b3)
  let tw2 := 2 * 2 ^ 248
  let h2 := keccakOf cd [(wor seed (wor (wor (wshl 56 b2) (wshl 48 b3)) 4), 8, 24), (tw2, 0, 8), (root1, 0, 16), (cd (wadd sig 6552), 0, 4)]
  let (node8, ok2) := layer8 cd pkSeed h2 leaf2 tw2 (wadd sig 6552)
  let root2 := (iterate 2 (node8, b3, wadd sig (6552 + 1028 + 128), 9) fun _ s => level cd (nodeWord pkSeed) tw2 s).1
  wand (wand ok0 ok1) (wand ok2 (weq (wand root2 high) pkRoot))

/-- The bytes Solidity reverts with for `Error(string)`, of a text of at
    most 32 characters: the selector, the offset 32, the length, and the
    text in a word. The text is a list of characters and no `String`:
    Lean's strings rest on an axiom, `Classical.choice`, that the theorem
    about this function would then rest on too. -/
def errorBytes (text : List Char) : List Nat :=
  selectorBytes 0x08c379a0 ++ wordBytes 32 ++ wordBytes text.length ++
    (text.map Char.toNat ++ List.replicate (32 - text.length) 0)

/-- "Invalid sig length", the verifier's text for a signature that is not
    7,740 bytes. -/
def sigLengthText : List Char :=
  ['I', 'n', 'v', 'a', 'l', 'i', 'd', ' ', 's', 'i', 'g', ' ', 'l', 'e', 'n', 'g', 't', 'h']

/-- "Invalid public key", its text for a key whose low halves are not zero. -/
def publicKeyText : List Char :=
  ['I', 'n', 'v', 'a', 'l', 'i', 'd', ' ', 'p', 'u', 'b', 'l', 'i', 'c', ' ', 'k', 'e', 'y']

/-- `verify(bytes32 pkSeed, bytes32 pkRoot, bytes32 message, bytes sig)`:
    1 where the signature is one of the message under the key, and 0;
    `off` is the word where the ABI says the signature lies. Before that,
    in the order of the verifier's code: no value is sent; the data holds
    the four words; the signature's offset is below 2^64 and its length
    lies within the data; the length is below 2^64 and the signature lies
    within the data; the signature is 7,740 bytes; the low half of each
    word of the key is zero. -/
def verify (cd : Call) (pkSeed pkRoot message off : Nat) : Outcome :=
  let size := dataSize cd
  .require (wiszero (callValue cd)) [] <|
  .require (wiszero (wlt size 132)) [] <|
  .require (wlt off (2 ^ 64)) [] <|
  .require (wlt (wadd off 35) size) [] <|
  let len := cd (wadd off 4)
  .require (wlt len (2 ^ 64)) [] <|
  .require (wiszero (wlt size (wadd (wadd off len) 36))) [] <|
  .require (weq len 7740) (errorBytes sigLengthText) <|
  .require (wiszero (wor (wshl 128 pkSeed) (wshl 128 pkRoot))) (errorBytes publicKeyText) <|
  .returns [accepts cd pkSeed pkRoot message (wadd off 36)]

/- Read with its functions called, and no kernel with each written out
   where it is called: that one is 24 trees, 48 blocks of chains and three
   layers in a line, and no build would lay it out. -/
plain_kernel verify called

end Sphincs
