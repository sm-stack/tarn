/- Hashes of a fixed number of words, as EIP-712 has them for a struct. None
   takes a buffer, so words can stay in memory while one is computed. The names
   are of no contract. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Words

/-- Four words, one of the storage, and the slot that their hash is. -/
@[external "four(uint256,uint256,uint256)(uint256)"]
def four (a b c : U256) : Tx (List Nat) := do
  let nonce ← readSlot 0
  let at_ ← hashBytes (wordsBytes [a.val, b.val, nonce.val, c.val])
  let old ← readSlot at_
  sstore 0 (wadd nonce.val 1)
  sstore at_ c.val
  return [old.val]

/-- An order of twelve words and the digest that is signed for it. -/
@[external "order(address,address,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256)(bytes32)"]
def order (offerer zone : Address) (offer consideration kind start stop zoneHash salt conduit : U256) : Tx (List Nat) := do
  let counter ← readSlot offerer.val
  let hash ← hashBytes (wordsBytes [0xfa445660b7e21515a59617fcd68910b487aa5808b8abda3d78bc85df364b2c2f, offerer.val,
    zone.val, offer.val, consideration.val, kind.val, start.val, stop.val, zoneHash.val, salt.val, conduit.val, counter.val])
  let domain ← readSlot 1
  return [← hashBytes (bytesOf 2 0x1901 ++ bytesOf 32 domain.val ++ bytesOf 32 hash)]

/-- Eighteen words of the storage are read again after a hash of twelve sums of
    them. The stack holds sixteen, and no word can be read a second time: a slot
    changes in between. -/
@[external "pressed(uint256)(bytes32,uint256)"]
def pressed (from_ : U256) : Tx (List Nat) := do
  let w (i : Nat) := readSlot (wadd from_.val i)
  let (a, b, c, d, e, f) := (← w 0, ← w 1, ← w 2, ← w 3, ← w 4, ← w 5)
  let (g, h, i, j, k, l) := (← w 6, ← w 7, ← w 8, ← w 9, ← w 10, ← w 11)
  let (m, n, o, p, q, r) := (← w 12, ← w 13, ← w 14, ← w 15, ← w 16, ← w 17)
  sstore from_.val 0
  let hash ← hashBytes (wordsBytes [wxor a.val g.val, wxor b.val h.val, wxor c.val i.val, wxor d.val j.val,
    wxor e.val k.val, wxor f.val l.val, wxor g.val m.val, wxor h.val n.val, wxor i.val o.val, wxor j.val p.val,
    wxor k.val q.val, wxor l.val r.val])
  let mut out := wxor hash a.val
  out := wadd (wmul out 3) b.val
  out := wadd (wmul out 3) c.val
  out := wadd (wmul out 3) d.val
  out := wadd (wmul out 3) e.val
  out := wadd (wmul out 3) f.val
  out := wadd (wmul out 3) g.val
  out := wadd (wmul out 3) h.val
  out := wadd (wmul out 3) i.val
  out := wadd (wmul out 3) j.val
  out := wadd (wmul out 3) k.val
  out := wadd (wmul out 3) l.val
  out := wadd (wmul out 3) m.val
  out := wadd (wmul out 3) n.val
  out := wadd (wmul out 3) o.val
  out := wadd (wmul out 3) p.val
  out := wadd (wmul out 3) q.val
  out := wadd (wmul out 3) r.val
  return [hash, out]

tx_dispatch dispatch [four, order, pressed]

end Words
