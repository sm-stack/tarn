/- A loop that carries ten words which all start as zero, beside four that it
   only reads. Each of the ten slots at its head could hold each of the words,
   which is 3,628,800 ways, and only what the turn does with them says which it
   is. What the loop computes means nothing. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

storage! Zeros {
  words : Mapping U256 U256
}

/-- `x` after a turn: `y` is the next word that is carried, `step` what the
    turn read and `p` a word that stays. -/
def mix (x y step p : U256) : U256 :=
  ⟨wadd x.val (wxor y.val (wand step.val p.val)),Nat.mod_lt _ (by decide)⟩

@[external "sums(uint256,uint256,uint256,uint256)(uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256)"]
def sums (turns limit fee key : U256) : Tx (List Nat) := do
  let mut a : U256 := 0
  let mut b : U256 := 0
  let mut c : U256 := 0
  let mut d : U256 := 0
  let mut e : U256 := 0
  let mut f : U256 := 0
  let mut g : U256 := 0
  let mut h : U256 := 0
  let mut i : U256 := 0
  let mut j : U256 := 0
  for _ in [0:turns.val] do
    let step ← Zeros.words.get a
    if step = limit then break
    a := mix a b step limit
    b := mix b c step fee
    c := mix c d step key
    d := mix d e step limit
    e := mix e f step fee
    f := mix f g step key
    g := mix g h step limit
    h := mix h i step fee
    i := mix i j step key
    j := mix j a step limit
  Zeros.words.set key b
  return [a.val,b.val,c.val,d.val,e.val,f.val,g.val,h.val,i.val,j.val]

tx_dispatch dispatch [sums]
