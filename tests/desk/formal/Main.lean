/- A desk that lends many tokens, each with a rate model, a cap and a share for
   the desk of its own, all written into the code as such desks do to save
   storage reads. No single code can hold it: the build makes a router and
   facets of it. It is here for its size. Its rates and the addresses of its
   tokens are made up. -/
import Tarn.Tx.Constructor
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Desk

struct! Book { lent : U128, owed : U128, index : U128, earned : U128, stamp : U64 }

storage! S {
  owner : Address,
  paused : Bool,
  books : Mapping Address Book,
  held : Mapping Address (Mapping Address U256),
  debts : Mapping Address (Mapping Address U256)
}

error! NotOwner (caller : Address)
error! Paused
error! OverCap (token : Address) (asked : U256) (cap : U256)
error! Dry (token : Address) (left : U256)
error! Refused (token : Address)
event! Deposited (indexed token : Address) (indexed who : Address) (amount : U256)
event! Withdrawn (indexed token : Address) (indexed who : Address) (amount : U256)
event! Accrued (indexed token : Address) (rate : U256) (index : U256)

/-- A line from `rate` at `start` on. -/
def line (rate start slope used : U256) : Tx U256 := do
  let more ← (← (← used - start) * slope) / (1000000000000000000 : U256)
  rate + more

/-- The interest of a second, in 1e27, where `used` of 1e18 is lent: five lines,
    each with where it starts, what the rate is there and its slope. -/
def curve (r₀ s₀ k₁ r₁ s₁ k₂ r₂ s₂ k₃ r₃ s₃ k₄ r₄ s₄ used : U256) : Tx U256 := do
  if used ≤ k₁ then return (← line r₀ 0 s₀ used)
  if used ≤ k₂ then return (← line r₁ k₁ s₁ used)
  if used ≤ k₃ then return (← line r₂ k₂ s₂ used)
  if used ≤ k₄ then return (← line r₃ k₃ s₃ used)
  line r₄ k₄ s₄ used

/-- What of the token is owed, in 1e18. One unit more is lent than there is, so
    that an empty desk divides by one. -/
def used (lent owed : U256) : Tx U256 := do
  let scaled ← owed * (1000000000000000000 : U256)
  let all ← lent + (1 : U256)
  scaled / all

/-- Adds the interest since the last time to what is owed and lent. -/
def grow (token : Address) (share rate : U256) : Tx Unit := do
  let book ← S.books.at token
  let now ← timestamp
  let last ← Book.stamp.getAt book
  let lent ← Book.lent.getAt book
  let owed ← Book.owed.getAt book
  let index ← Book.index.getAt book
  let passed ← (Word256.ofNat now : U256) - last
  let more ← (← (← owed * rate) * passed) / (1000000000000000000000000000 : U256)
  let ours ← (← more * share) / (10000 : U256)
  Book.owed.setAt book (← owed + more)
  Book.lent.setAt book (← lent + (← more - ours))
  Book.earned.setAt book (← (← Book.earned.getAt book) + ours)
  let next ← index + (← rate * passed)
  Book.index.setAt book next
  Book.stamp.setAt book (Word256.ofNat now)
  Accrued.emit token rate next

def open_ : Tx Unit := do
  Core.req (¬ (← S.paused.get)) Paused

def told (token : Address) (r : Bool × List Nat) : Tx Unit := do
  succeed r
  let n ← replySize r.2
  Core.req (32 ≤ n) (Refused token)
  let word ← replyWord r.2 0
  Core.req (word.val = 1) (Refused token)

def take (token : Address) (cap amount : U256) : Tx U256 := do
  let who := Address.ofWord (← caller)
  let book ← S.books.at token
  let lent ← (← Book.lent.getAt book) + amount
  Core.req (lent.val ≤ cap.val) (OverCap token lent cap)
  Book.lent.setAt book lent
  let mine ← (← S.held.get token who) + amount
  S.held.set token who mine
  let self ← address
  told token (← Tx.call token.val 0 (W - 1) (callData 0x23b872dd [who.val, self, amount.val]))
  Deposited.emit token who amount
  return mine

def give (token : Address) (floor amount : U256) : Tx U256 := do
  let who := Address.ofWord (← caller)
  let book ← S.books.at token
  let lent ← (← Book.lent.getAt book) - amount
  let owed ← Book.owed.getAt book
  Core.req ((← owed + floor).val ≤ lent.val) (Dry token lent)
  Book.lent.setAt book lent
  let mine ← (← S.held.get token who) - amount
  S.held.set token who mine
  told token (← Tx.call token.val 0 (W - 1) (callData 0xa9059cbb [who.val, amount.val]))
  Withdrawn.emit token who amount
  return mine

@[external "setPaused(bool)()"]
def setPaused (on : Bool) : Tx Unit := do
  let who := Address.ofWord (← caller)
  Core.req (who = (← S.owner.get)) (NotOwner who)
  S.paused.set on

@[external "owner()(address)"]
def owner : View Address := S.owner.get

@[external "heldOf(address,address)(uint256)"]
def heldOf (token who : Address) : View U256 := S.held.get token who

/-! ### Usdc -/

def rateOfUsdc (used : U256) : Tx U256 := curve 74890522802292960 1810055270607904256 312920727286827008 641294334510272896 6460577892056108032 453172566389115904 1547402265534731008 32231488663920001024 570881158394968960 5341325414417368064 149617114658532032512 758828123542548096 33461408048625840128 500564828349730258944 used

@[external "rateUsdc(uint256)(uint256)"]
def rateUsdc (used : U256) : Tx U256 := rateOfUsdc used

@[external "depositUsdc(uint256)(uint256)"]
def depositUsdc (amount : U256) : Tx U256 := do
  open_
  let book ← S.books.at (Address.ofWord 0x13ca62dbc4afef37a72aaa8a20fc12eab1d7f38c)
  let rate ← rateOfUsdc (← used (← Book.lent.getAt book) (← Book.owed.getAt book))
  grow (Address.ofWord 0x13ca62dbc4afef37a72aaa8a20fc12eab1d7f38c) 2445 rate
  take (Address.ofWord 0x13ca62dbc4afef37a72aaa8a20fc12eab1d7f38c) 964060440197206726672384 amount

@[external "withdrawUsdc(uint256)(uint256)"]
def withdrawUsdc (amount : U256) : Tx U256 := do
  let book ← S.books.at (Address.ofWord 0x13ca62dbc4afef37a72aaa8a20fc12eab1d7f38c)
  let rate ← rateOfUsdc (← used (← Book.lent.getAt book) (← Book.owed.getAt book))
  grow (Address.ofWord 0x13ca62dbc4afef37a72aaa8a20fc12eab1d7f38c) 2445 rate
  give (Address.ofWord 0x13ca62dbc4afef37a72aaa8a20fc12eab1d7f38c) 896906408253690112 amount

/-! ### Usdt -/

def rateOfUsdt (used : U256) : Tx U256 := curve 273254170259147328 2018683328511407616 296114564648481408 871015705244450048 11922371641828220928 473727563567800960 2988583886780212224 20641055456346861568 626119800476259712 6134120499924457472 82185012630831349760 810308414105757696 21271664037520064512 715835622238351785984 used

@[external "rateUsdt(uint256)(uint256)"]
def rateUsdt (used : U256) : Tx U256 := rateOfUsdt used

@[external "depositUsdt(uint256)(uint256)"]
def depositUsdt (amount : U256) : Tx U256 := do
  open_
  let book ← S.books.at (Address.ofWord 0x144776b2514025958cf9af17c0723fc80c3f6e18)
  let rate ← rateOfUsdt (← used (← Book.lent.getAt book) (← Book.owed.getAt book))
  grow (Address.ofWord 0x144776b2514025958cf9af17c0723fc80c3f6e18) 2271 rate
  take (Address.ofWord 0x144776b2514025958cf9af17c0723fc80c3f6e18) 5344425952615836248178688 amount

@[external "withdrawUsdt(uint256)(uint256)"]
def withdrawUsdt (amount : U256) : Tx U256 := do
  let book ← S.books.at (Address.ofWord 0x144776b2514025958cf9af17c0723fc80c3f6e18)
  let rate ← rateOfUsdt (← used (← Book.lent.getAt book) (← Book.owed.getAt book))
  grow (Address.ofWord 0x144776b2514025958cf9af17c0723fc80c3f6e18) 2271 rate
  give (Address.ofWord 0x144776b2514025958cf9af17c0723fc80c3f6e18) 164583392200280704 amount

/-! ### Dai -/

def rateOfDai (used : U256) : Tx U256 := curve 45150842465788544 1267365726388227584 227234749087824928 333140375304126400 4166115560240001536 436937702503682304 1206787112558213888 17323742456856393728 624583686210771712 4457517807363301376 150285448202651893760 712941164184113152 17736360986642862080 259223242932628652032 used

@[external "rateDai(uint256)(uint256)"]
def rateDai (used : U256) : Tx U256 := rateOfDai used

@[external "depositDai(uint256)(uint256)"]
def depositDai (amount : U256) : Tx U256 := do
  open_
  let book ← S.books.at (Address.ofWord 0x13a50f601d64415509353de30fe74d26af840f1a)
  let rate ← rateOfDai (← used (← Book.lent.getAt book) (← Book.owed.getAt book))
  grow (Address.ofWord 0x13a50f601d64415509353de30fe74d26af840f1a) 1569 rate
  take (Address.ofWord 0x13a50f601d64415509353de30fe74d26af840f1a) 5636477810096736691027968 amount

@[external "withdrawDai(uint256)(uint256)"]
def withdrawDai (amount : U256) : Tx U256 := do
  let book ← S.books.at (Address.ofWord 0x13a50f601d64415509353de30fe74d26af840f1a)
  let rate ← rateOfDai (← used (← Book.lent.getAt book) (← Book.owed.getAt book))
  grow (Address.ofWord 0x13a50f601d64415509353de30fe74d26af840f1a) 1569 rate
  give (Address.ofWord 0x13a50f601d64415509353de30fe74d26af840f1a) 133671187054186960 amount

/-! ### Weth -/

def rateOfWeth (used : U256) : Tx U256 := curve 703726450586205440 2711336584619793408 296080885860625728 1506501388426757120 6458004731766038528 413403615898229312 2264172134153310720 35744910677437927424 558841038698494528 7462819821305565184 99035341994327605248 733382771219971968 24748619993852534784 754441059220916928512 used

@[external "rateWeth(uint256)(uint256)"]
def rateWeth (used : U256) : Tx U256 := rateOfWeth used

@[external "depositWeth(uint256)(uint256)"]
def depositWeth (amount : U256) : Tx U256 := do
  open_
  let book ← S.books.at (Address.ofWord 0x305eac87aa571f505ee02c5078a2231a600a0ca2)
  let rate ← rateOfWeth (← used (← Book.lent.getAt book) (← Book.owed.getAt book))
  grow (Address.ofWord 0x305eac87aa571f505ee02c5078a2231a600a0ca2) 749 rate
  take (Address.ofWord 0x305eac87aa571f505ee02c5078a2231a600a0ca2) 3028164391526078670176256 amount

@[external "withdrawWeth(uint256)(uint256)"]
def withdrawWeth (amount : U256) : Tx U256 := do
  let book ← S.books.at (Address.ofWord 0x305eac87aa571f505ee02c5078a2231a600a0ca2)
  let rate ← rateOfWeth (← used (← Book.lent.getAt book) (← Book.owed.getAt book))
  grow (Address.ofWord 0x305eac87aa571f505ee02c5078a2231a600a0ca2) 749 rate
  give (Address.ofWord 0x305eac87aa571f505ee02c5078a2231a600a0ca2) 405379616342363200 amount

/-! ### Wbtc -/

def rateOfWbtc (used : U256) : Tx U256 := curve 139916018421475424 2732474342996475392 231338972185808256 772043824454371840 8510058229232129024 491385356074376576 2985053693647340032 44775689072984162304 637309995640580992 9518929982950991872 167768197423504719872 830707539781928064 41964887349677473792 488578999304862040064 used

@[external "rateWbtc(uint256)(uint256)"]
def rateWbtc (used : U256) : Tx U256 := rateOfWbtc used

@[external "depositWbtc(uint256)(uint256)"]
def depositWbtc (amount : U256) : Tx U256 := do
  open_
  let book ← S.books.at (Address.ofWord 0x1538083d39e66fda4916a5b41d89066e6ca863bf)
  let rate ← rateOfWbtc (← used (← Book.lent.getAt book) (← Book.owed.getAt book))
  grow (Address.ofWord 0x1538083d39e66fda4916a5b41d89066e6ca863bf) 2870 rate
  take (Address.ofWord 0x1538083d39e66fda4916a5b41d89066e6ca863bf) 4497065704456927697698816 amount

@[external "withdrawWbtc(uint256)(uint256)"]
def withdrawWbtc (amount : U256) : Tx U256 := do
  let book ← S.books.at (Address.ofWord 0x1538083d39e66fda4916a5b41d89066e6ca863bf)
  let rate ← rateOfWbtc (← used (← Book.lent.getAt book) (← Book.owed.getAt book))
  grow (Address.ofWord 0x1538083d39e66fda4916a5b41d89066e6ca863bf) 2870 rate
  give (Address.ofWord 0x1538083d39e66fda4916a5b41d89066e6ca863bf) 413213565372012480 amount

/-! ### Wsteth -/

def rateOfWsteth (used : U256) : Tx U256 := curve 232807282687989952 2385136273497437184 271502274813935552 880377206683777280 7538455009118650368 486202569492261248 2498885718560851968 41380147458641199104 541558619669267456 4789527237613309952 173475690831816785920 733448870690589952 38077821097427959808 733563099379698499584 used

@[external "rateWsteth(uint256)(uint256)"]
def rateWsteth (used : U256) : Tx U256 := rateOfWsteth used

@[external "depositWsteth(uint256)(uint256)"]
def depositWsteth (amount : U256) : Tx U256 := do
  open_
  let book ← S.books.at (Address.ofWord 0x87c687e44f098ffc0fab7c997677b9237e07ce1e)
  let rate ← rateOfWsteth (← used (← Book.lent.getAt book) (← Book.owed.getAt book))
  grow (Address.ofWord 0x87c687e44f098ffc0fab7c997677b9237e07ce1e) 2047 rate
  take (Address.ofWord 0x87c687e44f098ffc0fab7c997677b9237e07ce1e) 6604681912531852986417152 amount

@[external "withdrawWsteth(uint256)(uint256)"]
def withdrawWsteth (amount : U256) : Tx U256 := do
  let book ← S.books.at (Address.ofWord 0x87c687e44f098ffc0fab7c997677b9237e07ce1e)
  let rate ← rateOfWsteth (← used (← Book.lent.getAt book) (← Book.owed.getAt book))
  grow (Address.ofWord 0x87c687e44f098ffc0fab7c997677b9237e07ce1e) 2047 rate
  give (Address.ofWord 0x87c687e44f098ffc0fab7c997677b9237e07ce1e) 183678469970065088 amount

/-! ### Reth -/

def rateOfReth (used : U256) : Tx U256 := curve 488321029089146304 2981761907934427136 233621700747171456 1184925317243918080 8510790990958526464 387356011649151360 2493325905469706240 28315396232018886656 634942078883911552 9503823500749209600 71866538545557430272 836645255822185088 23999532640945037312 596199877400704319488 used

@[external "rateReth(uint256)(uint256)"]
def rateReth (used : U256) : Tx U256 := rateOfReth used

@[external "depositReth(uint256)(uint256)"]
def depositReth (amount : U256) : Tx U256 := do
  open_
  let book ← S.books.at (Address.ofWord 0x811ce6c4964aa8c53b1570869cde85564fc1722f)
  let rate ← rateOfReth (← used (← Book.lent.getAt book) (← Book.owed.getAt book))
  grow (Address.ofWord 0x811ce6c4964aa8c53b1570869cde85564fc1722f) 1728 rate
  take (Address.ofWord 0x811ce6c4964aa8c53b1570869cde85564fc1722f) 3279994480518690687156224 amount

@[external "withdrawReth(uint256)(uint256)"]
def withdrawReth (amount : U256) : Tx U256 := do
  let book ← S.books.at (Address.ofWord 0x811ce6c4964aa8c53b1570869cde85564fc1722f)
  let rate ← rateOfReth (← used (← Book.lent.getAt book) (← Book.owed.getAt book))
  grow (Address.ofWord 0x811ce6c4964aa8c53b1570869cde85564fc1722f) 1728 rate
  give (Address.ofWord 0x811ce6c4964aa8c53b1570869cde85564fc1722f) 486072702769921856 amount

/-! ### Cbeth -/

def rateOfCbeth (used : U256) : Tx U256 := curve 714730135620868352 2167344041564369664 302212065969495296 1369727656088712192 7630795710362064896 387973874533676032 2024158496993155072 25524305146676170752 554926413506449984 6285506046746583040 184286673455278129152 726982180081849088 37993090917724717056 399917905938791596032 used

@[external "rateCbeth(uint256)(uint256)"]
def rateCbeth (used : U256) : Tx U256 := rateOfCbeth used

@[external "depositCbeth(uint256)(uint256)"]
def depositCbeth (amount : U256) : Tx U256 := do
  open_
  let book ← S.books.at (Address.ofWord 0x132abbf29e0b0a88c40a0d1dea1b57822f013189)
  let rate ← rateOfCbeth (← used (← Book.lent.getAt book) (← Book.owed.getAt book))
  grow (Address.ofWord 0x132abbf29e0b0a88c40a0d1dea1b57822f013189) 709 rate
  take (Address.ofWord 0x132abbf29e0b0a88c40a0d1dea1b57822f013189) 4117686175092299572183040 amount

@[external "withdrawCbeth(uint256)(uint256)"]
def withdrawCbeth (amount : U256) : Tx U256 := do
  let book ← S.books.at (Address.ofWord 0x132abbf29e0b0a88c40a0d1dea1b57822f013189)
  let rate ← rateOfCbeth (← used (← Book.lent.getAt book) (← Book.owed.getAt book))
  grow (Address.ofWord 0x132abbf29e0b0a88c40a0d1dea1b57822f013189) 709 rate
  give (Address.ofWord 0x132abbf29e0b0a88c40a0d1dea1b57822f013189) 412441438722526976 amount

/-! ### Link -/

def rateOfLink (used : U256) : Tx U256 := curve 848464438332714496 1030127555829622528 243627969943605312 1099432323542453376 6973619384529371136 418546950677061248 2319250718307401216 29123172020203241472 628610240621552256 8436960046490642432 184445601862661079040 711359962403526656 23699782284534669312 473542338735069265920 used

@[external "rateLink(uint256)(uint256)"]
def rateLink (used : U256) : Tx U256 := rateOfLink used

@[external "depositLink(uint256)(uint256)"]
def depositLink (amount : U256) : Tx U256 := do
  open_
  let book ← S.books.at (Address.ofWord 0xe8ca75d07752ffb27d2b0afb78fb9d257dcca000)
  let rate ← rateOfLink (← used (← Book.lent.getAt book) (← Book.owed.getAt book))
  grow (Address.ofWord 0xe8ca75d07752ffb27d2b0afb78fb9d257dcca000) 2638 rate
  take (Address.ofWord 0xe8ca75d07752ffb27d2b0afb78fb9d257dcca000) 1192914931824203520802816 amount

@[external "withdrawLink(uint256)(uint256)"]
def withdrawLink (amount : U256) : Tx U256 := do
  let book ← S.books.at (Address.ofWord 0xe8ca75d07752ffb27d2b0afb78fb9d257dcca000)
  let rate ← rateOfLink (← used (← Book.lent.getAt book) (← Book.owed.getAt book))
  grow (Address.ofWord 0xe8ca75d07752ffb27d2b0afb78fb9d257dcca000) 2638 rate
  give (Address.ofWord 0xe8ca75d07752ffb27d2b0afb78fb9d257dcca000) 396307168685141632 amount

/-! ### Uni -/

def rateOfUni (used : U256) : Tx U256 := curve 771405542371866112 2805826963064973312 308322012703209024 1636503758920991232 5205859270907865088 370346553711743232 1959394790754074112 30260772375584677888 560002594511127552 7698533071038842880 123596701698353168384 824856705557265664 40433627627590877184 453662465659954266112 used

@[external "rateUni(uint256)(uint256)"]
def rateUni (used : U256) : Tx U256 := rateOfUni used

@[external "depositUni(uint256)(uint256)"]
def depositUni (amount : U256) : Tx U256 := do
  open_
  let book ← S.books.at (Address.ofWord 0x9d9943fcdbb7e3c605563fa17e5b9760c6c56866)
  let rate ← rateOfUni (← used (← Book.lent.getAt book) (← Book.owed.getAt book))
  grow (Address.ofWord 0x9d9943fcdbb7e3c605563fa17e5b9760c6c56866) 869 rate
  take (Address.ofWord 0x9d9943fcdbb7e3c605563fa17e5b9760c6c56866) 696576503145385749905408 amount

@[external "withdrawUni(uint256)(uint256)"]
def withdrawUni (amount : U256) : Tx U256 := do
  let book ← S.books.at (Address.ofWord 0x9d9943fcdbb7e3c605563fa17e5b9760c6c56866)
  let rate ← rateOfUni (← used (← Book.lent.getAt book) (← Book.owed.getAt book))
  grow (Address.ofWord 0x9d9943fcdbb7e3c605563fa17e5b9760c6c56866) 869 rate
  give (Address.ofWord 0x9d9943fcdbb7e3c605563fa17e5b9760c6c56866) 642053548647435776 amount

/-! ### Aave -/

def rateOfAave (used : U256) : Tx U256 := curve 215792863036278240 2570136497762021376 281233315844213632 938600872474125952 11321785542816882688 419967330175779840 2509317630230202368 41764667295022039040 659784216056759296 12525190080777578496 155861507703078584320 775728305049964160 30596410600518410240 277364750367767560192 used

@[external "rateAave(uint256)(uint256)"]
def rateAave (used : U256) : Tx U256 := rateOfAave used

@[external "depositAave(uint256)(uint256)"]
def depositAave (amount : U256) : Tx U256 := do
  open_
  let book ← S.books.at (Address.ofWord 0x3923e4551a73bb9eae1305c31bdebca94056de49)
  let rate ← rateOfAave (← used (← Book.lent.getAt book) (← Book.owed.getAt book))
  grow (Address.ofWord 0x3923e4551a73bb9eae1305c31bdebca94056de49) 1836 rate
  take (Address.ofWord 0x3923e4551a73bb9eae1305c31bdebca94056de49) 2912276093371667949027328 amount

@[external "withdrawAave(uint256)(uint256)"]
def withdrawAave (amount : U256) : Tx U256 := do
  let book ← S.books.at (Address.ofWord 0x3923e4551a73bb9eae1305c31bdebca94056de49)
  let rate ← rateOfAave (← used (← Book.lent.getAt book) (← Book.owed.getAt book))
  grow (Address.ofWord 0x3923e4551a73bb9eae1305c31bdebca94056de49) 1836 rate
  give (Address.ofWord 0x3923e4551a73bb9eae1305c31bdebca94056de49) 211277143684057440 amount

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

tx_dispatch dispatch [setPaused, owner, heldOf, rateUsdc, depositUsdc, withdrawUsdc, rateUsdt, depositUsdt, withdrawUsdt, rateDai, depositDai, withdrawDai, rateWeth, depositWeth, withdrawWeth, rateWbtc, depositWbtc, withdrawWbtc, rateWsteth, depositWsteth, withdrawWsteth, rateReth, depositReth, withdrawReth, rateCbeth, depositCbeth, withdrawCbeth, rateLink, depositLink, withdrawLink, rateUni, depositUni, withdrawUni, rateAave, depositAave, withdrawAave]

def construct (owner : Address) : Tx Unit := S.owner.set owner

tx_constructor create := construct

end Desk
