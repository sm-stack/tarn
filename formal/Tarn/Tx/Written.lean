/- Bytes that a source writes, as an open buffer has them: words right below
   it, then its pieces in order. Each rule is checked against `Calls` and
   `Actions`, and the reader applies them. No syntax here. -/
import Tarn.Tx.Turns
import Tarn.Tx.Buffer

namespace Tarn.Tx

/-! What the reader puts for bytes of the calldata, for the list of a loop
while it grows and for all of it. The equation it proves names none of these. -/

def DAG.copied (_ _ : Nat) : List Nat := []
def DAG.growing : List Nat := []
def DAG.listed (_ : Nat) : List Nat := []
/-- All of a list whose number of words only the run says. -/
def DAG.heaped : List Nat := []
/-- A logical region and its current list marker. The exporter resolves
    the region to a physical depth at each use. -/
def DAG.held (_ : Nat) (_ : List Nat) : List Nat := []
/-- Region and length of a completed table, or of its growing prefix. -/
def DAG.table (_ _ : Nat) : Array U256 := #[]
def DAG.filling (_ _ : Nat) : Array U256 := #[]

/-- The first `n` bytes of the reply `d`, where a source took the length of
    all of it as `n`. -/
def DAG.echoed (_ : Nat) (_ : List Nat) : List Nat := []

namespace Link
open Surface Kernel

/-- A part of what a source writes: a word, bytes of the calldata with zeros
    up to whole words, those bytes alone, all that a loop has written, the
    last `n` bytes of a word, or the first `n` of a reply, `full` with zeros
    up to whole words. -/
inductive Bit where
  | word (x : Nat)
  | bytes (off len : Nat)
  | raw (off len : Nat)
  | held (ws : List Nat)
  | part (n x : Nat)
  | reply (full : Bool) (n : Nat) (d : List Nat)

def Bit.run (cd : TxCall) : Bit → List Nat
  | .word x => bytesOf 32 x
  | .bytes off len => bytesAt cd.data off len ++ Tx.padding len
  | .raw off len => bytesAt cd.data off len
  | .held ws => wordsBytes ws
  | .part n x => bytesOf n x
  | .reply full n d => DAG.Replied full n d

def flat (cd : TxCall) : List Bit → List Nat
  | [] => []
  | b::bs => b.run cd ++ flat cd bs

theorem flat_append (cd : TxCall) : ∀ a b : List Bit, flat cd (a ++ b) = flat cd a ++ flat cd b
  | [],_ => rfl
  | x::a,b => by simp only [List.cons_append,flat,flat_append cd a b,List.append_assoc]

theorem flat_words (cd : TxCall) : ∀ ws : List Nat, wordsBytes ws = flat cd (ws.map .word)
  | [] => rfl
  | w::ws => congrArg (bytesOf 32 w ++ ·) (flat_words cd ws)

/-! One part before what is written already. -/

variable {cd : TxCall} {bs : List Bit} {r : List Nat}

theorem put_joined {a b x : List Nat} (h : a ++ (b ++ r) = x) : (a ++ b) ++ r = x := (List.append_assoc ..).trans h
theorem put_none (is : r = flat cd bs) : [] ++ r = flat cd bs := is
theorem put_word (w : Nat) (is : r = flat cd bs) : bytesOf 32 w ++ r = flat cd (.word w :: bs) := by rw [is]; rfl
theorem put_words (ws : List Nat) (is : r = flat cd bs) : wordsBytes ws ++ r = flat cd (ws.map .word ++ bs) := by
  rw [is,flat_words cd,flat_append]
theorem put_held (ws : List Nat) (is : r = flat cd bs) : wordsBytes ws ++ r = flat cd (.held ws :: bs) := by rw [is]; rfl
theorem put_split (a b : List Nat) {x : List Nat} (h : (wordsBytes a ++ wordsBytes b) ++ r = x) : wordsBytes (a ++ b) ++ r = x := by
  rw [← h]
  clear h
  congr 1
  induction a with
  | nil => rfl
  | cons w a ih => exact (congrArg (bytesOf 32 w ++ ·) ih).trans (List.append_assoc ..).symm
theorem put_before (w : Nat) (ws : List Nat) {b : List Bit} (is : wordsBytes ws ++ r = flat cd b) :
    wordsBytes (w::ws) ++ r = flat cd (.word w :: b) := by
  show (bytesOf 32 w ++ wordsBytes ws) ++ r = bytesOf 32 w ++ flat cd b
  rw [List.append_assoc,is]
theorem put_raw (off len : Nat) (is : r = flat cd bs) : bytesAt cd.data off len ++ r = flat cd (.raw off len :: bs) := by rw [is]; rfl
theorem put_bytes (off len : Nat) (is : r = flat cd bs) :
    bytesAt cd.data off len ++ (Tx.padding len ++ r) = flat cd (.bytes off len :: bs) := by
  rw [is,← List.append_assoc]; rfl
theorem put_part (n x : Nat) (is : r = flat cd bs) : bytesOf n x ++ r = flat cd (.part n x :: bs) := by rw [is]; rfl
theorem put_reply (d : List Nat) (is : r = flat cd bs) : replyBytes d ++ r = flat cd (.reply false (d.length % W) d :: bs) := by
  rw [is]; exact congrArg (· ++ flat cd bs) (List.append_nil (replyBytes d)).symm
theorem put_filled (d : List Nat) (is : r = flat cd bs) :
    replyBytes d ++ (Tx.padding (d.length % W) ++ r) = flat cd (.reply true (d.length % W) d :: bs) := by
  rw [is,← List.append_assoc]; rfl
theorem put_some {a : List Nat} {b : List Bit} (it : a = flat cd b) (is : r = flat cd bs) : a ++ r = flat cd (b ++ bs) := by
  rw [is,it,flat_append]
theorem put_last {b : List Bit} {a : List Nat} (h : a ++ [] = flat cd b) : a = flat cd b := (List.append_nil a).symm.trans h

/-! ### `encoded`

The head has the place of each tail. Lengths are natural numbers in the
source and words in the code, equal while each is below 2^64. -/

def Bit.size : Bit → Nat
  | .word _ => 32
  | .bytes _ len => len + (32 - len % 32) % 32
  | .raw _ len => len
  | .held ws => 32 * ws.length
  | .part n _ => n
  | .reply full n d => (DAG.Replied full n d).length

def total : Nat → List Bit → Nat
  | n, [] => n
  | n, b::bs => total (n + b.size) bs

theorem words_length : ∀ ws : List Nat, (wordsBytes ws).length = 32 * ws.length
  | [] => rfl
  | w::ws => by
    show (bytesOf 32 w ++ wordsBytes ws).length = _
    rw [List.length_append,bytesOf_length,words_length ws,List.length_cons]; omega

private theorem size_run (cd : TxCall) (b : Bit) : (b.run cd).length = b.size := by
  cases b with
  | word => exact bytesOf_length _ _
  | raw => exact bytesAt_length ..
  | held => exact words_length _
  | part => exact bytesOf_length _ _
  | reply => rfl
  | bytes =>
    show (bytesAt cd.data _ _ ++ Tx.padding _).length = _
    rw [List.length_append,bytesAt_length]
    exact congrArg (_ + ·) (List.length_replicate ..)

private theorem total_flat (cd : TxCall) : ∀ (bs : List Bit) n, n + (flat cd bs).length = total n bs
  | [],_ => rfl
  | b::bs,n => by
    show n + (b.run cd ++ flat cd bs).length = _
    rw [List.length_append,size_run,← Nat.add_assoc,total_flat cd bs]; rfl

inductive Item where
  | word (x : Nat)
  | tail (bs : List Bit)

def Item.arg (cd : TxCall) : Item → Arg
  | .word x => .word x
  | .tail bs => .tail (flat cd bs)

def heads : List Item → Nat → List Nat
  | [], _ => []
  | .word x :: as, n => x :: heads as n
  | .tail bs :: as, n => n :: heads as (total n bs)

/-- The head as the code has it. A word is cut to 32 bytes, so a place may be
    any number that is the same modulo 2^256. -/
def Head (as : List Item) (n : Nat) (hs : List Nat) : Prop := wordsBytes (heads as n) = wordsBytes hs

theorem head_word (x : Nat) {as : List Item} {n : Nat} {hs : List Nat} (h : Head as n hs) :
    Head (.word x :: as) n (x :: hs) := congrArg (bytesOf 32 x ++ ·) h
theorem head_tail (bs : List Bit) {as : List Item} {n p : Nat} {hs : List Nat} (is : n % W = p % W) (h : Head as (total n bs) hs) :
    Head (.tail bs :: as) n (p :: hs) := by
  show bytesOf 32 n ++ _ = bytesOf 32 p ++ _
  rw [← DAG.bytes_mod n,is,DAG.bytes_mod]; exact congrArg (bytesOf 32 p ++ ·) h

def tails : List Item → List Bit
  | [] => []
  | .word _ :: as => tails as
  | .tail bs :: as => bs ++ tails as

theorem encoded_bits (cd : TxCall) (as : List Item) {hs : List Nat} (is : Head as (32 * as.length) hs) :
    encoded (as.map (Item.arg cd)) = flat cd (hs.map .word ++ tails as) := by
  unfold encoded
  have head : ∀ (as : List Item) n, Arg.head (as.map (Item.arg cd)) n = heads as n := by
    intro as
    induction as with
    | nil => intro _; rfl
    | cons a as ih =>
      intro n
      cases a with
      | word x => exact congrArg (x :: ·) (ih n)
      | tail bs =>
        show n :: Arg.head _ (n + (flat cd bs).length) = n :: heads as (total n bs)
        rw [ih,total_flat]
  have rest : ∀ as : List Item, Arg.tails (as.map (Item.arg cd)) = flat cd (tails as) := by
    intro as
    induction as with
    | nil => rfl
    | cons a as ih =>
      cases a with
      | word x => exact ih
      | tail bs =>
        show flat cd bs ++ Arg.tails _ = flat cd (bs ++ tails as)
        rw [ih,flat_append]
  rw [head,rest,List.length_map,flat_append,← flat_words,← is]

theorem of_bytes (cd : TxCall) (off len : Nat) :
    Arg.ofBytes (bytesAt cd.data off len) = (Item.tail [.word len,.bytes off len]).arg cd := by
  show Arg.tail (_ ++ _) = Arg.tail (_ ++ (_ ++ []))
  rw [bytesAt_length,List.append_nil,List.append_assoc]
  simp only [wordsBytes,List.append_nil,Bit.run]
theorem of_held (cd : TxCall) (ws : List Nat) {n : Nat} (len : ws.length = n) :
    Arg.ofWords ws = (Item.tail [.word n,.held ws]).arg cd := by
  subst len
  exact congrArg (fun x => Arg.tail (bytesOf 32 ws.length ++ x)) (List.append_nil _).symm
theorem of_tail (cd : TxCall) {a : List Nat} {b : List Bit} (is : a = flat cd b) : Arg.tail a = (Item.tail b).arg cd :=
  congrArg Arg.tail is

theorem replied_length (d : List Nat) : (replyBytes d).length = d.length % W := by
  unfold replyBytes
  rw [List.length_map,List.length_take,Nat.min_eq_left (Nat.mod_le _ _)]

/-- The bytes of a reply as an argument. -/
theorem of_reply (cd : TxCall) (d : List Nat) :
    Arg.ofBytes (replyBytes d) = (Item.tail [.word (d.length % W),.reply true (d.length % W) d]).arg cd := by
  show Arg.tail (_ ++ _) = Arg.tail (_ ++ (_ ++ []))
  rw [replied_length,List.append_nil,List.append_assoc]
  simp only [wordsBytes,List.append_nil]; rfl

/-- The words of a list as one argument of so many bytes. They need no zeros. -/
theorem of_words (cd : TxCall) (ws : List Nat) {n : Nat} (len : ws.length = n) :
    Arg.ofBytes (wordsBytes ws) = (Item.tail [.word (wmul 32 n),.held ws]).arg cd := by
  subst len
  have none_ : Tx.padding (32 * ws.length) = [] := by
    show List.replicate ((32 - 32 * ws.length % 32) % 32) 0 = []
    rw [Nat.mul_mod_right]; rfl
  show Arg.tail (_ ++ _) = Arg.tail (_ ++ (_ ++ []))
  rw [words_length,none_,List.append_nil,List.append_nil]
  show Arg.tail ((bytesOf 32 _ ++ []) ++ _) = Arg.tail (bytesOf 32 (32 * ws.length % W) ++ _)
  rw [DAG.bytes_mod,List.append_nil]; rfl

/-- Bytes whose number `n` is known, with the zeros `z` that follow them. -/
theorem of_known (cd : TxCall) {a : List Nat} {b z : List Bit} (n : Nat) (is : a = flat cd b) (len : total 0 b = n)
    (zeros : Tx.padding n = flat cd z) : Arg.ofBytes a = (Item.tail (.word n :: (b ++ z))).arg cd := by
  have size : a.length = n := by rw [is,← len,← total_flat cd b 0,Nat.zero_add]
  show Arg.tail (_ ++ _) = Arg.tail (_ ++ flat cd (b ++ z))
  rw [size,flat_append,← is,← zeros,List.append_assoc]
  simp only [wordsBytes,List.append_nil]; rfl

/-- How many bytes a piece has: a number, or a word that the code has. -/
inductive Span where
  | fixed (n : Nat)
  | word (x : Nat)

def Span.size : Span → Nat
  | .fixed n | .word n => n

/-- The pieces have so many bytes, modulo 2^256. -/
def Spans : List Bit → List Span → Prop
  | [], [] => True
  | b::bs, s::ss => b.size % W = s.size % W ∧ Spans bs ss
  | _, _ => False

theorem same_size {a b : Nat} (h : a = b) : a % W = b % W := congrArg (· % W) h

theorem span_bytes (off : Nat) {len : Nat} (small : len < 2^64) :
    (Bit.bytes off len).size % W = (Span.word (wand (wadd len 31) (W-32))).size % W :=
  congrArg (· % W) (DAG.fill_eq (Nat.lt_trans small (by decide))).symm

theorem span_held {ws : List Nat} {n : Nat} (len : ws.length = n) : (Bit.held ws).size % W = (Span.word (wmul 32 n)).size % W := by
  subst len; exact (Nat.mod_mod _ _).symm

private def more : Option Nat → Nat → Nat
  | none, x => x
  | some a, x => wadd a x

/-- `total n bs` as the code has it: the lengths first, then one constant. -/
def place : Nat → Option Nat → List Span → Nat
  | n, a, [] => match a with
    | none => n
    | some a => wadd n a
  | n, a, .fixed k :: ss => place (n+k) a ss
  | n, a, .word x :: ss => place n (some (more a x)) ss

private theorem total_mod : ∀ (bs : List Bit) {n m : Nat}, n % W = m % W → total n bs % W = total m bs % W
  | [],_,_,h => h
  | _::bs,_,_,h => total_mod bs (by rw [Nat.add_mod,h,← Nat.add_mod])

private theorem more_mod (n x : Nat) : ∀ a : Option Nat, (n + more a x) % W = (n + a.getD 0 + x) % W
  | none => rfl
  | some a => by
    show (n + (a + x) % W) % W = (n + a + x) % W
    rw [Nat.add_mod_mod,Nat.add_assoc]

private theorem place_eq : ∀ {bs : List Bit} {ss : List Span} (n : Nat) (a : Option Nat), Spans bs ss →
    total (n + a.getD 0) bs % W = place n a ss % W
  | [],[],_,none,_ => rfl
  | [],[],_,some _,_ => (Nat.mod_mod _ _).symm
  | [],_::_,_,_,h | _::_,[],_,_,h => h.elim
  | b::bs,.fixed k::ss,n,a,⟨h,r⟩ => by
    refine .trans (total_mod bs ?_) (place_eq (n+k) a r)
    rw [Nat.add_mod,h,← Nat.add_mod]
    exact congrArg (· % W) (Nat.add_right_comm n _ k)
  | b::bs,.word x::ss,n,a,⟨h,r⟩ => by
    refine .trans (total_mod bs ?_) (place_eq n (some (more a x)) r)
    rw [Nat.add_mod,h,← Nat.add_mod]
    exact (more_mod n x a).symm

/-- One place of a head. `n` are the bytes before the first piece. -/
theorem placed (n : Nat) {bs : List Bit} (ss : List Span) (h : Spans bs ss) : total n bs % W = place n none ss % W :=
  place_eq n none h

/-! ### What takes the bytes -/

/-- The pieces one after another, as `Grow.eval` has them. -/
def piled (cd : TxCall) : List Nat → List Bit → List Nat
  | acc, [] => acc
  | acc, b::bs => piled cd (acc ++ b.run cd) bs

theorem piled_eq (cd : TxCall) : ∀ (bs : List Bit) acc, piled cd acc bs = acc ++ flat cd bs
  | [],acc => (List.append_nil acc).symm
  | b::bs,acc => by rw [piled,piled_eq cd bs,List.append_assoc]; rfl

theorem lead (cd : TxCall) (xs : List Nat) (bs : List Bit) {a : List Nat} (is : a = flat cd (xs.map .word ++ bs)) :
    a = wordsBytes xs ++ piled cd [] bs := by rw [is,flat_append,← flat_words,piled_eq]; rfl

theorem lead_typed (cd : TxCall) (sel : Nat) (xs : List Nat) (bs : List Bit) {a : List Nat}
    (is : a = flat cd (xs.map .word ++ bs)) : bytesOf 4 sel ++ a = callData sel xs ++ piled cd [] bs := by
  rw [lead cd xs bs is,← List.append_assoc]; rfl

/-- The same with all that a loop has written, and what comes behind it. -/
theorem lead_held (cd : TxCall) (xs ws : List Nat) (more : List Bit) {a bs : List Nat} (held : bs = wordsBytes ws)
    (is : a = flat cd (xs.map .word ++ .held ws :: more)) : a = wordsBytes xs ++ piled cd bs more := by
  rw [is,flat_append,← flat_words,held,piled_eq]; rfl

theorem lead_typed_held (cd : TxCall) (sel : Nat) (xs ws : List Nat) (more : List Bit) {a bs : List Nat} (held : bs = wordsBytes ws)
    (is : a = flat cd (xs.map .word ++ .held ws :: more)) : bytesOf 4 sel ++ a = callData sel xs ++ piled cd bs more := by
  rw [lead_held cd xs ws more held is,← List.append_assoc]; rfl

/-- A contiguous sequence of held lists, in memory order. -/
theorem last_held (cd : TxCall) (ws : List Nat) {bs : List Nat} (held : bs = wordsBytes ws) :
    flat cd [.held ws] = bs := by rw [held, flat, flat, List.append_nil]; rfl

theorem more_held (cd : TxCall) (ws : List Nat) (more : List Bit) {bs rest : List Nat}
    (held : bs = wordsBytes ws) (tail : flat cd more = rest) :
    flat cd (.held ws :: more) = bs ++ rest := by rw [held,← tail]; rfl

theorem lead_span (cd : TxCall) (xs : List Nat) (parts : List Bit) {a bs : List Nat}
    (span : flat cd parts = bs) (is : a = flat cd (xs.map .word ++ parts)) :
    a = wordsBytes xs ++ bs := by rw [is,flat_append,← flat_words,span]

theorem lead_typed_span (cd : TxCall) (sel : Nat) (xs : List Nat) (parts : List Bit) {a bs : List Nat}
    (span : flat cd parts = bs) (is : a = flat cd (xs.map .word ++ parts)) :
    bytesOf 4 sel ++ a = callData sel xs ++ bs := by rw [lead_span cd xs parts span is,← List.append_assoc]; rfl

/-- `CallArray.bytes`, after which its length is known to be small. -/
def copied (off len : Nat) : Tx (List Nat) :=
  Core.req (decide (len < 2^64)) [] >>= fun _ cd s => .pure (bytesAt cd.data off len) s

theorem bytes_eq (b : CallBytes) : b.bytes.toTx = copied b.off b.len := by
  funext cd s
  unfold copied Core.req View.toTx CallArray.bytes View.need
  by_cases h : b.len < 2^64 <;> simp only [h,decide_true,decide_false,ite_true] <;> rfl

theorem copies (cd : TxCall) (s : Own) (off len : Nat) (k : List Nat → Entry) {r : Run}
    (h : len < 2^64 → k (bytesAt cd.data off len) cd s = r) :
    (copied off len >>= k) cd s = if test (len < 2^64) = 0 then .reverts [] else r := by
  unfold copied Core.req
  by_cases ok : len < 2^64
  · rw [← h ok]; simp only [ok,decide_true,ite_true,test]; rfl
  · simp only [ok,decide_false,test]; rfl

theorem returns (cd : TxCall) (s : Own) {a b : List Nat} (is : a = b) : returnBytes a cd s = output b s := by rw [is]; rfl

/-- A revert with bytes. -/
theorem throws (cd : TxCall) (s : Own) {a b : List Nat} (is : a = b) : (throw a : Entry) cd s = .reverts b := by rw [is]; rfl

/-- The code copies as many bytes of a reply as it has, so it never halts. -/
theorem within (d : List Nat) {l r : Run} (h : l = r) : l = if d.length % W ≤ d.length then r else .halts := by
  rw [ite_eq_left (Nat.mod_le _ _)]; exact h

theorem hashes (cd : TxCall) (s : Own) {a b : List Nat} (is : a = b) (k : Nat → Entry) {r : Run}
    (h : k (cd.chain.hash b % W) cd s = r) : ((hashBytes a).toTx >>= k) cd s = r := by rw [is]; exact h

/-! The hash of bytes whose number the source fixes is that of parts of words,
a node of the graph. No buffer opens for it. -/

/-- The word of such a part, its first byte and how many. -/
def Bit.cut : Bit → Option (Nat × Nat × Nat)
  | .word x => some (x,0,32)
  | .part n x => if n ≤ 32 then some (x,32-n,n) else none
  | _ => none

def cuts : List Bit → Option (List Nat × List (Nat × Nat))
  | [] => some ([],[])
  | b::bs =>
    match b.cut,cuts bs with
    | some (x,c),some (xs,cs) => some (x::xs,c::cs)
    | _,_ => none

private theorem last_bytes (x : Nat) : ∀ m n, (bytesOf (n+m) x).drop m = bytesOf n x := by
  have rev : ∀ n m x, (bytesRev (n+m) x).take n = bytesRev n x := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih => intro m x; rw [show n+1+m = (n+m)+1 by omega]; exact congrArg (x % 256 :: ·) (ih m (x/256))
  intro m n
  have len : (bytesRev (n+m) x).length = n+m := by simpa [bytesOf] using bytesOf_length (n+m) x
  unfold bytesOf
  rw [List.drop_reverse,len,Nat.add_sub_cancel,rev]

private theorem cut_run (cd : TxCall) (b : Bit) {x f n} (h : b.cut = some (x,f,n)) :
    ((wordBytes x).drop f).take n = b.run cd := by
  cases b <;> simp only [Bit.cut] at h <;> try contradiction
  · cases h
    rw [List.drop_zero,wordBytes_eq,List.take_of_length_le (Nat.le_of_eq (bytesOf_length 32 _))]; rfl
  · rename_i k y
    split at h
    · cases h
      have := last_bytes x (32-n) n
      rw [show n + (32-n) = 32 by omega] at this
      rw [wordBytes_eq,this,List.take_of_length_le (Nat.le_of_eq (bytesOf_length n x))]; rfl
    · contradiction

private theorem cuts_flat (cd : TxCall) : ∀ (bs : List Bit) {xs cs}, cuts bs = some (xs,cs) → cutBytes xs cs = flat cd bs
  | [],_,_,h => by cases h; rfl
  | b::bs,xs,cs,h => by
    rw [cuts] at h
    split at h
    · rename_i x c ys ds one rest
      cases h
      show ((wordBytes x).drop c.1).take c.2 ++ cutBytes ys ds = b.run cd ++ flat cd bs
      rw [cut_run cd b one,cuts_flat cd bs rest]
    · contradiction

theorem hashes_fixed (cd : TxCall) (s : Own) {a : List Nat} (xs : List Nat) (bs : List Bit)
    (is : a = wordsBytes xs ++ piled cd [] bs) {ws : List Nat} {cs : List (Nat × Nat)}
    (cut : cuts (xs.map .word ++ bs) = some (ws,cs)) (k : Nat → Entry) {r : Run}
    (h : k (cd.toCall.hashParts ws cs) cd s = r) : ((hashBytes a).toTx >>= k) cd s = r := by
  unfold Call.hashParts at h
  rw [cuts_flat cd _ cut,flat_append,← flat_words,← List.nil_append (flat cd bs),← piled_eq,← is] at h
  exact h

theorem hashes_typed (cd : TxCall) (s : Own) {a : List Nat} (sel : Nat) (xs : List Nat) (bs : List Bit)
    (is : a = callData sel xs ++ piled cd [] bs) {ws : List Nat} {cs : List (Nat × Nat)}
    (cut : cuts (.part 4 sel :: (xs.map .word ++ bs)) = some (ws,cs)) (k : Nat → Entry) {r : Run}
    (h : k (cd.toCall.hashParts ws cs) cd s = r) : ((hashBytes a).toTx >>= k) cd s = r := by
  unfold Call.hashParts at h
  rw [cuts_flat cd _ cut,flat,flat_append,← flat_words,← List.nil_append (flat cd bs),← piled_eq,
    ← List.append_assoc] at h
  rw [is]; exact h

theorem logs (cd : TxCall) (s : Own) (ts : List Nat) {a b : List Nat} (is : a = b) (k : Unit → Entry) {r : Run}
    (h : k () cd (s.emit ⟨ts,b⟩) = r) : (logBytes ts a >>= k) cd s = if cd.static then .halts else r := by
  rw [is]
  change Run.bind (if cd.static then .halts else .pure () (s.emit ⟨ts,b⟩)) (fun a => k a cd) = _
  split
  · rfl
  · exact h

theorem sends (cd : TxCall) (s : Own) (q : DAG.Ask) {a b : List Nat} (is : a = b) (k : Nat → List Nat → Entry)
    {R : List Nat → Nat → Own → Run} (h : ∀ d w s, k w d cd s = R d w s) :
    asked q a k cd s = q.eval cd id s b R := by rw [is]; exact asks cd s q b k h

/-! ### A loop that writes a word each turn

Its state is words and the list. The list becomes the bytes of the buffer. -/

variable {σ τ α β : Type}

/-- The state of a loop with its list, or its table, behind the words. -/
def Lane.only (υ : Type) : Lane υ (PUnit × υ) := ⟨fun a => (⟨⟩,a),(·.2),fun _ => rfl⟩
def Lane.first (υ : Type) (l : Lane α τ) : Lane (υ × α) (τ × υ) :=
  ⟨fun a => (l.put a.2,a.1),fun a => (a.2,l.get a.1),fun a => by rw [l.law]⟩
def Lane.final (υ : Type) (l : Lane α τ) : Lane (α × υ) (τ × υ) :=
  ⟨fun a => (l.put a.1,a.2),fun a => (l.get a.1,a.2),fun a => by rw [l.law]⟩
def Lane.behind {υ : Type} (l : Lane α τ) (r : Lane β (σ × υ)) : Lane (α × β) ((τ × σ) × υ) :=
  ⟨fun a => ((l.put a.1,(r.put a.2).1),(r.put a.2).2),fun a => (l.get a.1.1,r.get (a.1.2,a.2)),fun a => by rw [l.law,r.law]⟩

/-- The first of two lists or two tables. -/
def Lane.before {υ : Type} (r : Lane β (σ × υ)) : Lane (υ × β) (σ × (υ × υ)) :=
  ⟨fun a => ((r.put a.2).1,(a.1,(r.put a.2).2)),fun a => (a.2.1,r.get (a.1,a.2.2)),fun a => by rw [r.law]⟩

theorem only_put {υ : Type} (a : υ) : (Lane.only υ).put a = (⟨⟩,a) := rfl
theorem only_get {υ : Type} (a : PUnit × υ) : (Lane.only υ).get a = a.2 := rfl
theorem first_put {υ : Type} (l : Lane α τ) (a : υ × α) : (l.first υ).put a = (l.put a.2,a.1) := rfl
theorem first_get {υ : Type} (l : Lane α τ) (a : τ × υ) : (l.first υ).get a = (a.2,l.get a.1) := rfl
theorem final_put {υ : Type} (l : Lane α τ) (a : α × υ) : (l.final υ).put a = (l.put a.1,a.2) := rfl
theorem final_get {υ : Type} (l : Lane α τ) (a : τ × υ) : (l.final υ).get a = (l.get a.1,a.2) := rfl
theorem behind_put {υ : Type} (l : Lane α τ) (r : Lane β (σ × υ)) (a : α × β) :
    (l.behind r).put a = ((l.put a.1,(r.put a.2).1),(r.put a.2).2) := rfl
theorem behind_get {υ : Type} (l : Lane α τ) (r : Lane β (σ × υ)) (a : (τ × σ) × υ) :
    (l.behind r).get a = (l.get a.1.1,r.get (a.1.2,a.2)) := rfl
theorem before_put {υ : Type} (r : Lane β (σ × υ)) (a : υ × β) : r.before.put a = ((r.put a.2).1,(a.1,(r.put a.2).2)) := rfl
theorem before_get {υ : Type} (r : Lane β (σ × υ)) (a : σ × (υ × υ)) : r.before.get a = (a.2.1,r.get (a.1,a.2.2)) := rfl

private theorem one_more (ws : List Nat) (x : Nat) : wordsBytes (ws ++ [x]) = wordsBytes ws ++ bytesOf 32 x := by
  induction ws with
  | nil => exact List.append_nil _
  | cons w ws ih =>
    show bytesOf 32 w ++ wordsBytes (ws ++ [x]) = (bytesOf 32 w ++ wordsBytes ws) ++ bytesOf 32 x
    rw [ih,List.append_assoc]

/-- What takes the words that a loop carries, the bytes of the region that its
    turns write and those of the regions under it. -/
abbrev Grows := List Nat → List Nat → (Nat → List Nat) → Own → Run

/-- The graph adds a cursor to the state of a loop that appends raw bytes.
    Any cursor works for the source equation. The memory check separately
    verifies the offsets used by each write. -/
theorem packedLoop [Carried τ] (cd : TxCall) (s : Own) (n : Nat) (init : τ) (z : Nat) (start : List Nat)
    (turn : Nat → τ × List Nat → (τ × List Nat → Own → Run) → Entry) (rest : τ × List Nat → Entry)
    {B : Nat → List Nat → List Nat → (Nat → List Nat) → Grows → Own → Run} {R : Grows}
    (hb : ∀ i ys bs us (next : τ × List Nat → Own → Run) (k : Grows),
      (∀ a z xs s, next (a,xs) s = k (z :: Carried.words a) xs us s) →
      ∀ s, turn i (Carried.make ys.tail,bs) next cd s = B i ys bs us k s)
    (hr : ∀ ys bs us s, rest (Carried.make ys.tail,bs) cd s = R ys bs us s) :
    loop n (init,start) turn rest cd s =
      DAG.grow B R n n (z :: Carried.words init) start (fun _ => []) s := by
  unfold loop
  generalize (fun _ => [] : Nat → List Nat) = us
  suffices ∀ r a z bs s, loopFrom n turn rest cd r (a,bs) s =
      DAG.grow B R n r (z :: Carried.words a) bs us s from this n init z start s
  intro r
  induction r with
  | zero => intro a z bs s; rw [loopFrom,DAG.grow,← hr _ bs us,List.tail_cons,Carried.law]
  | succ r ih =>
    intro a z bs s
    rw [loopFrom,DAG.grow,← hb _ _ bs us (loopFrom n turn rest cd r) _ ih,List.tail_cons,Carried.law]

theorem grown [Carried τ] (cd : TxCall) (s : Own) (n : Nat) (init : τ)
    (turn : Nat → τ × List Nat → (τ × List Nat → Own → Run) → Entry) (rest : τ × List Nat → Entry)
    {B : Nat → List Nat → List Nat → (Nat → List Nat) → Grows → Own → Run} {R : Grows}
    (hb : ∀ i ys ws bs us (next : τ × List Nat → Own → Run) (k : Grows),
      (∀ a x s, next (a,ws ++ [x]) s = k (Carried.words a) (bs ++ bytesOf 32 x) us s) → ∀ s,
      turn i (Carried.make ys,ws) next cd s = B i ys bs us k s)
    (hr : ∀ ys ws bs us, bs = wordsBytes ws → ws.length = n → ∀ s, rest (Carried.make ys,ws) cd s = R ys bs us s) :
    loop n (init,[]) turn rest cd s = DAG.grow B R n n (Carried.words init) [] (fun _ => []) s := by
  unfold loop
  generalize (fun _ => [] : Nat → List Nat) = us
  suffices ∀ r a ws bs s, bs = wordsBytes ws → ws.length + r = n →
      loopFrom n turn rest cd r (a,ws) s = DAG.grow B R n r (Carried.words a) bs us s from this n init [] [] s rfl (Nat.zero_add n)
  intro r
  induction r with
  | zero => intro a ws bs s is len; rw [loopFrom,DAG.grow,← hr _ ws bs us is len,Carried.law]
  | succ r ih =>
    intro a ws bs s is len
    rw [loopFrom,DAG.grow,← hb _ _ ws bs us (loopFrom n turn rest cd r) _ fun a x s => ih a (ws ++ [x]) _ s (by rw [one_more,is]) (by
      rw [List.length_append,List.length_singleton]; omega),Carried.law]

/-! A `break` in such a loop. A turn that adds no word goes to what follows
the loop with the list as it is, and `out` stands for that. So what follows is
there once, with as many words as there were turns before. -/

variable {ρ : Type}

def ended (next out : ρ → Own → Run) : ForInStep ρ → Entry
  | .yield a => leave next a
  | .done a => leave out a

def filled (n : Nat) (init : ρ) (turn : Nat → ρ → (ρ → Own → Run) → (ρ → Own → Run) → Entry) (rest : ρ → Entry) : Entry := fun cd =>
  loop n init (fun i a next => turn i a next fun b => rest b cd) rest cd

theorem range_filled (n : Nat) (pos : 0 < 1) (init : ρ) (f : Nat → ρ → Tx (ForInStep ρ)) (k : ρ → Entry) :
    (forIn (m := Tx) (Std.Legacy.Range.mk 0 n 1 pos) init f >>= k) =
      filled n init (fun i a next out => f i a >>= ended next out) k := by
  rw [range]
  funext cd s
  unfold filled loop
  suffices ∀ r a, loopFrom n (fun i a next => f i a >>= settle next k) k cd r a =
      loopFrom n (fun i a next => f i a >>= ended next fun b => k b cd) k cd r a from congrFun (this n init) s
  intro r
  induction r with
  | zero => intro a; rfl
  | succ r ih =>
    intro a
    rw [loopFrom,loopFrom,funext ih]
    funext s
    show Run.bind _ _ = Run.bind _ _
    congr 1
    funext x s'
    cases x <;> rfl

theorem ended_on (next out : ρ → Own → Run) (a : ρ) : ended next out (.yield a) = leave next a := rfl
theorem ended_out (next out : ρ → Own → Run) (a : ρ) : ended next out (.done a) = leave out a := rfl

theorem filled_recoded {ν : Type} (l : Lane ρ ν) (n : Nat) (init : ρ)
    (turn : Nat → ρ → (ρ → Own → Run) → (ρ → Own → Run) → Entry) (rest : ρ → Entry) :
    filled n init turn rest = filled n (l.put init)
      (fun i b next out => turn i (l.get b) (via l.put next) (via l.put out)) fun b => rest (l.get b) := by
  funext cd s
  unfold filled
  have back : via l.put (fun b => rest (l.get b) cd) = fun b => rest b cd := funext fun b => congrArg (rest · cd) (l.law b)
  rw [recoded l]
  exact congrArg (fun o => loop n (l.put init) (fun i a next => turn i (l.get a) (via l.put next) o) (fun a => rest (l.get a)) cd s) back.symm

theorem broken [Carried τ] (cd : TxCall) (s : Own) (n : Nat) (init : τ)
    (turn : Nat → τ × List Nat → (τ × List Nat → Own → Run) → (τ × List Nat → Own → Run) → Entry) (rest : τ × List Nat → Entry)
    {B : Nat → List Nat → List Nat → (Nat → List Nat) → Grows → Grows → Own → Run} {R : Nat → Grows}
    (hb : ∀ i ys ws bs us (next out : τ × List Nat → Own → Run) (k o : Grows),
      (∀ a x s, next (a,ws ++ [x]) s = k (Carried.words a) (bs ++ bytesOf 32 x) us s) →
      (∀ a s, out (a,ws) s = o (Carried.words a) bs us s) → ∀ s,
      turn i (Carried.make ys,ws) next out cd s = B i ys bs us k o s)
    (hr : ∀ i ys ws bs us, bs = wordsBytes ws → ws.length = i → ∀ s, rest (Carried.make ys,ws) cd s = R i ys bs us s) :
    filled n (init,[]) turn rest cd s =
      DAG.grow (fun i ys bs us k => B i ys bs us k (R i)) (R n) n n (Carried.words init) [] (fun _ => []) s := by
  unfold filled loop
  generalize (fun _ => [] : Nat → List Nat) = us
  suffices ∀ r a ws bs s, bs = wordsBytes ws → ws.length + r = n →
      loopFrom n (fun i a next => turn i a next fun b => rest b cd) rest cd r (a,ws) s =
        DAG.grow (fun i ys bs us k => B i ys bs us k (R i)) (R n) n r (Carried.words a) bs us s from this n init [] [] s rfl (Nat.zero_add n)
  intro r
  induction r with
  | zero => intro a ws bs s is len; rw [loopFrom,DAG.grow,← hr n _ ws bs us is len,Carried.law]
  | succ r ih =>
    intro a ws bs s is len
    have here : ws.length = n - min (r+1) n := by omega
    rw [loopFrom,DAG.grow,← hb _ _ ws bs us (loopFrom n _ rest cd r) (fun b => rest b cd) _ _
      (fun a x s => ih a (ws ++ [x]) _ s (by rw [one_more,is]) (by rw [List.length_append,List.length_singleton]; omega))
      (fun a s => by rw [← hr _ _ ws bs us is here,Carried.law]),Carried.law]

/-! Where turns add other numbers of words than one, or start the list again,
the loop of the graph also carries where the bytes end: a word before the
others, which the source knows nothing of. -/

/-- The bytes `bs` and then the words, one after another. -/
def pushed (bs : List Nat) (xs : List Nat) : List Nat := xs.foldl (fun bs x => bs ++ bytesOf 32 x) bs

private theorem pushed_eq : ∀ (xs ws : List Nat), pushed (wordsBytes ws) xs = wordsBytes (ws ++ xs)
  | [],ws => by rw [List.append_nil]; rfl
  | x::xs,ws => by
    show pushed (wordsBytes ws ++ bytesOf 32 x) xs = _
    rw [← one_more,pushed_eq xs,List.append_assoc]; rfl

/-- What the end of a turn leads to: the list with `xs` behind it, or `xs`
    alone. The word `z` may be any. -/
def Leads [Carried τ] (ws bs : List Nat) (us : Nat → List Nat) (next : τ × List Nat → Own → Run) (k : Grows) : Prop :=
  (∀ a z xs s, next (a,ws ++ xs) s = k (z :: Carried.words a) (pushed bs xs) us s) ∧
    ∀ a z xs s, next (a,xs) s = k (z :: Carried.words a) (pushed [] xs) us s

theorem Leads.on [Carried τ] {ws bs : List Nat} {us : Nat → List Nat} {next : τ × List Nat → Own → Run} {k : Grows}
    (h : Leads ws bs us next k) (a : τ) (z : Nat) (xs : List Nat) (s : Own) {l : List Nat} (is : l = ws ++ xs) :
    next (a,l) s = k (z :: Carried.words a) (pushed bs xs) us s := by rw [is]; exact h.1 a z xs s

theorem Leads.anew [Carried τ] {ws bs : List Nat} {us : Nat → List Nat} {next : τ × List Nat → Own → Run} {k : Grows}
    (h : Leads ws bs us next k) (a : τ) (z : Nat) (xs : List Nat) (s : Own) {l : List Nat} (is : l = xs) :
    next (a,l) s = k (z :: Carried.words a) (pushed [] xs) us s := by rw [is]; exact h.2 a z xs s

/-- What the end of a turn leads to does not depend on what the list is. -/
theorem Leads.move [Carried τ] {ws bs vs cs : List Nat} {us : Nat → List Nat} {next : τ × List Nat → Own → Run} {k : Grows}
    (h : Leads ws bs us next k) (is : cs = wordsBytes vs) : Leads vs cs us next k :=
  ⟨fun a z xs s => by rw [is,pushed_eq,h.2,show ([] : List Nat) = wordsBytes [] from rfl,pushed_eq]; rfl,h.2⟩

theorem pushed_on {ws bs l : List Nat} (xs : List Nat) (is : bs = wordsBytes ws) (h : l = ws ++ xs) : pushed bs xs = wordsBytes l := by
  rw [is,h,pushed_eq]

/-- A loop that goes on with list `l`, over regions `us` that it leaves alone. -/
theorem continued [Carried τ] (cd : TxCall) (s : Own) (n : Nat) (init : τ) (z : Nat)
    (turn : Nat → τ × List Nat → (τ × List Nat → Own → Run) → (τ × List Nat → Own → Run) → Entry) (rest : τ × List Nat → Entry)
    {B : Nat → List Nat → List Nat → (Nat → List Nat) → Grows → Grows → Own → Run} {R : Nat → Grows} {us : Nat → List Nat}
    {l b0 : List Nat} (here : b0 = wordsBytes l)
    (hb : ∀ i ys ws bs (next out : τ × List Nat → Own → Run) (k o : Grows), bs = wordsBytes ws →
      Leads ws bs us next k → Leads ws bs us out o → ∀ s, turn i (Carried.make ys.tail,ws) next out cd s = B i ys bs us k o s)
    (hr : ∀ i ys ws bs, bs = wordsBytes ws → ∀ s, rest (Carried.make ys.tail,ws) cd s = R i ys bs us s) :
    filled n (init,l) turn rest cd s =
      DAG.grow (fun i ys bs us k => B i ys bs us k (R i)) (R n) n n (z :: Carried.words init) b0 us s := by
  subst here
  unfold filled loop
  have leads {ws bs : List Nat} (is : bs = wordsBytes ws) {next : τ × List Nat → Own → Run} {k : Grows}
      (h : ∀ a z ws s, next (a,ws) s = k (z :: Carried.words a) (wordsBytes ws) us s) : Leads ws bs us next k :=
    ⟨fun a z xs s => by rw [is,pushed_eq]; exact h ..,fun a z xs s => by
      rw [show ([] : List Nat) = wordsBytes [] from rfl,pushed_eq]; exact h ..⟩
  suffices ∀ r a z ws s,
      loopFrom n (fun i a next => turn i a next fun b => rest b cd) rest cd r (a,ws) s =
        DAG.grow (fun i ys bs us k => B i ys bs us k (R i)) (R n) n r (z :: Carried.words a) (wordsBytes ws) us s from this n init z l s
  intro r
  induction r with
  | zero => intro a z ws s; rw [loopFrom,DAG.grow,← hr n _ ws _ rfl,List.tail_cons,Carried.law]
  | succ r ih =>
    intro a z ws s
    rw [loopFrom,DAG.grow,← hb _ _ ws _ (loopFrom n _ rest cd r) (fun b => rest b cd) _ _ rfl (leads rfl ih)
      (leads rfl fun a z ws s => by rw [← hr _ _ ws _ rfl,List.tail_cons,Carried.law]),List.tail_cons,Carried.law]

theorem heaped [Carried τ] (cd : TxCall) (s : Own) (n : Nat) (init : τ) (z : Nat) (us : Nat → List Nat)
    (turn : Nat → τ × List Nat → (τ × List Nat → Own → Run) → (τ × List Nat → Own → Run) → Entry) (rest : τ × List Nat → Entry)
    {B : Nat → List Nat → List Nat → (Nat → List Nat) → Grows → Grows → Own → Run} {R : Nat → Grows}
    (hb : ∀ i ys ws bs us (next out : τ × List Nat → Own → Run) (k o : Grows), bs = wordsBytes ws →
      Leads ws bs us next k → Leads ws bs us out o → ∀ s, turn i (Carried.make ys.tail,ws) next out cd s = B i ys bs us k o s)
    (hr : ∀ i ys ws bs us, bs = wordsBytes ws → ∀ s, rest (Carried.make ys.tail,ws) cd s = R i ys bs us s) :
    filled n (init,[]) turn rest cd s =
      DAG.grow (fun i ys bs us k => B i ys bs us k (R i)) (R n) n n (z :: Carried.words init) [] us s :=
  continued cd s n init z turn rest rfl (fun i ys ws bs => hb i ys ws bs _) (fun i ys ws bs => hr i ys ws bs _)

/-- An inner loop may read the lists it suspends. Name them in each
    turn so the linked body reads the same ghost arrays as the graph. -/
theorem heapedOver [Carried τ] (cd : TxCall) (s : Own) (n : Nat) (init : τ) (z : Nat) (below : Nat → List Nat)
    (turn : Nat → τ × List Nat → (τ × List Nat → Own → Run) → (τ × List Nat → Own → Run) → Entry) (rest : τ × List Nat → Entry)
    {B : Nat → List Nat → List Nat → (Nat → List Nat) → Grows → Grows → Own → Run} {R : Nat → Grows}
    (hb : ∀ i ys ws bs us (next out : τ × List Nat → Own → Run) (k o : Grows), bs = wordsBytes ws → us = below →
      Leads ws bs us next k → Leads ws bs us out o → ∀ s, turn i (Carried.make ys.tail,ws) next out cd s = B i ys bs us k o s)
    (hr : ∀ i ys ws bs us, bs = wordsBytes ws → us = below → ∀ s, rest (Carried.make ys.tail,ws) cd s = R i ys bs us s) :
    filled n (init,[]) turn rest cd s =
      DAG.grow (fun i ys bs us k => B i ys bs us k (R i)) (R n) n n (z :: Carried.words init) [] below s :=
  continued cd s n init z turn rest rfl (fun i ys ws bs next out k o h => hb i ys ws bs _ next out k o h rfl)
    (fun i ys ws bs h => hr i ys ws bs _ h rfl)

/-- A loop that leaves the lists alone while they lie open. -/
theorem beside {α : Type} [Carried α] (cd : TxCall) (s : Own) (n : Nat) (init : α)
    (turn : Nat → α → (α → Own → Run) → (α → Own → Run) → Entry) (rest : α → Entry)
    {B : Nat → List Nat → List Nat → (Nat → List Nat) → Grows → Grows → Own → Run} {R : Nat → Grows}
    {bs : List Nat} {us : Nat → List Nat}
    (hb : ∀ i ys (next out : α → Own → Run) (k o : Grows), (∀ a s, next a s = k (Carried.words a) bs us s) →
      (∀ a s, out a s = o (Carried.words a) bs us s) → ∀ s, turn i (Carried.make ys) next out cd s = B i ys bs us k o s)
    (hr : ∀ i ys s, rest (Carried.make ys) cd s = R i ys bs us s) :
    filled n init turn rest cd s =
      DAG.grow (fun i ys bs us k => B i ys bs us k (R i)) (R n) n n (Carried.words init) bs us s := by
  unfold filled loop
  suffices ∀ r a s, loopFrom n (fun i a next => turn i a next fun b => rest b cd) rest cd r a s =
      DAG.grow (fun i ys bs us k => B i ys bs us k (R i)) (R n) n r (Carried.words a) bs us s from this n init s
  intro r
  induction r with
  | zero => intro a s; rw [loopFrom,DAG.grow,← hr n,Carried.law]
  | succ r ih =>
    intro a s
    rw [loopFrom,DAG.grow,← hb _ _ (loopFrom n _ rest cd r) (fun b => rest b cd) _ _ ih fun a s => by rw [← hr,Carried.law],Carried.law]

/-! Two lists that grow in one loop. One lies on the other in memory: `ws` and
`bs` are the upper one, which a turn can start again, and `vs` the one under
it, whose bytes are the first of `us`. `swap` says that the source has them in
the other order. -/

def two (swap : Bool) (ws vs : List Nat) : List Nat × List Nat := if swap then (vs,ws) else (ws,vs)

/-- The regions under the upper one, with `xs` behind the first. -/
def laid (us : Nat → List Nat) : List Nat → Nat → List Nat
  | [] => us
  | x::xs => DAG.topped (pushed (us 0) (x::xs)) fun k => us (k+1)

private theorem laid_first (us : Nat → List Nat) (xs : List Nat) : laid us xs 0 = pushed (us 0) xs := by cases xs <;> rfl

/-- What the end of a turn leads to, as `Leads` has it for one list. -/
def Both [Carried τ] (swap : Bool) (ws vs bs : List Nat) (us : Nat → List Nat) (next : τ × (List Nat × List Nat) → Own → Run)
    (k : Grows) : Prop :=
  (∀ a z y xs zs s, next (a,two swap (ws ++ xs) (vs ++ zs)) s = k (z :: y :: Carried.words a) (pushed bs xs) (laid us zs) s) ∧
    ∀ a z y xs zs s, next (a,two swap xs (vs ++ zs)) s = k (z :: y :: Carried.words a) (pushed [] xs) (laid us zs) s

theorem Both.on [Carried τ] {swap ws vs bs us} {next : τ × (List Nat × List Nat) → Own → Run} {k : Grows}
    (h : Both swap ws vs bs us next k) (a : τ) (z y : Nat) (xs zs : List Nat) (s : Own) {l m : List Nat} (is : l = ws ++ xs) (is' : m = vs ++ zs) :
    next (a,two swap l m) s = k (z :: y :: Carried.words a) (pushed bs xs) (laid us zs) s := by rw [is,is']; exact h.1 a z y xs zs s

theorem Both.anew [Carried τ] {swap ws vs bs us} {next : τ × (List Nat × List Nat) → Own → Run} {k : Grows}
    (h : Both swap ws vs bs us next k) (a : τ) (z y : Nat) (xs zs : List Nat) (s : Own) {l m : List Nat} (is : l = xs) (is' : m = vs ++ zs) :
    next (a,two swap l m) s = k (z :: y :: Carried.words a) (pushed [] xs) (laid us zs) s := by rw [is,is']; exact h.2 a z y xs zs s

theorem Both.move [Carried τ] {swap ws vs bs us} {ws' bs' : List Nat} {next : τ × (List Nat × List Nat) → Own → Run} {k : Grows}
    (h : Both swap ws vs bs us next k) (is : bs' = wordsBytes ws') : Both swap ws' vs bs' us next k :=
  ⟨fun a z y xs zs s => by rw [is,pushed_eq,h.2 a z y,show ([] : List Nat) = wordsBytes [] from rfl,pushed_eq]; rfl,h.2⟩

theorem doubled [Carried τ] (cd : TxCall) (s : Own) (n : Nat) (init : τ) (z y : Nat) (swap : Bool)
    (turn : Nat → τ × (List Nat × List Nat) → (τ × (List Nat × List Nat) → Own → Run) → (τ × (List Nat × List Nat) → Own → Run) → Entry)
    (rest : τ × (List Nat × List Nat) → Entry)
    {B : Nat → List Nat → List Nat → (Nat → List Nat) → Grows → Grows → Own → Run}
    {R : Nat → Grows}
    (hb : ∀ i ys ws vs bs us (next out : τ × (List Nat × List Nat) → Own → Run) (k o : Grows),
      bs = wordsBytes ws → us 0 = wordsBytes vs → Both swap ws vs bs us next k → Both swap ws vs bs us out o → ∀ s,
      turn i (Carried.make ys.tail.tail,two swap ws vs) next out cd s = B i ys bs us k o s)
    (hr : ∀ i ys ws vs bs us, bs = wordsBytes ws → us 0 = wordsBytes vs → ∀ s,
      rest (Carried.make ys.tail.tail,two swap ws vs) cd s = R i ys bs us s) :
    filled n (init,([],[])) turn rest cd s =
      DAG.grow (fun i ys bs us k => B i ys bs us k (R i)) (R n) n n (z :: y :: Carried.words init) [] (fun _ => []) s := by
  unfold filled loop
  have leads {ws vs bs : List Nat} {us : Nat → List Nat} (is : bs = wordsBytes ws) (is' : us 0 = wordsBytes vs)
      {next : τ × (List Nat × List Nat) → Own → Run} {k : Grows}
      (h : ∀ a z y ws vs us s, us 0 = wordsBytes vs → next (a,two swap ws vs) s = k (z :: y :: Carried.words a) (wordsBytes ws) us s) :
      Both swap ws vs bs us next k :=
    have low (zs) : laid us zs 0 = wordsBytes (vs ++ zs) := by rw [laid_first,is',pushed_eq]
    ⟨fun a z y xs zs s => by rw [is,pushed_eq]; exact h _ _ _ _ _ _ _ (low zs),fun a z y xs zs s => by
      rw [show ([] : List Nat) = wordsBytes [] from rfl,pushed_eq]; exact h _ _ _ _ _ _ _ (low zs)⟩
  suffices ∀ r a z y ws vs us s, us 0 = wordsBytes vs →
      loopFrom n (fun i a next => turn i a next fun b => rest b cd) rest cd r (a,two swap ws vs) s =
        DAG.grow (fun i ys bs us k => B i ys bs us k (R i)) (R n) n r (z :: y :: Carried.words a) (wordsBytes ws) us s from by
    have := this n init z y [] [] (fun _ => []) s rfl
    cases swap <;> exact this
  intro r
  induction r with
  | zero =>
    intro a z y ws vs us s is
    rw [loopFrom,DAG.grow,← hr n _ ws vs _ us rfl is,List.tail_cons,List.tail_cons,Carried.law]
  | succ r ih =>
    intro a z y ws vs us s is
    rw [loopFrom,DAG.grow,← hb _ _ ws vs _ us (loopFrom n _ rest cd r) (fun b => rest b cd) _ _ rfl is
      (leads rfl is fun a z y ws vs us s is => ih a z y ws vs us s is)
      (leads rfl is fun a z y ws vs us s is => by rw [← hr _ _ ws vs _ us rfl is,List.tail_cons,List.tail_cons,Carried.law]),
      List.tail_cons,List.tail_cons,Carried.law]

/-! ### A table

An array that a loop makes, a word each turn, and that other loops and what
follows read and write in place. The region has its words. A source tests each
index, so the rules say nothing of one that is too high. -/

/-- The words of an array, as the region has them. -/
def cells (xs : Array U256) : List Nat := xs.toList.map (·.val)

def peek (xs : Array U256) (i : Nat) : Tx U256 := pure xs[i]!
def poke (xs : Array U256) (i : Nat) (x : U256) : Tx (Array U256) := pure (xs.set! i x)

theorem cells_eq (xs : Array U256) : xs.toList.map (fun x => x.val) = cells xs := rfl

theorem get_eq (xs : Array U256) (i : Nat) :
    (Checked.get xs i : Tx U256) = Core.req (decide (i < xs.size)) (panicPayload 0x32) >>= fun _ => peek xs i := by
  unfold Checked.get Core.req
  by_cases h : i < xs.size
  · simp only [h,decide_true,ite_true]; rfl
  · simp only [h,decide_false,ite_false]; rfl
theorem set_eq (xs : Array U256) (i : Nat) (x : U256) :
    (Checked.set xs i x : Tx (Array U256)) = Core.req (decide (i < xs.size)) (panicPayload 0x32) >>= fun _ => poke xs i x := by
  unfold Checked.set Core.req
  by_cases h : i < xs.size
  · simp only [h,decide_true,ite_true]; rfl
  · simp only [h,decide_false,ite_false]; rfl
theorem get_may (xs : Array U256) (i : Nat) :
    (liftM (Checked.get xs i : May U256) : Tx U256) = Core.req (decide (i < xs.size)) (panicPayload 0x32) >>= fun _ => peek xs i := by
  rw [← get_eq]; unfold Checked.get; split <;> rfl
theorem set_may (xs : Array U256) (i : Nat) (x : U256) :
    (liftM (Checked.set xs i x : May (Array U256)) : Tx (Array U256)) =
      Core.req (decide (i < xs.size)) (panicPayload 0x32) >>= fun _ => poke xs i x := by
  rw [← set_eq]; unfold Checked.set; split <;> rfl

private theorem cell_words : ∀ (ws : List Nat) (i : Nat), (∀ w ∈ ws, w < W) → DAG.cellOf (wordsBytes ws) i = ws.getD i 0
  | [],i,_ => by
    show loadWord _ _ = 0
    exact loadWord_zero fun j _ => rfl
  | w::ws,0,h => by
    refine loadWord_of_bytes _ _ (h w (.head _)) fun j hj => ?_
    show (bytesOf 32 w ++ wordsBytes ws).getD (0+j) 0 % 256 = _
    rw [Nat.zero_add,front (by rw [bytesOf_length]; exact hj)]
    exact getD_bytesOf_mod _ _
  | w::ws,i+1,h => by
    rw [List.getD_cons_succ,← cell_words ws i fun x hx => h x (.tail _ hx)]
    unfold DAG.cellOf
    refine loadWord_congr' fun j => ?_
    show (bytesOf 32 w ++ wordsBytes ws).getD _ 0 = _
    rw [show 32*(i+1)+j = (bytesOf 32 w).length + (32*i+j) by rw [bytesOf_length]; omega,behind]
where
  front {a b : List Nat} {j : Nat} (h : j < a.length) : (a ++ b).getD j 0 = a.getD j 0 := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left h,← List.getD_eq_getElem?_getD]
  behind {a b : List Nat} {j : Nat} : (a ++ b).getD (a.length+j) 0 = b.getD j 0 := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,← List.getD_eq_getElem?_getD]
  loadWord_congr' {f g : Nat → Nat} {o p : Nat} (h : ∀ j, f (o+j) = g (p+j)) : loadWord f o = loadWord g p := by
    unfold loadWord
    rw [bytesAt_congr 32 o p fun j _ => by rw [h]]

private theorem splice_words : ∀ (ws : List Nat) (i x : Nat),
    DAG.splice (wordsBytes ws) (32*i) (bytesOf 32 x) = wordsBytes (ws.set i x)
  | [],i,x => by simp [DAG.splice,wordsBytes]
  | w::ws,0,x => by
    show DAG.splice (bytesOf 32 w ++ wordsBytes ws) 0 (bytesOf 32 x) = bytesOf 32 x ++ wordsBytes ws
    have a := bytesOf_length 32 w
    have b := bytesOf_length 32 x
    rw [DAG.splice_in (by rw [List.length_append]; omega),List.take_zero,List.nil_append,Nat.zero_add,b,List.drop_left' a]
  | w::ws,i+1,x => by
    show DAG.splice (bytesOf 32 w ++ wordsBytes ws) (32*(i+1)) (bytesOf 32 x) = bytesOf 32 w ++ wordsBytes (ws.set i x)
    have a := bytesOf_length 32 w
    rw [← splice_words ws i x]
    unfold DAG.splice
    rw [show 32*(i+1) = (bytesOf 32 w).length + 32*i by omega,List.take_length_add_append,Nat.add_assoc,List.drop_length_add_append,
      List.append_assoc,List.length_append,List.take_length_add_append]

theorem cells_length (xs : Array U256) : (cells xs).length = xs.size := by unfold cells; rw [List.length_map,Array.length_toList]

private theorem cells_push (xs : Array U256) (x : U256) : cells (xs.push x) = cells xs ++ [x.val] := by
  unfold cells; rw [Array.toList_push,List.map_append]; rfl

private theorem cells_set (xs : Array U256) (i : Nat) (x : U256) : cells (xs.set! i x) = (cells xs).set i x.val := by
  unfold cells
  rw [Array.set!_eq_setIfInBounds,Array.toList_setIfInBounds,List.map_set]

private theorem cells_get (xs : Array U256) (i : Nat) : (cells xs).getD i 0 = (xs[i]!).val := by
  unfold cells
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,Array.getElem?_toList,getElem!_def]
  cases xs[i]? <;> rfl

/-- A read of a table whose words are `bs`. -/
theorem peeked (cd : TxCall) (s : Own) {xs : Array U256} {bs : List Nat} (is : bs = wordsBytes (cells xs)) (i : Nat)
    (k : U256 → Entry) {r : Run} (h : k ⟨DAG.cellOf bs i,loadWord_lt _ _⟩ cd s = r) : (peek xs i >>= k) cd s = r := by
  have same : (xs[i]!) = ⟨DAG.cellOf bs i,loadWord_lt _ _⟩ := by
    refine (Word256.eqVal _ _).mpr ?_
    show _ = DAG.cellOf bs i
    rw [is,cell_words _ _ (fun w hw => ?_),cells_get]
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hw
    exact x.bound
  exact (congrArg (fun x => k x cd s) same).trans h

/-- A write to one. What follows has a table of as many words. -/
theorem poked (cd : TxCall) (s : Own) {xs : Array U256} {bs : List Nat} {n : Nat} (is : bs = wordsBytes (cells xs)) (len : xs.size = n)
    (i : Nat) (x : U256) (k : Array U256 → Entry) {K : List Nat → Own → Run}
    (h : ∀ xs bs, bs = wordsBytes (cells xs) → xs.size = n → ∀ s, k xs cd s = K bs s) :
    (poke xs i x >>= k) cd s = K (DAG.splice bs (32*i) (bytesOf 32 x.val)) s :=
  h _ _ (by rw [is,splice_words,cells_set]) (by rw [Array.set!_eq_setIfInBounds,Array.size_setIfInBounds,len]) s

/-- What a source says of the size and of all words of a table. -/
theorem tabled (cd : TxCall) (s : Own) {xs : Array U256} {bs : List Nat} {n : Nat} (is : bs = wordsBytes (cells xs)) (len : xs.size = n)
    (e : Nat → List Nat → Entry) {r : Run} (h : ∀ ws, bs = wordsBytes ws → ws.length = n → e n ws cd s = r) :
    e xs.size (cells xs) cd s = r := by
  subst len; exact h _ is (cells_length xs)

/-- What the end of a turn leads to that leaves a table of `n` words. -/
def Kept [Carried τ] (n : Nat) (us : Nat → List Nat) (next : τ × Array U256 → Own → Run) (k : Grows) : Prop :=
  ∀ a xs bs s, bs = wordsBytes (cells xs) → xs.size = n → next (a,xs) s = k (Carried.words a) bs us s

/-- The same for one that adds a word to it. -/
def Pushed [Carried τ] (n : Nat) (us : Nat → List Nat) (next : τ × Array U256 → Own → Run) (k : Grows) : Prop :=
  ∀ a xs bs x s, bs = wordsBytes (cells xs) → xs.size = n → next (a,xs.push x) s = k (Carried.words a) (bs ++ bytesOf 32 x.val) us s

/-- Initialize every element explicitly. The source requires zeroes even
    when an earlier allocation has left data in this part of memory. -/
theorem replicated (n : Nat) (x : U256) (rest : Array U256 → Entry) :
    rest (Array.replicate n x) =
      loop n (PUnit.unit, (#[] : Array U256))
        (fun _ a next => leave next (PUnit.unit,a.2.push x)) (fun a => rest a.2) := by
  funext cd
  let turn := fun (_ : Nat) (a : PUnit × Array U256) (next : PUnit × Array U256 → Own → Run) =>
    leave next (PUnit.unit,a.2.push x)
  suffices ∀ r k, k + r = n → rest (Array.replicate n x) cd =
      loopFrom n turn (fun a => rest a.2) cd r (PUnit.unit,Array.replicate k x) from this n 0 (Nat.zero_add _)
  intro r
  induction r with
  | zero => intro k h; rw [Nat.add_zero] at h; subst k; rfl
  | succ r ih =>
    intro k h
    change _ = loopFrom n turn (fun a => rest a.2) cd r (PUnit.unit,(Array.replicate k x).push x)
    rw [← Array.replicate_succ]
    exact ih (k+1) (by omega)

/-- A loop that makes a table: each turn adds a word, one that leaves none. -/
theorem made_table [Carried τ] (cd : TxCall) (s : Own) (n : Nat) (init : τ) (below : Nat → List Nat)
    (turn : Nat → τ × Array U256 → (τ × Array U256 → Own → Run) → (τ × Array U256 → Own → Run) → Entry) (rest : τ × Array U256 → Entry)
    {B : Nat → List Nat → List Nat → (Nat → List Nat) → Grows → Grows → Own → Run} {R : Nat → Grows}
    (hb : ∀ i ys xs bs us (next out : τ × Array U256 → Own → Run) (k o : Grows), bs = wordsBytes (cells xs) → xs.size = i → us = below →
      Pushed i us next k → Kept i us out o → ∀ s, turn i (Carried.make ys,xs) next out cd s = B i ys bs us k o s)
    (hr : ∀ i ys xs bs us, bs = wordsBytes (cells xs) → xs.size = i → us = below → ∀ s, rest (Carried.make ys,xs) cd s = R i ys bs us s) :
    filled n (init,#[]) turn rest cd s =
      DAG.grow (fun i ys bs us k => B i ys bs us k (R i)) (R n) n n (Carried.words init) [] below s := by
  unfold filled loop
  suffices ∀ r a xs bs s, bs = wordsBytes (cells xs) → xs.size + r = n →
      loopFrom n (fun i a next => turn i a next fun b => rest b cd) rest cd r (a,xs) s =
        DAG.grow (fun i ys bs us k => B i ys bs us k (R i)) (R n) n r (Carried.words a) bs below s from this n init #[] [] s rfl (Nat.zero_add n)
  intro r
  induction r with
  | zero => intro a xs bs s is len; rw [loopFrom,DAG.grow,← hr n _ xs bs below is len rfl,Carried.law]
  | succ r ih =>
    intro a xs bs s is len
    have here : xs.size = n - min (r+1) n := by omega
    rw [loopFrom,DAG.grow,← hb _ _ xs bs below (loopFrom n _ rest cd r) (fun b => rest b cd) _ _ is here rfl
      (fun a xs bs x s is len => ih a (xs.push x) _ s (by rw [is,cells_push,one_more]) (by rw [Array.size_push]; omega))
      (fun a xs bs s is len => by rw [← hr _ _ xs bs below is len rfl,Carried.law]),Carried.law]

/-- A loop that changes the words of a table that is there before it. -/
theorem changed [Carried τ] (cd : TxCall) (s : Own) (n : Nat) (init : τ) {xs : Array U256} {bs : List Nat} {m : Nat} {us : Nat → List Nat}
    (turn : Nat → τ × Array U256 → (τ × Array U256 → Own → Run) → (τ × Array U256 → Own → Run) → Entry) (rest : τ × Array U256 → Entry)
    {B : Nat → List Nat → List Nat → (Nat → List Nat) → Grows → Grows → Own → Run} {R : Nat → Grows}
    (is : bs = wordsBytes (cells xs)) (len : xs.size = m)
    (hb : ∀ i ys xs bs a, a = us → ∀ (next out : τ × Array U256 → Own → Run) (k o : Grows), bs = wordsBytes (cells xs) → xs.size = m →
      Kept m a next k → Kept m a out o → ∀ s, turn i (Carried.make ys,xs) next out cd s = B i ys bs a k o s)
    (hr : ∀ i ys xs bs a, a = us → bs = wordsBytes (cells xs) → xs.size = m → ∀ s, rest (Carried.make ys,xs) cd s = R i ys bs a s) :
    filled n (init,xs) turn rest cd s =
      DAG.grow (fun i ys bs us k => B i ys bs us k (R i)) (R n) n n (Carried.words init) bs us s := by
  unfold filled loop
  suffices ∀ r a xs bs s, bs = wordsBytes (cells xs) → xs.size = m →
      loopFrom n (fun i a next => turn i a next fun b => rest b cd) rest cd r (a,xs) s =
        DAG.grow (fun i ys bs us k => B i ys bs us k (R i)) (R n) n r (Carried.words a) bs us s from this n init xs bs s is len
  intro r
  induction r with
  | zero => intro a xs bs s is len; rw [loopFrom,DAG.grow,← hr n _ xs bs us rfl is len,Carried.law]
  | succ r ih =>
    intro a xs bs s is len
    rw [loopFrom,DAG.grow,← hb _ _ xs bs us rfl (loopFrom n _ rest cd r) (fun b => rest b cd) _ _ is len
      (fun a xs bs s is len => ih a xs bs s is len) (fun a xs bs s is len => by rw [← hr _ _ xs bs us rfl is len,Carried.law]),Carried.law]

/-- A carried table can lie under read-only tables. Its loop changes only
    the selected slot of the region stack, including on an early exit. -/
def KeptBelow [Carried τ] (m d : Nat) (top : List Nat) (us : Nat → List Nat)
    (next : τ × Array U256 → Own → Run) (k : Grows) : Prop :=
  ∀ a xs bs s, bs = wordsBytes (cells xs) → xs.size = m →
    next (a,xs) s = k (Carried.words a) top (DAG.setRegion us d bs) s

private theorem replace_twice (us : Nat → List Nat) (d : Nat) (x y : List Nat) :
    DAG.setRegion (DAG.setRegion us d x) d y = DAG.setRegion us d y := by
  funext j
  by_cases eq : j = d
  · rw [eq,DAG.setRegion_eq,DAG.setRegion_eq]
  · rw [DAG.setRegion_ne _ _ eq,DAG.setRegion_ne _ _ eq,DAG.setRegion_ne _ _ eq]

theorem changedBelow [Carried τ] (cd : TxCall) (s : Own) (n : Nat) (init : τ) {xs : Array U256} {m : Nat}
    (d : Nat) (top : List Nat) (us : Nat → List Nat)
    (turn : Nat → τ × Array U256 → (τ × Array U256 → Own → Run) → (τ × Array U256 → Own → Run) → Entry) (rest : τ × Array U256 → Entry)
    {B : Nat → List Nat → List Nat → (Nat → List Nat) → Grows → Grows → Own → Run} {R : Nat → Grows}
    (is : us d = wordsBytes (cells xs)) (len : xs.size = m)
    (hb : ∀ i ys xs bs a, bs = top → a = DAG.setRegion us d (a d) → a d = wordsBytes (cells xs) → xs.size = m →
      ∀ (next out : τ × Array U256 → Own → Run) (k o : Grows), KeptBelow m d bs a next k → KeptBelow m d bs a out o →
        ∀ s, turn i (Carried.make ys,xs) next out cd s = B i ys bs a k o s)
    (hr : ∀ i ys xs bs a, bs = top → a = DAG.setRegion us d (a d) → a d = wordsBytes (cells xs) → xs.size = m →
      ∀ s, rest (Carried.make ys,xs) cd s = R i ys bs a s) :
    filled n (init,xs) turn rest cd s =
      DAG.grow (fun i ys bs a k => B i ys bs a k (R i)) (R n) n n (Carried.words init) top us s := by
  unfold filled loop
  have same : us = DAG.setRegion us d (us d) := by
    funext j
    by_cases eq : j = d
    · rw [eq,DAG.setRegion_eq]
    · rw [DAG.setRegion_ne _ _ eq]
  suffices ∀ r v xs a s, a = DAG.setRegion us d (a d) → a d = wordsBytes (cells xs) → xs.size = m →
      loopFrom n (fun i a next => turn i a next fun b => rest b cd) rest cd r (v,xs) s =
        DAG.grow (fun i ys bs a k => B i ys bs a k (R i)) (R n) n r (Carried.words v) top a s from this n init xs us s same is len
  intro r
  induction r with
  | zero => intro v xs a s eq is len; rw [loopFrom,DAG.grow,← hr n _ xs top a rfl eq is len,Carried.law]
  | succ r ih =>
    intro v xs a s eq is len
    have stable (b) : DAG.setRegion a d b = DAG.setRegion us d (DAG.setRegion a d b d) := by
      rw [DAG.setRegion_eq,eq,replace_twice]
    rw [loopFrom,DAG.grow,← hb _ _ xs top a rfl eq is len (loopFrom n _ rest cd r) (fun b => rest b cd) _ _
      (fun v xs bs s is len => ih v xs _ s (stable bs) (by rw [DAG.setRegion_eq,is]) len)
      (fun v xs bs s is len => by rw [← hr _ _ xs top _ rfl (stable bs) (by rw [DAG.setRegion_eq,is]) len,Carried.law]),Carried.law]

/-- The lower table changes one suspended region. The other is at the
    top of the stack. All unmentioned regions remain untouched. -/
def KeptBoth [Carried τ] (m n d : Nat) (us : Nat → List Nat)
    (next : τ × Array U256 × Array U256 → Own → Run) (k : Grows) : Prop :=
  ∀ v xs ys bs ts s, bs = wordsBytes (cells xs) → xs.size = m →
    ts = wordsBytes (cells ys) → ys.size = n →
    next (v,xs,ys) s = k (Carried.words v) ts (DAG.setRegion us d bs) s

theorem changedBoth [Carried τ] (cd : TxCall) (s : Own) (n : Nat) (init : τ)
    {xs ys : Array U256} {m a : Nat} (d : Nat) (top : List Nat) (us : Nat → List Nat)
    (turn : Nat → τ × Array U256 × Array U256 → (τ × Array U256 × Array U256 → Own → Run) →
      (τ × Array U256 × Array U256 → Own → Run) → Entry) (rest : τ × Array U256 × Array U256 → Entry)
    {B : Nat → List Nat → List Nat → (Nat → List Nat) → Grows → Grows → Own → Run} {R : Nat → Grows}
    (is : us d = wordsBytes (cells xs)) (len : xs.size = m)
    (upper : top = wordsBytes (cells ys)) (size : ys.size = a)
    (hb : ∀ i ws xs ys ts u, u = DAG.setRegion us d (u d) → u d = wordsBytes (cells xs) → xs.size = m →
      ts = wordsBytes (cells ys) → ys.size = a →
      ∀ (next out : τ × Array U256 × Array U256 → Own → Run) (k o : Grows), KeptBoth m a d u next k → KeptBoth m a d u out o →
        ∀ s, turn i (Carried.make ws,xs,ys) next out cd s = B i ws ts u k o s)
    (hr : ∀ i ws xs ys ts u, u = DAG.setRegion us d (u d) → u d = wordsBytes (cells xs) → xs.size = m →
      ts = wordsBytes (cells ys) → ys.size = a →
      ∀ s, rest (Carried.make ws,xs,ys) cd s = R i ws ts u s) :
    filled n (init,xs,ys) turn rest cd s =
      DAG.grow (fun i ws ts u k => B i ws ts u k (R i)) (R n) n n (Carried.words init) top us s := by
  unfold filled loop
  have same : us = DAG.setRegion us d (us d) := by
    funext j
    by_cases eq : j = d
    · rw [eq,DAG.setRegion_eq]
    · rw [DAG.setRegion_ne _ _ eq]
  suffices ∀ r v xs ys ts u s, u = DAG.setRegion us d (u d) → u d = wordsBytes (cells xs) → xs.size = m →
      ts = wordsBytes (cells ys) → ys.size = a →
      loopFrom n (fun i v next => turn i v next fun b => rest b cd) rest cd r (v,xs,ys) s =
        DAG.grow (fun i ws ts u k => B i ws ts u k (R i)) (R n) n r (Carried.words v) ts u s from
    this n init xs ys top us s same is len upper size
  intro r
  induction r with
  | zero =>
    intro v xs ys ts u s eq lo lm hi ha
    rw [loopFrom,DAG.grow,← hr n _ xs ys ts u eq lo lm hi ha,Carried.law]
  | succ r ih =>
    intro v xs ys ts u s eq lo lm hi ha
    have stable (b) : DAG.setRegion u d b = DAG.setRegion us d (DAG.setRegion u d b d) := by
      rw [DAG.setRegion_eq]
      funext j
      by_cases e : j = d
      · rw [e,DAG.setRegion_eq,DAG.setRegion_eq]
      · rw [DAG.setRegion_ne _ _ e,DAG.setRegion_ne _ _ e,eq,DAG.setRegion_ne _ _ e]
    rw [loopFrom,DAG.grow,← hb _ _ xs ys ts u eq lo lm hi ha (loopFrom n _ rest cd r) (fun b => rest b cd) _ _
      (fun v xs ys bs ts s lo lm hi ha => ih v xs ys ts _ s (stable bs) (by rw [DAG.setRegion_eq,lo]) lm hi ha)
      (fun v xs ys bs ts s lo lm hi ha => by rw [← hr _ _ xs ys ts _ (stable bs) (by rw [DAG.setRegion_eq,lo]) lm hi ha,Carried.law]),Carried.law]

/-! Words alone, handed over while another region is open: the graph has them
before the bytes of a region of their own, which has none. -/

theorem aborts_over (cd : TxCall) (s : Own) (sel : Nat) (xs : List Nat) :
    (abort sel xs : Entry) cd s = .reverts (callData sel xs ++ []) := by rw [List.append_nil]; rfl

theorem logged_over (cd : TxCall) (s : Own) (ts : List Nat) (d : U256) (k : Unit → Entry) {r : Run}
    (h : k () cd (s.emit ⟨ts,wordsBytes [d.val] ++ []⟩) = r) : (logWord ts d >>= k) cd s = if cd.static then .halts else r :=
  logged cd s ts d k (by rw [← h,List.append_nil])

/-- Solidity's panic, which a source names by its number. -/
theorem panic_req {β : Type} (b : Bool) (code : Nat) (k : Unit → Tx β) :
    (Core.req b (panicPayload code) >>= k) = if b then k () else abort 0x4e487b71 [code] := by
  unfold Core.req
  cases b
  · show (throw (panicPayload code) : Tx β) = _
    exact panic_eq code
  · rfl

/-! A table of constants. The test of the index is one of its own. -/

/-- Entry `i` of `xs`, and zero past the last. -/
def entry (xs : List Nat) (i : Nat) : Tx Nat := fun _ s => .pure (xs.getD i 0 % W) s

theorem table_in {t : Array Nat} {xs : List Nat} {i : Nat} (is : t = xs.toArray) (small : xs.all (Nat.blt · W) = true) (lt : i < xs.length) :
    (Core.tableGet t i : Tx Nat) = entry xs i := by
  subst is
  have get : xs.toArray[i]! = xs.getD i 0 := by simp [List.getD_eq_getElem?_getD,lt]
  unfold Core.tableGet Surface.Checked.get
  rw [ite_eq_left (show i < xs.toArray.size by simpa using lt),get]
  have fits : xs.getD i 0 < W := by
    rw [Kernel.getD_of_lt _ lt]; exact Nat.blt_eq.mp (List.all_eq_true.mp small _ (List.getElem_mem lt))
  funext cd s
  show RunWith.pure _ s = RunWith.pure _ s
  rw [Nat.mod_eq_of_lt fits]

theorem table_eq {t : Array Nat} {xs : List Nat} (n i : Nat) (is : t = xs.toArray) (small : xs.all (Nat.blt · W) = true) (len : xs.length = n) :
    (Core.tableGet t i : Tx Nat) = (Core.req (decide (i < n)) (panicPayload 0x32) >>= fun _ => entry xs i) := by
  subst len
  by_cases lt : i < xs.length
  · rw [table_in is small lt,decide_eq_true lt]; unfold Core.req; rfl
  · subst is
    rw [decide_eq_false lt]
    unfold Core.tableGet Surface.Checked.get Core.req
    rw [ite_eq_right (by simpa using lt)]; rfl

/-- An entry that is known is no read. -/
theorem table_at {t : Array Nat} {xs : List Nat} {i : Nat} (x : Nat) (is : t = xs.toArray) (small : xs.all (Nat.blt · W) = true)
    (at_ : xs[i]? = some x) : (Core.tableGet t i : Tx Nat) = pure x := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp at_
  rw [table_in is small lt]
  funext cd s
  show RunWith.pure (xs.getD i 0 % W) s = _
  rw [Kernel.getD_of_lt _ lt,Nat.mod_eq_of_lt (Nat.blt_eq.mp (List.all_eq_true.mp small _ (List.getElem_mem lt)))]
  rfl

/-- A mask is a test. -/
theorem mask_lt {a m n : Nat} (h : Nat.blt m n = true) : wand a m < n :=
  Nat.lt_of_le_of_lt Nat.and_le_right (Nat.blt_eq.mp h)

end Link
end Tarn.Tx

/-- info: 'Tarn.Tx.Link.grown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.Link.grown
/-- info: 'Tarn.Tx.Link.broken' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.Link.broken
/-- info: 'Tarn.Tx.Link.heaped' depends on axioms: [propext] -/
#guard_msgs in #print axioms Tarn.Tx.Link.heaped
/-- info: 'Tarn.Tx.Link.continued' depends on axioms: [propext] -/
#guard_msgs in #print axioms Tarn.Tx.Link.continued
/-- info: 'Tarn.Tx.Link.beside' does not depend on any axioms -/
#guard_msgs in #print axioms Tarn.Tx.Link.beside
/-- info: 'Tarn.Tx.Link.doubled' depends on axioms: [propext] -/
#guard_msgs in #print axioms Tarn.Tx.Link.doubled
/-- info: 'Tarn.Tx.Link.peeked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.Link.peeked
/-- info: 'Tarn.Tx.Link.poked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.Link.poked
/-- info: 'Tarn.Tx.Link.made_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.Link.made_table
/-- info: 'Tarn.Tx.Link.changed' does not depend on any axioms -/
#guard_msgs in #print axioms Tarn.Tx.Link.changed
/-- info: 'Tarn.Tx.Link.range_filled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.Link.range_filled
/-- info: 'Tarn.Tx.Link.of_known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.Link.of_known
/-- info: 'Tarn.Tx.Link.placed' depends on axioms: [propext] -/
#guard_msgs in #print axioms Tarn.Tx.Link.placed
