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
/-- The second of two lists that a loop writes. -/
def DAG.second (_ : List Nat) : List Nat := []
/-- The list of a loop that runs while another list lies open. -/
def DAG.upon (_ : List Nat) : List Nat := []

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

theorem head_word (x : Nat) {as : List Item} {n : Nat} {hs : List Nat} (h : heads as n = hs) :
    heads (.word x :: as) n = x :: hs := congrArg (x :: ·) h
theorem head_tail (bs : List Bit) {as : List Item} {n p : Nat} {hs : List Nat} (is : n = p) (h : heads as (total n bs) = hs) :
    heads (.tail bs :: as) n = p :: hs := by subst is; exact congrArg (n :: ·) h

def tails : List Item → List Bit
  | [] => []
  | .word _ :: as => tails as
  | .tail bs :: as => bs ++ tails as

theorem encoded_bits (cd : TxCall) (as : List Item) {hs : List Nat} (is : heads as (32 * as.length) = hs) :
    encoded (as.map (Item.arg cd)) = flat cd (hs.map .word ++ tails as) := by
  subst is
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
  rw [head,rest,List.length_map,flat_append,← flat_words]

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

def Small : List Bit → Prop
  | [] => True
  | .word _ :: bs => Small bs
  | .bytes _ len :: bs | .raw _ len :: bs => len < 2^64 ∧ Small bs
  | .part n _ :: bs => n ≤ 32 ∧ Small bs
  | .held _ :: _ | .reply .. :: _ => False

private def more : Option Nat → Nat → Nat
  | none, x => x
  | some a, x => wadd a x

/-- `total n bs` as the code has it: the lengths first, then one constant. -/
def place : Nat → Option Nat → List Bit → Nat
  | n, a, [] => match a with
    | none => n
    | some a => wadd n a
  | n, a, .word _ :: bs => place (n+32) a bs
  | n, a, .bytes _ len :: bs => place n (some (more a (wand (wadd len 31) (W-32)))) bs
  | n, a, .raw _ len :: bs => place n (some (more a len)) bs
  | n, a, .part k _ :: bs => place (n+k) a bs
  | n, _, .held _ :: _ | n, _, .reply .. :: _ => n

private theorem more_eq {a : Option Nat} {x : Nat} (h : a.getD 0 + x < W) : more a x = a.getD 0 + x := by
  cases a with
  | none => exact (Nat.zero_add x).symm
  | some a => exact Nat.mod_eq_of_lt h

private theorem joined {n a : Nat} (h : n + a < W) : wadd n a = n + a := Nat.mod_eq_of_lt h

theorem place_eq : ∀ (bs : List Bit) (n : Nat) (a : Option Nat), Small bs → n + a.getD 0 + bs.length * 2^65 < W →
    place n a bs = total (n + a.getD 0) bs
  | [],n,none,_,_ => rfl
  | [],n,some a,_,h => by
    simp only [Option.getD_some,List.length_nil,Nat.zero_mul,Nat.add_zero] at h
    exact joined h
  | .word x :: bs,n,a,s,h => by
    rw [List.length_cons] at h
    show place (n+32) a bs = total (n + a.getD 0 + 32) bs
    rw [place_eq bs (n+32) a s (by omega)]
    congr 1; omega
  | .part k x :: bs,n,a,⟨l,s⟩,h => by
    rw [List.length_cons] at h
    show place (n+k) a bs = total (n + a.getD 0 + k) bs
    rw [place_eq bs (n+k) a s (by omega)]
    congr 1; omega
  | .bytes o len :: bs,n,a,⟨l,s⟩,h => by
    rw [List.length_cons] at h
    show place n (some (more a (wand (wadd len 31) (W-32)))) bs = total (n + a.getD 0 + (len + (32 - len % 32) % 32)) bs
    have pad : (32 - len % 32) % 32 < 32 := Nat.mod_lt _ (by decide)
    have is := DAG.fill_eq (n := len) (by omega)
    rw [is,more_eq (by omega),place_eq bs n _ s (by rw [Option.getD_some]; omega)]
    congr 1; rw [Option.getD_some]; omega
  | .raw o len :: bs,n,a,⟨l,s⟩,h => by
    rw [List.length_cons] at h
    show place n (some (more a len)) bs = total (n + a.getD 0 + len) bs
    rw [more_eq (by omega),place_eq bs n _ s (by rw [Option.getD_some]; omega)]
    congr 1; rw [Option.getD_some]; omega

/-- One place of a head. `n` are the bytes before the first piece. -/
theorem placed (n k : Nat) (bs : List Bit) (few : Nat.ble (n + k * 2^65) (2^255) = true) (count : bs.length = k)
    (s : Small bs) : total n bs = place n none bs :=
  (place_eq bs n none s (by
    rw [count]; exact Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true few) (by decide))).symm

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

/-- The state of a loop with its list behind the words. -/
def Lane.only : Lane (List Nat) (PUnit × List Nat) := ⟨fun a => (⟨⟩,a),(·.2),fun _ => rfl⟩
def Lane.first (l : Lane α τ) : Lane (List Nat × α) (τ × List Nat) :=
  ⟨fun a => (l.put a.2,a.1),fun a => (a.2,l.get a.1),fun a => by rw [l.law]⟩
def Lane.final (l : Lane α τ) : Lane (α × List Nat) (τ × List Nat) :=
  ⟨fun a => (l.put a.1,a.2),fun a => (l.get a.1,a.2),fun a => by rw [l.law]⟩
def Lane.behind {υ : Type} (l : Lane α τ) (r : Lane β (σ × υ)) : Lane (α × β) ((τ × σ) × υ) :=
  ⟨fun a => ((l.put a.1,(r.put a.2).1),(r.put a.2).2),fun a => (l.get a.1.1,r.get (a.1.2,a.2)),fun a => by rw [l.law,r.law]⟩

/-- The first of two lists. -/
def Lane.before (r : Lane β (σ × List Nat)) : Lane (List Nat × β) (σ × (List Nat × List Nat)) :=
  ⟨fun a => ((r.put a.2).1,(a.1,(r.put a.2).2)),fun a => (a.2.1,r.get (a.1,a.2.2)),fun a => by rw [r.law]⟩

theorem only_put (a : List Nat) : Lane.only.put a = (⟨⟩,a) := rfl
theorem only_get (a : PUnit × List Nat) : Lane.only.get a = a.2 := rfl
theorem first_put (l : Lane α τ) (a : List Nat × α) : l.first.put a = (l.put a.2,a.1) := rfl
theorem first_get (l : Lane α τ) (a : τ × List Nat) : l.first.get a = (a.2,l.get a.1) := rfl
theorem final_put (l : Lane α τ) (a : α × List Nat) : l.final.put a = (l.put a.1,a.2) := rfl
theorem final_get (l : Lane α τ) (a : τ × List Nat) : l.final.get a = (l.get a.1,a.2) := rfl
theorem behind_put {υ : Type} (l : Lane α τ) (r : Lane β (σ × υ)) (a : α × β) :
    (l.behind r).put a = ((l.put a.1,(r.put a.2).1),(r.put a.2).2) := rfl
theorem behind_get {υ : Type} (l : Lane α τ) (r : Lane β (σ × υ)) (a : (τ × σ) × υ) :
    (l.behind r).get a = (l.get a.1.1,r.get (a.1.2,a.2)) := rfl
theorem before_put (r : Lane β (σ × List Nat)) (a : List Nat × β) : r.before.put a = ((r.put a.2).1,(a.1,(r.put a.2).2)) := rfl
theorem before_get (r : Lane β (σ × List Nat)) (a : σ × (List Nat × List Nat)) : r.before.get a = (a.2.1,r.get (a.1,a.2.2)) := rfl

private theorem one_more (ws : List Nat) (x : Nat) : wordsBytes (ws ++ [x]) = wordsBytes ws ++ bytesOf 32 x := by
  induction ws with
  | nil => exact List.append_nil _
  | cons w ws ih =>
    show bytesOf 32 w ++ wordsBytes (ws ++ [x]) = (bytesOf 32 w ++ wordsBytes ws) ++ bytesOf 32 x
    rw [ih,List.append_assoc]

/-- What takes the words that a loop carries, the bytes of the region that its
    turns write and those of the regions under it. -/
abbrev Grows := List Nat → List Nat → (Nat → List Nat) → Own → Run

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
/-- info: 'Tarn.Tx.Link.range_filled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.Link.range_filled
/-- info: 'Tarn.Tx.Link.of_known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.Link.of_known
/-- info: 'Tarn.Tx.Link.placed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.Link.placed
