/-
What the checker's proofs know of `Kernel.lean`'s language: the word a
node is, one lemma a constructor (`den_add` and the rest, as `Lang.lean`
has them for its own), and a loop and a function over words alone.

The checker takes none of the nodes that only `Kernel.lean` has, so its
proofs speak of words: `L.wturned` and `L.wcalled` are a loop's end and a
function's results as lists of words, `wturns` and `wapplied` what a body
of words alone (`Body.plain`) computes, and `loopsBelow_at` and its like
say that for such a body the two are the same. A body of words that
asks and stops (`Body.ends`) has its own: a turn goes on, stops or fails
(`turn_ends`), `turns_go`, `turns_stop` and `turns_fail` say how a loop
of them ends, and `outcomeOf_ran` and `outcomeOf_ranIf` what a kernel
that asks its loop to have run does. An array has no lemma here: nothing
can be concluded about a node the checker would have to refuse.

Not trusted, and no final theorem is stated with a definition of it.
-/
import Adder.Proof.Bridge
import Adder.Trie

namespace Adder.Kernel

/-- A parameter of a body, as a word. -/
instance : CoeFun Env (fun _ => Nat → Nat) := ⟨Env.word⟩

/-- A body of words alone that asks nothing and never stops. -/
def Body.plain (nodes : List Node) (next : List Nat) : Body := ⟨nodes, next, [], [], none⟩

/-- The words a loop over words alone ends in; none where it failed. -/
def Loops.wturned (L : Loops) (b r : Nat) (σ : List Nat) : List Nat := (L.turned b r ⟨σ, []⟩).words

/-- The words a function of words alone returns; none where it failed. -/
def Loops.wcalled (L : Loops) (f : Nat) (args : List Nat) : List Nat := (L.called f ⟨args, []⟩).words

/-- A loop's parameters when its state is the words `σ`. -/
def wloopEnv (size : Nat) (σ : List Nat) (r : Nat) : Env := loopEnv size ⟨σ, []⟩ r

/-- A function's parameters when its arguments are the words `args`. -/
def wcallEnv (args : List Nat) : Env := callEnv ⟨args, []⟩

theorem wloopEnv_apply (size : Nat) (σ : List Nat) (r j : Nat) :
    wloopEnv size σ r j = if j = size then r else nth σ j := rfl

theorem wcallEnv_apply (args : List Nat) (j : Nat) : wcallEnv args j = nth args j := rfl

theorem input_parts (cd : Call) (V : List Nat) (A : List (List Nat)) (data : Bool) (xs : List Nat) :
    (callParts data xs).flatMap (partBytes cd V A) =
      callInput cd data (xs.map (nth V)) := by
  have full (x : Nat) : (wordBytes x).take 32 = wordBytes x :=
    List.take_of_length_le (by simp [wordBytes])
  have words (ys : List Nat) :
      (ys.map fun x => Part.word x 0 32).flatMap (partBytes cd V A) =
        (ys.map (nth V)).flatMap wordBytes := by
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      simp only [List.map,List.flatMap_cons,ih]
      simp [partBytes,full]
  cases data
  · exact words _
  · match xs with
    | [] | [_] | _::_::_::_ => exact words _
    | [x,y] => simp [callParts,partBytes,callInput,dataBytes]

def PartBelow (k : Nat) : Part → Prop
  | .word x _ _ => x < k
  | .data off len => off < k ∧ len < k
  | .bytePrefix a len => a < k ∧ len < k
  | .arr a start count _ => a < k ∧ start < k ∧ count < k

def partsBelow (k : Nat) : List Part → Prop
  | [] => True
  | p :: ps => PartBelow k p ∧ partsBelow k ps

/-- A node reads only positions below `k`. -/
def ReadsBelow (k : Nat) : Node → Prop
  | .input _ => True
  | .const _ => True
  | .add x y => x < k ∧ y < k
  | .mul x y => x < k ∧ y < k
  | .ite c x y => c < k ∧ x < k ∧ y < k
  | .neg x => x < k
  | .word _ => True
  | .read x => x < k
  | .size => True
  | .value => True
  | .keccak args => allBelow k args
  | .hash args _ => allBelow k args
  | .num _ => True
  | .ofWord x => x < k
  | .op _ args => allBelow k args
  | .var _ => True
  | .pick _ _ _ => True
  | .wvar _ => True
  | .loop _ count init ainit _ => count < k ∧ allBelow k init ∧ allBelow k ainit
  | .call _ args aargs _ => allBelow k args ∧ allBelow k aargs
  | .anew n v => n < k ∧ v < k
  | .alit _ => True
  | .amk xs => allBelow k xs
  | .aset a i v => a < k ∧ i < k ∧ v < k
  | .apush a v => a < k ∧ v < k
  | .aite c x y => c < k ∧ x < k ∧ y < k
  | .avar _ => True
  | .acopy a off => a < k ∧ off < k
  | .aget a i => a < k ∧ i < k
  | .alen a => a < k
  | .pre _ _ parts _ | .hashOf parts => partsBelow k parts

theorem anth_append_left : ∀ (l r : List (List Nat)) (i : Nat), i < l.length → anth (l ++ r) i = anth l i
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, _ => rfl
  | _ :: l, r, i + 1, h => by
      have h' : i < l.length := by simpa using h
      simpa [anth] using anth_append_left l r i h'

theorem anth_append_length : ∀ (l : List (List Nat)) (v : List Nat), anth (l ++ [v]) l.length = v
  | [], _ => rfl
  | _ :: l, v => by simpa [anth] using anth_append_length l v

theorem evalFrom_length (μ : Nat) (cd : Call) (L : Loops) (env : Env) :
    ∀ (ns : List Node) (acc : List Nat) (aacc : List (List Nat)), acc.length = aacc.length →
      (evalFrom μ cd L env ns acc aacc).1.length = (evalFrom μ cd L env ns acc aacc).2.length
  | [], _, _, h => h
  | n :: ns, acc, aacc, h => by
      rw [evalFrom]
      exact evalFrom_length μ cd L env ns _ _ (by simp [h])

theorem evalFrom_prefix (μ : Nat) (cd : Call) (L : Loops) (env : Env) :
    ∀ (ns : List Node) (acc : List Nat) (aacc : List (List Nat)) (i : Nat), i < acc.length →
      nth (evalFrom μ cd L env ns acc aacc).1 i = nth acc i
  | [], _, _, _, _ => rfl
  | n :: ns, acc, aacc, i, h => by
      have h' : i < (acc ++ [(evalNode μ cd L env acc aacc n).1]).length := by simp; omega
      rw [evalFrom, evalFrom_prefix μ cd L env ns _ _ i h', nth_append_left _ _ _ h]

theorem evalFrom_aprefix (μ : Nat) (cd : Call) (L : Loops) (env : Env) :
    ∀ (ns : List Node) (acc : List Nat) (aacc : List (List Nat)) (i : Nat), i < aacc.length →
      anth (evalFrom μ cd L env ns acc aacc).2 i = anth aacc i
  | [], _, _, _, _ => rfl
  | n :: ns, acc, aacc, i, h => by
      have h' : i < (aacc ++ [(evalNode μ cd L env acc aacc n).2]).length := by simp; omega
      rw [evalFrom, evalFrom_aprefix μ cd L env ns _ _ i h', anth_append_left _ _ _ h]

theorem map_anth_congr {l l' : List (List Nat)} {k : Nat} (h : ∀ i, i < k → anth l i = anth l' i) :
    ∀ init : List Nat, allBelow k init → init.map (anth l) = init.map (anth l')
  | [], _ => rfl
  | x :: xs, ⟨hx, hxs⟩ => by simp [List.map, h x hx, map_anth_congr h xs hxs]

theorem partBytes_congr (cd : Call) {l l' : List Nat} {a a' : List (List Nat)} {k : Nat}
    (h : ∀ i, i < k → nth l i = nth l' i) (ha : ∀ i, i < k → anth a i = anth a' i) :
    ∀ p : Part, PartBelow k p → partBytes cd l a p = partBytes cd l' a' p
  | .word x _ _, hx => by simp [partBytes, h x hx]
  | .data off len, ⟨ho, hl⟩ => by simp [partBytes, h off ho, h len hl]
  | .bytePrefix x n, ⟨hx, hn⟩ => by simp [partBytes, ha x hx, h n hn]
  | .arr x start count _, ⟨hx, hs, hc⟩ => by simp [partBytes, ha x hx, h start hs, h count hc]

theorem parts_congr (cd : Call) {l l' : List Nat} {a a' : List (List Nat)} {k : Nat}
    (h : ∀ i, i < k → nth l i = nth l' i) (ha : ∀ i, i < k → anth a i = anth a' i) :
    ∀ ps : List Part, partsBelow k ps → ps.flatMap (partBytes cd l a) = ps.flatMap (partBytes cd l' a')
  | [], _ => rfl
  | p :: ps, ⟨hp, hps⟩ => by
      simp [List.flatMap_cons, partBytes_congr cd h ha p hp, parts_congr cd h ha ps hps]

theorem evalNode_congr (μ : Nat) (cd : Call) (L : Loops) (env : Env) {l l' : List Nat} {a a' : List (List Nat)} {k : Nat}
    (h : ∀ i, i < k → nth l i = nth l' i) (ha : ∀ i, i < k → anth a i = anth a' i) :
    ∀ n : Node, ReadsBelow k n → evalNode μ cd L env l a n = evalNode μ cd L env l' a' n
  | .input _, _ => rfl
  | .const _, _ => rfl
  | .var _, _ => rfl
  | .pick _ _ _, _ => rfl
  | .wvar _, _ => rfl
  | .word _, _ => rfl
  | .size, _ => rfl
  | .value, _ => rfl
  | .num _, _ => rfl
  | .alit _, _ => rfl
  | .avar _, _ => rfl
  | .loop _ count init ainit _, hr => by
      simp [evalNode, stOf, h count hr.1, map_nth_congr h init hr.2.1, map_anth_congr ha ainit hr.2.2]
  | .call _ args aargs _, hr => by simp [evalNode, stOf, map_nth_congr h args hr.1, map_anth_congr ha aargs hr.2]
  | .op _ args, hr => by simp [evalNode, map_nth_congr h args hr]
  | .ite c x y, ⟨hc, hx, hy⟩ => by simp [evalNode, h c hc, h x hx, h y hy]
  | .neg x, hx => by simp [evalNode, h x hx]
  | .read x, hx => by simp [evalNode, h x hx]
  | .keccak args, hr => by simp [evalNode, map_nth_congr h args hr]
  | .hash args _, hr => by simp [evalNode, map_nth_congr h args hr]
  | .ofWord x, hx => by simp [evalNode, h x hx]
  | .add x y, ⟨hx, hy⟩ => by simp [evalNode, h x hx, h y hy]
  | .mul x y, ⟨hx, hy⟩ => by simp [evalNode, h x hx, h y hy]
  | .anew n v, ⟨hn, hv⟩ => by simp [evalNode, h n hn, h v hv]
  | .amk xs, hr => by simp [evalNode, map_nth_congr h xs hr]
  | .aset x i v, ⟨hx, hi, hv⟩ => by simp [evalNode, ha x hx, h i hi, h v hv]
  | .apush x v, ⟨hx, hv⟩ => by simp [evalNode, ha x hx, h v hv]
  | .aite c x y, ⟨hc, hx, hy⟩ => by simp [evalNode, h c hc, ha x hx, ha y hy]
  | .acopy x off, ⟨hx, ho⟩ => by simp [evalNode, ha x hx, h off ho]
  | .aget x i, ⟨hx, hi⟩ => by simp [evalNode, ha x hx, h i hi]
  | .alen x, hx => by simp [evalNode, ha x hx]
  | .pre _ _ parts _, hr => by simp [evalNode, parts_congr cd h ha parts hr]
  | .hashOf parts, hr => by simp [evalNode, parts_congr cd h ha parts hr]

theorem evalFrom_at (μ : Nat) (cd : Call) (L : Loops) (env : Env) :
    ∀ (ns : List Node) (acc : List Nat) (aacc : List (List Nat)) (j : Nat) (n : Node), acc.length = aacc.length →
      nodeAt ns j = some n → ReadsBelow (acc.length + j) n →
      (nth (evalFrom μ cd L env ns acc aacc).1 (acc.length + j), anth (evalFrom μ cd L env ns acc aacc).2 (acc.length + j)) =
        evalNode μ cd L env (evalFrom μ cd L env ns acc aacc).1 (evalFrom μ cd L env ns acc aacc).2 n
  | [], _, _, _, _, _, h, _ => by simp [nodeAt] at h
  | m :: ms, acc, aacc, 0, n, hl, h, hr => by
      have hm : m = n := by simpa [nodeAt] using h
      subst hm
      have hlen : acc.length < (acc ++ [(evalNode μ cd L env acc aacc m).1]).length := by simp
      have halen : acc.length < (aacc ++ [(evalNode μ cd L env acc aacc m).2]).length := by simp [hl]
      have hpre : ∀ i, i < acc.length → nth acc i = nth (evalFrom μ cd L env (m :: ms) acc aacc).1 i := by
        intro i hi
        have hi' : i < (acc ++ [(evalNode μ cd L env acc aacc m).1]).length := by simp; omega
        rw [evalFrom, evalFrom_prefix μ cd L env ms _ _ i hi', nth_append_left _ _ _ hi]
      have hapre : ∀ i, i < acc.length → anth aacc i = anth (evalFrom μ cd L env (m :: ms) acc aacc).2 i := by
        intro i hi
        have hi0 : i < aacc.length := by omega
        have hi' : i < (aacc ++ [(evalNode μ cd L env acc aacc m).2]).length := by simp; omega
        rw [evalFrom, evalFrom_aprefix μ cd L env ms _ _ i hi', anth_append_left _ _ _ hi0]
      rw [← evalNode_congr μ cd L env hpre hapre m (by simpa using hr)]
      rw [evalFrom, Nat.add_zero, evalFrom_prefix μ cd L env ms _ _ _ hlen, evalFrom_aprefix μ cd L env ms _ _ _ halen,
        nth_append_length]
      have : anth (aacc ++ [(evalNode μ cd L env acc aacc m).2]) acc.length = (evalNode μ cd L env acc aacc m).2 := by
        rw [hl]; exact anth_append_length _ _
      rw [this]
  | m :: ms, acc, aacc, j + 1, n, hl, h, hr => by
      have h' : nodeAt ms j = some n := by simpa [nodeAt] using h
      have hlj : (acc ++ [(evalNode μ cd L env acc aacc m).1]).length + j = acc.length + (j + 1) := by simp; omega
      have := evalFrom_at μ cd L env ms (acc ++ [(evalNode μ cd L env acc aacc m).1])
        (aacc ++ [(evalNode μ cd L env acc aacc m).2]) j n (by simp [hl]) h' (by rw [hlj]; exact hr)
      rw [hlj] at this
      simpa [evalFrom] using this

/-- A node's word is its operation applied to what it names. -/
theorem den_eq (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (r : Nat) (n : Node)
    (h : nodeAt g r = some n) (hr : ReadsBelow r n) :
    den μ cd L env g r = (evalNode μ cd L env (eval μ cd L env g).1 (eval μ cd L env g).2 n).1 := by
  have := evalFrom_at μ cd L env g [] [] r n rfl h (by simpa using hr)
  have := congrArg Prod.fst this
  simpa [den, eval] using this

theorem den_add (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r x y : Nat}
    (h : nodeAt g r = some (.add x y)) (hx : x < r) (hy : y < r) :
    den μ cd L env g r = (den μ cd L env g x + den μ cd L env g y) % μ := by
  rw [den_eq μ cd L env g r _ h ⟨hx, hy⟩]; rfl

theorem den_mul (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r x y : Nat}
    (h : nodeAt g r = some (.mul x y)) (hx : x < r) (hy : y < r) :
    den μ cd L env g r = (den μ cd L env g x * den μ cd L env g y) % μ := by
  rw [den_eq μ cd L env g r _ h ⟨hx, hy⟩]; rfl

theorem den_const (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r c : Nat}
    (h : nodeAt g r = some (.const c)) : den μ cd L env g r = c % μ := by
  rw [den_eq μ cd L env g r _ h trivial]; rfl

theorem den_input (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r off : Nat}
    (h : nodeAt g r = some (.input off)) : den μ cd L env g r = cd off % μ := by
  rw [den_eq μ cd L env g r _ h trivial]; rfl

theorem den_ite (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r c x y : Nat}
    (h : nodeAt g r = some (.ite c x y)) (hc : c < r) (hx : x < r) (hy : y < r) :
    den μ cd L env g r = if den μ cd L env g c = 0 then den μ cd L env g y else den μ cd L env g x := by
  rw [den_eq μ cd L env g r _ h ⟨hc, hx, hy⟩]; rfl

theorem den_neg (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r x : Nat}
    (h : nodeAt g r = some (.neg x)) (hx : x < r) : den μ cd L env g r = (μ - den μ cd L env g x % μ) % μ := by
  rw [den_eq μ cd L env g r _ h hx]; rfl

theorem den_word (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r off : Nat}
    (h : nodeAt g r = some (.word off)) : den μ cd L env g r = cd off := by
  rw [den_eq μ cd L env g r _ h trivial]; rfl

theorem den_read (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r x : Nat}
    (h : nodeAt g r = some (.read x)) (hx : x < r) : den μ cd L env g r = cd (den μ cd L env g x) := by
  rw [den_eq μ cd L env g r _ h hx]; rfl

theorem den_size (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r : Nat}
    (h : nodeAt g r = some .size) : den μ cd L env g r = cd.size % W := by
  rw [den_eq μ cd L env g r _ h trivial]; rfl

theorem den_value (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r : Nat}
    (h : nodeAt g r = some .value) : den μ cd L env g r = cd.value % W := by
  rw [den_eq μ cd L env g r _ h trivial]; rfl

theorem den_keccak (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r : Nat} {args : List Nat}
    (h : nodeAt g r = some (.keccak args)) (ha : allBelow r args) :
    den μ cd L env g r = cd.hashWords (args.map (den μ cd L env g)) := by
  rw [den_eq μ cd L env g r _ h ha]; rfl

theorem den_hash (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r : Nat} {args : List Nat}
    {cuts : List (Nat × Nat)} (h : nodeAt g r = some (.hash args cuts)) (ha : allBelow r args) :
    den μ cd L env g r = cd.hashParts (args.map (den μ cd L env g)) cuts := by
  rw [den_eq μ cd L env g r _ h ha]; rfl

theorem den_num (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r c : Nat}
    (h : nodeAt g r = some (.num c)) : den μ cd L env g r = c := by
  rw [den_eq μ cd L env g r _ h trivial]; rfl

theorem den_ofWord (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r x : Nat}
    (h : nodeAt g r = some (.ofWord x)) (hx : x < r) : den μ cd L env g r = den μ cd L env g x % μ := by
  rw [den_eq μ cd L env g r _ h hx]; rfl

theorem den_var (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r j : Nat}
    (h : nodeAt g r = some (.var j)) : den μ cd L env g r = env j % μ := by
  rw [den_eq μ cd L env g r _ h trivial]; rfl

theorem den_op (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r : Nat} {o : Op} {args : List Nat}
    (h : nodeAt g r = some (.op o args)) (ha : allBelow r args) :
    den μ cd L env g r = o.eval (args.map (den μ cd L env g)) := by
  rw [den_eq μ cd L env g r _ h ha]; rfl

theorem den_pick (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r mask j : Nat} {table : List Nat}
    (h : nodeAt g r = some (.pick table mask j)) :
    den μ cd L env g r = nth table (Nat.land (env j) mask) % μ := by
  rw [den_eq μ cd L env g r _ h trivial]; rfl

theorem den_wvar (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r j : Nat}
    (h : nodeAt g r = some (.wvar j)) : den μ cd L env g r = env j := by
  rw [den_eq μ cd L env g r _ h trivial]; rfl

/-- A loop over words alone, read as a residue. -/
theorem den_loop (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r b count j : Nat} {init : List Nat}
    (h : nodeAt g r = some (.loop b count init [] (.res j))) (hcount : count < r) (hinit : allBelow r init) :
    den μ cd L env g r = nth (L.wturned b (den μ cd L env g count) (init.map (den μ cd L env g))) j % μ := by
  rw [den_eq μ cd L env g r _ h ⟨hcount, hinit, trivial⟩]; rfl

/-- A loop over words alone, as it is. -/
theorem den_wloop (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r b count j : Nat} {init : List Nat}
    (h : nodeAt g r = some (.loop b count init [] (.word j))) (hcount : count < r) (hinit : allBelow r init) :
    den μ cd L env g r = nth (L.wturned b (den μ cd L env g count) (init.map (den μ cd L env g))) j := by
  rw [den_eq μ cd L env g r _ h ⟨hcount, hinit, trivial⟩]; rfl

theorem den_call (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r f j : Nat} {args : List Nat}
    (h : nodeAt g r = some (.call f args [] (.res j))) (ha : allBelow r args) :
    den μ cd L env g r = nth (L.wcalled f (args.map (den μ cd L env g))) j % μ := by
  rw [den_eq μ cd L env g r _ h ⟨ha, trivial⟩]; rfl

theorem den_wcall (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r f j : Nat} {args : List Nat}
    (h : nodeAt g r = some (.call f args [] (.word j))) (ha : allBelow r args) :
    den μ cd L env g r = nth (L.wcalled f (args.map (den μ cd L env g))) j := by
  rw [den_eq μ cd L env g r _ h ⟨ha, trivial⟩]; rfl

/-! ### Arrays -/

/-- A node's array is its operation applied to what it names. -/
theorem aden_eq (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (r : Nat) (n : Node)
    (h : nodeAt g r = some n) (hr : ReadsBelow r n) :
    aden μ cd L env g r = (evalNode μ cd L env (eval μ cd L env g).1 (eval μ cd L env g).2 n).2 := by
  have := evalFrom_at μ cd L env g [] [] r n rfl h (by simpa using hr)
  have := congrArg Prod.snd this
  simpa [aden, eval] using this

theorem aden_anew (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r n v : Nat}
    (h : nodeAt g r = some (.anew n v)) (hn : n < r) (hv : v < r) :
    aden μ cd L env g r = List.replicate (den μ cd L env g n) (den μ cd L env g v) := by
  rw [aden_eq μ cd L env g r _ h ⟨hn, hv⟩]; rfl

theorem aden_aset (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r a i v : Nat}
    (h : nodeAt g r = some (.aset a i v)) (ha : a < r) (hi : i < r) (hv : v < r) :
    aden μ cd L env g r = setAt (aden μ cd L env g a) (den μ cd L env g i) (den μ cd L env g v) := by
  rw [aden_eq μ cd L env g r _ h ⟨ha, hi, hv⟩]; rfl

theorem aden_aite (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r c x y : Nat}
    (h : nodeAt g r = some (.aite c x y)) (hc : c < r) (hx : x < r) (hy : y < r) :
    aden μ cd L env g r = if den μ cd L env g c = 0 then aden μ cd L env g y else aden μ cd L env g x := by
  rw [aden_eq μ cd L env g r _ h ⟨hc, hx, hy⟩]; rfl

theorem aden_acopy (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r a off : Nat}
    (h : nodeAt g r = some (.acopy a off)) (ha : a < r) (ho : off < r) :
    aden μ cd L env g r =
      (List.range (aden μ cd L env g a).length).map fun i => cd ((den μ cd L env g off + 32 * i % W) % W) := by
  rw [aden_eq μ cd L env g r _ h ⟨ha, ho⟩]; rfl

theorem aden_avar (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r j : Nat}
    (h : nodeAt g r = some (.avar j)) : aden μ cd L env g r = env.arr j := by
  rw [aden_eq μ cd L env g r _ h trivial]; rfl

theorem aden_alit (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {a : Nat} {xs : List Nat}
    (h : nodeAt g a = some (.alit xs)) : aden μ cd L env g a = xs := by
  rw [aden_eq μ cd L env g a _ h trivial]; rfl

theorem den_aget (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r a i : Nat}
    (h : nodeAt g r = some (.aget a i)) (ha : a < r) (hi : i < r) :
    den μ cd L env g r = nth (aden μ cd L env g a) (den μ cd L env g i) := by
  rw [den_eq μ cd L env g r _ h ⟨ha, hi⟩]; rfl

theorem den_alen (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r a : Nat}
    (h : nodeAt g r = some (.alen a)) (ha : a < r) :
    den μ cd L env g r = (aden μ cd L env g a).length % W := by
  rw [den_eq μ cd L env g r _ h ha]; rfl

/-- The hash of one array's entries from one on, each a whole word. -/
theorem den_hashArr (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r a s n : Nat}
    (h : nodeAt g r = some (.hashOf [.arr a s n 32])) (ha : a < r) (hs : s < r) (hn : n < r) :
    den μ cd L env g r =
      cd.chain.hash ((((aden μ cd L env g a).drop (den μ cd L env g s)).take (den μ cd L env g n)).flatMap wordBytes) % W := by
  rw [den_eq μ cd L env g r _ h ⟨⟨ha, hs, hn⟩, trivial⟩]
  simp [evalNode, partBytes, den, aden]

theorem setAt_length : ∀ (l : List Nat) (i v : Nat), (setAt l i v).length = l.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, v => by simp [setAt, setAt_length l i v]

theorem nth_setAt_same : ∀ (l : List Nat) (i v : Nat), i < l.length → nth (setAt l i v) i = v
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, _ => rfl
  | _ :: l, i + 1, v, h => by
      have h' : i < l.length := by simpa using h
      simpa [setAt, nth] using nth_setAt_same l i v h'

theorem nth_setAt_other : ∀ (l : List Nat) (i k v : Nat), k ≠ i → nth (setAt l i v) k = nth l k
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, h => absurd rfl h
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: l, i + 1, k + 1, v, h => by
      simpa [setAt, nth] using nth_setAt_other l i k v (by omega)

theorem setAt_past : ∀ (l : List Nat) (i v : Nat), l.length ≤ i → setAt l i v = l
  | [], _, _, _ => rfl
  | _ :: _, 0, _, h => by simp at h
  | a :: l, i + 1, v, h => by
      have h' : l.length ≤ i := by simpa using h
      simp [setAt, setAt_past l i v h']

theorem nth_past : ∀ (l : List Nat) (i : Nat), l.length ≤ i → nth l i = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: l, i + 1, h => by
      have h' : l.length ≤ i := by simpa using h
      simpa [nth] using nth_past l i h'

theorem nth_map_range' (f : Nat → Nat) : ∀ (n lo i : Nat), i < n → nth ((List.range' lo n).map f) i = f (lo + i)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | n + 1, lo, i + 1, h => by
      rw [List.range'_succ, List.map_cons, nth, nth_map_range' f n (lo + 1) i (by omega)]
      congr 1
      omega

theorem nth_map_range (f : Nat → Nat) (n i : Nat) (h : i < n) : nth ((List.range n).map f) i = f i := by
  rw [List.range_eq_range', nth_map_range' f n 0 i h, Nat.zero_add]

/-- Two lists as long as each other with the same entries are one. -/
theorem list_eq_of_nth : ∀ (l l' : List Nat), l.length = l'.length → (∀ i, i < l.length → nth l i = nth l' i) → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => absurd h (Nat.succ_ne_zero _).symm
  | _ :: _, [], h, _ => absurd h (Nat.succ_ne_zero _)
  | a :: l, b :: l', h, he => by
      have h0 : a = b := he 0 (Nat.succ_pos _)
      subst h0
      rw [list_eq_of_nth l l' (Nat.succ.inj h) (fun i hi => he (i + 1) (Nat.succ_lt_succ hi))]

theorem nth_replicate : ∀ (n v i : Nat), i < n → nth (List.replicate n v) i = v
  | 0, _, _, h => by omega
  | _ + 1, _, 0, _ => rfl
  | n + 1, v, i + 1, h => by
      simpa [List.replicate, nth] using nth_replicate n v i (by omega)

/-! ### A body of words alone -/

/-- One turn of a body of words alone: the next words. -/
def wturn (μ : Nat) (cd : Call) (inner : Loops) (body : List Node) (next : List Nat) (size r : Nat) (σ : List Nat) :
    List Nat :=
  next.map (den μ cd inner (wloopEnv size σ r) body)

/-- `r` turns of it, counting down to zero. -/
def wturns (μ : Nat) (cd : Call) (inner : Loops) (body : List Node) (next : List Nat) (size : Nat) :
    Nat → List Nat → List Nat
  | 0, σ => σ
  | r + 1, σ => wturns μ cd inner body next size r (wturn μ cd inner body next size (r + 1) σ)

/-- What a body of words alone returns as a function of `args`. -/
def wapplied (μ : Nat) (cd : Call) (inner : Loops) (body : List Node) (next : List Nat) (args : List Nat) :
    List Nat :=
  next.map (den μ cd inner (wcallEnv args) body)

/-- A turn of a plain body goes on, to the next words. -/
theorem turn_plain (μ : Nat) (cd : Call) (inner : Loops) (body : List Node) (next : List Nat) (r : Nat) (σ : List Nat) :
    turn μ cd inner (.plain body next) r ⟨σ, []⟩ = .go ⟨wturn μ cd inner body next next.length r σ, []⟩ := by
  simp [turn, Body.plain, firstFailure, wturn, wloopEnv, den]

/-- A loop of a plain body never stops early and never fails. -/
theorem turns_plain (μ : Nat) (cd : Call) (inner : Loops) (body : List Node) (next : List Nat) :
    ∀ (r : Nat) (σ : List Nat),
      turns μ cd inner (.plain body next) r ⟨σ, []⟩ = .done ⟨wturns μ cd inner body next next.length r σ, []⟩
  | 0, _ => rfl
  | r + 1, σ => by simp [turns, wturns, turn_plain, turns_plain μ cd inner body next r]

/-- A function of a plain body always returns. -/
theorem applied_plain (μ : Nat) (cd : Call) (inner : Loops) (body : List Node) (next : List Nat) (args : List Nat) :
    applied μ cd inner (.plain body next) ⟨args, []⟩ = .done ⟨wapplied μ cd inner body next args, []⟩ := by
  simp [applied, Body.plain, firstFailure, wapplied, wcallEnv, den]

theorem bodyAt_lt : ∀ (bodies : List Body) (b : Nat) (B : Body), bodyAt bodies b = some B → b < bodies.length
  | [], _, _, h => by simp [bodyAt] at h
  | _ :: _, 0, _, _ => by simp
  | _ :: l, b + 1, B, h => by
      have := bodyAt_lt l b B (by simpa [bodyAt] using h)
      simp
      omega

/-- Among the loops of the first `n` bodies, a plain body `b` below `n` is
    turned with the loops of the bodies before it. -/
theorem loopsBelow_at (μ : Nat) (cd : Call) {bodies : List Body} {b : Nat} {nodes : List Node} {next : List Nat}
    (h : bodyAt bodies b = some (.plain nodes next)) :
    ∀ (n : Nat), b < n → ∀ (r : Nat) (σ : List Nat),
      (loopsBelow μ cd bodies n).wturned b r σ = wturns μ cd (loopsBelow μ cd bodies b) nodes next next.length r σ
  | 0, hb, _, _ => by omega
  | n + 1, hb, r, σ => by
      by_cases hn : b = n
      · subst hn
        simp [Loops.wturned, loopsBelow, h, turns_plain, Ended.words]
      · have := loopsBelow_at μ cd h n (by omega) r σ
        simpa [Loops.wturned, loopsBelow, hn] using this

/-- Among the first `n` bodies, a plain body `f` below `n` as a function is
    applied with the bodies before it. -/
theorem calledBelow_at (μ : Nat) (cd : Call) {bodies : List Body} {f : Nat} {nodes : List Node} {next : List Nat}
    (h : bodyAt bodies f = some (.plain nodes next)) :
    ∀ (n : Nat), f < n → ∀ (args : List Nat),
      (loopsBelow μ cd bodies n).wcalled f args = wapplied μ cd (loopsBelow μ cd bodies f) nodes next args
  | 0, hf, _ => by omega
  | n + 1, hf, args => by
      by_cases hn : f = n
      · subst hn
        simp [Loops.wcalled, loopsBelow, h, applied_plain, Ended.words]
      · have := calledBelow_at μ cd h n (by omega) args
        simpa [Loops.wcalled, loopsBelow, hn] using this

/-- A kernel's plain function `f`: its body applied, seeing the bodies before it. -/
theorem calledOf_at (μ : Nat) (cd : Call) {bodies : List Body} {f : Nat} {nodes : List Node} {next : List Nat}
    (h : bodyAt bodies f = some (.plain nodes next)) (args : List Nat) :
    (loopsOf μ cd bodies).wcalled f args = wapplied μ cd (loopsBelow μ cd bodies f) nodes next args :=
  calledBelow_at μ cd h bodies.length (bodyAt_lt bodies f _ h) args

/-- A kernel's loop of a plain body `b`: its turns, the body seeing the
    loops of the bodies before it. -/
theorem loopsOf_at (μ : Nat) (cd : Call) {bodies : List Body} {b : Nat} {nodes : List Node} {next : List Nat}
    (h : bodyAt bodies b = some (.plain nodes next)) (r : Nat) (σ : List Nat) :
    (loopsOf μ cd bodies).wturned b r σ = wturns μ cd (loopsBelow μ cd bodies b) nodes next next.length r σ :=
  loopsBelow_at μ cd h bodies.length (bodyAt_lt bodies b _ h) r σ

/-! ### A body of words that asks and stops

A loop's body may require nodes to be nonzero and name a node that says
the turn is the last (`Body.ends`). A turn of it fails with the bytes of
the first requirement whose node is zero (`wfails`); where none is, it
leaves the next words as a plain body does, and stops there where the
node is not zero. -/

/-- A body of words alone that asks these nodes to be nonzero, each with
    the bytes it fails with, and stops where node `stop` is not zero. -/
def Body.ends (nodes : List Node) (next : List Nat) (reqs : List (Nat × List Nat)) (stop : Option Nat) : Body :=
  ⟨nodes, next, [], upReqs reqs, stop⟩

/-- A plain body asks nothing and has no node that stops it. -/
theorem Body.plain_ends (nodes : List Node) (next : List Nat) : Body.plain nodes next = Body.ends nodes next [] none := rfl

/-- The bytes of the first of these requirements whose node is zero. -/
def wfails (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) : List (Nat × List Nat) → Option (List Nat)
  | [] => none
  | (x, d) :: reqs => if den μ cd L env g x = 0 then some d else wfails μ cd L env g reqs

theorem firstFailure_wfails (μ : Nat) (cd : Call) (L L' : Loops) (env : Env) (g g' : List Node) :
    ∀ (reqs : List (Nat × List Nat)),
      firstFailure L' g' (eval μ cd L env g).1 (eval μ cd L env g).2 (upReqs reqs) = wfails μ cd L env g reqs
  | [] => rfl
  | (x, d) :: reqs => by
      have ih := firstFailure_wfails μ cd L L' env g g' reqs
      simp only [upReqs, List.map] at ih ⊢
      by_cases hz : nth (eval μ cd L env g).1 x = 0 <;> simp [firstFailure, wfails, den, hz, ih]

/-- A turn of a body that asks and stops. -/
theorem turn_ends (μ : Nat) (cd : Call) (inner : Loops) (body : List Node) (next : List Nat)
    (reqs : List (Nat × List Nat)) (stop : Option Nat) (r : Nat) (σ : List Nat) :
    turn μ cd inner (.ends body next reqs stop) r ⟨σ, []⟩ =
      match wfails μ cd inner (wloopEnv next.length σ r) body reqs with
      | some d => .fail d
      | none =>
        match stop with
        | none => .go ⟨wturn μ cd inner body next next.length r σ, []⟩
        | some s =>
          if den μ cd inner (wloopEnv next.length σ r) body s = 0 then .go ⟨wturn μ cd inner body next next.length r σ, []⟩
          else .stop ⟨wturn μ cd inner body next next.length r σ, []⟩ := by
  simp only [turn, Body.ends, firstFailure_wfails, wloopEnv, wturn, den, List.map_nil]
  cases wfails μ cd inner (loopEnv next.length ⟨σ, []⟩ r) body reqs <;> rfl

/-- No turn left: the loop is done with the state it has. -/
theorem turns_zero (μ : Nat) (cd : Call) (inner : Loops) (B : Body) (σ : St) : turns μ cd inner B 0 σ = .done σ := rfl

theorem turns_go (μ : Nat) (cd : Call) (inner : Loops) (B : Body) (r : Nat) (σ σ' : St)
    (h : turn μ cd inner B (r + 1) σ = .go σ') : turns μ cd inner B (r + 1) σ = turns μ cd inner B r σ' := by
  simp only [turns, h]

theorem turns_stop (μ : Nat) (cd : Call) (inner : Loops) (B : Body) (r : Nat) (σ σ' : St)
    (h : turn μ cd inner B (r + 1) σ = .stop σ') : turns μ cd inner B (r + 1) σ = .done σ' := by
  simp only [turns, h]

theorem turns_fail (μ : Nat) (cd : Call) (inner : Loops) (B : Body) (r : Nat) (σ : St) (d : List Nat)
    (h : turn μ cd inner B (r + 1) σ = .fail d) : turns μ cd inner B (r + 1) σ = .failed d := by
  simp only [turns, h]

/-- Among the loops of the first `n` bodies, body `b` below `n` is turned
    with the loops of the bodies before it: any body. -/
theorem turnedBelow_at (μ : Nat) (cd : Call) {bodies : List Body} {b : Nat} {B : Body} (h : bodyAt bodies b = some B) :
    ∀ (n : Nat), b < n → ∀ (r : Nat) (σ : St),
      (loopsBelow μ cd bodies n).turned b r σ = turns μ cd (loopsBelow μ cd bodies b) B r σ
  | 0, hb, _, _ => absurd hb (Nat.not_lt_zero _)
  | n + 1, hb, r, σ => by
      by_cases hn : b = n
      · subst hn
        show (if b = b then _ else _) = _
        rw [ite_eq_left rfl, h]
      · have := turnedBelow_at μ cd h n (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hb) hn) r σ
        show (if b = n then _ else _) = _
        rw [ite_eq_right hn]
        exact this

theorem turnedOf_at (μ : Nat) (cd : Call) {bodies : List Body} {b : Nat} {B : Body} (h : bodyAt bodies b = some B)
    (r : Nat) (σ : St) : (loopsOf μ cd bodies).turned b r σ = turns μ cd (loopsBelow μ cd bodies b) B r σ :=
  turnedBelow_at μ cd h bodies.length (bodyAt_lt bodies b _ h) r σ

/-- A loop that ended is its words. -/
theorem wturned_done {L : Loops} {b r : Nat} {σ σ' : List Nat} {e : Ended} (h : L.turned b r ⟨σ, []⟩ = e)
    (he : e = .done ⟨σ', []⟩) : L.wturned b r σ = σ' := by
  rw [Loops.wturned, h, he]; rfl

/-- Whether the loop a node names failed, as its body's turns say. -/
theorem failure_loop (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {x b count : Nat} {init : List Nat}
    {out : Out} (h : nodeAt g x = some (.loop b count init [] out)) :
    (nodeAt g x).bind (failureAt L (eval μ cd L env g).1 (eval μ cd L env g).2) =
      (L.turned b (den μ cd L env g count) ⟨init.map (den μ cd L env g), []⟩).failure := by
  rw [h]; rfl

/-! ### Requirements that ask only that a node is not zero (`upReqs`) -/

theorem outcomeOf_nil (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (outs : List Nat) :
    outcomeOf μ cd L env g outs (upReqs []) = .returns (outs.map (den μ cd L env g)) := by
  simp [outcomeOf, upReqs, firstFailure]
  intro a _
  rfl

/-- The first of them decides, as in `Lang.lean`. -/
theorem outcomeOf_cons (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (outs : List Nat) (r : Nat)
    (d : List Nat) (reqs : List (Nat × List Nat)) :
    outcomeOf μ cd L env g outs (upReqs ((r, d) :: reqs)) =
      if den μ cd L env g r = 0 then .reverts d else outcomeOf μ cd L env g outs (upReqs reqs) := by
  by_cases hz : den μ cd L env g r = 0
  · have hz' : nth (eval μ cd L env g).1 r = 0 := hz
    simp [outcomeOf, upReqs, firstFailure, hz, hz']
  · have hz' : ¬ nth (eval μ cd L env g).1 r = 0 := hz
    simp [outcomeOf, upReqs, firstFailure, hz, hz']

/-- The same, whatever is asked after it. -/
theorem outcomeOf_nonzero (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (outs : List Nat) (r : Nat)
    (d : List Nat) (reqs : List Req) :
    outcomeOf μ cd L env g outs (.nonzero r d [] :: reqs) =
      if den μ cd L env g r = 0 then .reverts d else outcomeOf μ cd L env g outs reqs := by
  by_cases hz : den μ cd L env g r = 0
  · have hz' : nth (eval μ cd L env g).1 r = 0 := hz
    simp [outcomeOf, firstFailure, hz, hz']
  · have hz' : ¬ nth (eval μ cd L env g).1 r = 0 := hz
    simp [outcomeOf, firstFailure, hz, hz']

/-- A kernel that asks first that a loop did not fail reverts with what
    the loop failed with. -/
theorem outcomeOf_ran (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (outs : List Nat) (x : Nat)
    (reqs : List Req) {b count : Nat} {init : List Nat} {out : Out}
    (h : nodeAt g x = some (.loop b count init [] out)) :
    outcomeOf μ cd L env g outs (.ran x :: reqs) =
      match (L.turned b (den μ cd L env g count) ⟨init.map (den μ cd L env g), []⟩).failure with
      | some d => .reverts d
      | none => outcomeOf μ cd L env g outs reqs := by
  have hf := failure_loop μ cd L env g h
  simp only [outcomeOf, firstFailure, hf]
  cases (L.turned b (den μ cd L env g count) ⟨init.map (den μ cd L env g), []⟩).failure <;> rfl

/-- And one that asks it only where a node is not zero. -/
theorem outcomeOf_ranIf (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (outs : List Nat) (c x : Nat)
    (reqs : List Req) {b count : Nat} {init : List Nat} {out : Out}
    (h : nodeAt g x = some (.loop b count init [] out)) :
    outcomeOf μ cd L env g outs (.ranIf c x :: reqs) =
      if den μ cd L env g c = 0 then outcomeOf μ cd L env g outs reqs else
      match (L.turned b (den μ cd L env g count) ⟨init.map (den μ cd L env g), []⟩).failure with
      | some d => .reverts d
      | none => outcomeOf μ cd L env g outs reqs := by
  have hf := failure_loop μ cd L env g h
  by_cases hz : den μ cd L env g c = 0
  · have hz' : nth (eval μ cd L env g).1 c = 0 := hz
    simp only [outcomeOf, firstFailure, hz, hz', ite_true]
  · have hz' : ¬ nth (eval μ cd L env g).1 c = 0 := hz
    simp only [outcomeOf, firstFailure, hf, hz, hz', ite_false]
    cases (L.turned b (den μ cd L env g count) ⟨init.map (den μ cd L env g), []⟩).failure <;> rfl

/-! ### A trie that stands for a list of these nodes (`Trie.lean` has the same for `Lang.lean`'s) -/

/-- `t` is the node list `g`, which has `n` nodes. -/
def graphOk (g : List Node) (t : Trie Node) (n : Nat) : Bool :=
  t.holds g 0 && decide (g.length = n)

theorem holds_get {t : Trie Node} :
    ∀ (l : List Node) (i j : Nat) (nd : Node), t.holds l i = true → nodeAt l j = some nd → t.get (i + j) = some nd
  | [], _, _, _, _, h => by simp [nodeAt] at h
  | a :: l, i, 0, nd, hh, h => by
      have ha : a = nd := by simpa [nodeAt] using h
      subst ha
      simp only [Trie.holds, Bool.and_eq_true, decide_eq_true_eq] at hh
      simpa using hh.1
  | a :: l, i, j + 1, nd, hh, h => by
      have h' : nodeAt l j = some nd := by simpa [nodeAt] using h
      simp only [Trie.holds, Bool.and_eq_true] at hh
      have := holds_get l (i + 1) j nd hh.2 h'
      have e : i + 1 + j = i + (j + 1) := by omega
      rw [e] at this
      exact this

theorem nodeAt_lt : ∀ (l : List Node) (j : Nat), j < l.length → ∃ nd, nodeAt l j = some nd
  | [], _, h => by simp at h
  | a :: _, 0, _ => ⟨a, rfl⟩
  | _ :: l, j + 1, h => by
      have h' : j < l.length := by simpa using h
      obtain ⟨nd, hn⟩ := nodeAt_lt l j h'
      exact ⟨nd, by simpa [nodeAt] using hn⟩

/-- Reading a checked trie below its length gives the node at that position. -/
theorem graph_node {g : List Node} {t : Trie Node} {n r : Nat} {nd : Node}
    (h : graphOk g t n = true) (hr : r < n) (hg : t.get r = some nd) : nodeAt g r = some nd := by
  simp only [graphOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hh, hlen⟩ := h
  subst hlen
  obtain ⟨x, hx⟩ := nodeAt_lt g r hr
  have := holds_get g 0 r x hh hx
  rw [Nat.zero_add, hg] at this
  cases this
  exact hx

end Adder.Kernel
