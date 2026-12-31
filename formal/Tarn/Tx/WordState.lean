/- Change the representation of a loop state at its initial and back edges.
   The decoding need only be correct on values actually passed to the loop.
   In particular, there is no total embedding of Nat into a machine word. -/
import Tarn.Tx.Written
import Tarn.Surface.ByteSwap
import Tarn.Tx.FromPure

namespace Tarn.Tx.FromPure
open Surface Link
variable {σ τ : Type}

theorem loop_eq (get : τ → σ) (n : Nat) (a : σ) (b : τ)
    (turn : Nat → σ → (σ → Own → Run) → Entry)
    (body : Nat → τ → (τ → Own → Run) → Entry) (rest : σ → Entry)
    (init : get b = a)
    (step : ∀ i x k, turn i (get x) k = body i x (via get k)) :
    Link.loop n a turn rest = Link.loop n b body (fun x => rest (get x)) := by
  subst a
  funext cd
  unfold Link.loop
  suffices ∀ r x, loopFrom n turn rest cd r (get x) =
      loopFrom n body (fun y => rest (get y)) cd r x from this n b
  intro r
  induction r with
  | zero => intro x; rfl
  | succ r ih =>
    intro x
    rw [loopFrom,loopFrom,step]
    exact congrArg (fun k => body _ x k cd) (funext ih)

theorem filled_eq (get : τ → σ) (n : Nat) (a : σ) (b : τ)
    (turn : Nat → σ → (σ → Own → Run) → (σ → Own → Run) → Entry)
    (body : Nat → τ → (τ → Own → Run) → (τ → Own → Run) → Entry) (rest : σ → Entry)
    (init : get b = a)
    (step : ∀ i x k q, turn i (get x) k q = body i x (via get k) (via get q)) :
    filled n a turn rest = filled n b body (fun x => rest (get x)) := by
  funext cd
  exact congrFun (loop_eq get n a b
    (fun i x k => turn i x k (fun y => rest y cd))
    (fun i x k => body i x k (fun y => rest (get y) cd))
    rest init (fun i x k => step i x k _)) cd


/-- A fixed number of passes over the same state. Specializing the pass
    number removes invariant arithmetic from the inner loop. -/
def passes (n m : Nat) (f : Nat → Nat → σ → (σ → Own → Run) → Entry)
    (rest : σ → Entry) : Nat → σ → Entry
  | 0 => rest
  | r+1 => fun a => Link.loop m a (f (n - min (r+1) n)) (passes n m f rest r)

private theorem continueAt (m : Nat) (f : Nat → σ → (σ → Own → Run) → Entry)
    (p q : σ → Entry) (cd : TxCall) (same : ∀ a, p a cd = q a cd) :
    ∀ r a, loopFrom m f p cd r a = loopFrom m f q cd r a := by
  intro r
  induction r with
  | zero => exact same
  | succ r ih =>
    intro a
    rw [loopFrom, loopFrom, funext ih]

theorem splitPasses (n m : Nat) (a : σ)
    (f : Nat → Nat → σ → (σ → Own → Run) → Entry) (rest : σ → Entry) :
    Link.loop n a (fun i x k => Link.loop m x (f i) (fun y => leave k y)) rest =
      passes n m f rest n a := by
  funext cd
  suffices ∀ r a, loopFrom n (fun i x k => Link.loop m x (f i) (fun y => leave k y)) rest cd r a =
      passes n m f rest r a cd from this n a
  intro r
  induction r with
  | zero => intro a; rfl
  | succ r ih =>
    intro a
    rw [loopFrom,passes]
    exact continueAt m _ _ _ cd ih m a

theorem leave_eq (get : τ → σ) (k : σ → Own → Run) (a : σ) (b : τ)
    (same : get b = a) : leave k a = leave (via get k) b := by subst a; rfl

def values (xs : Array U256) := xs.map Word256.val

theorem replicated (n : Nat) (v : U256) :
    values (Array.replicate n v) = Array.replicate n v.val := Array.map_replicate

theorem set (a : Array U256) (xs : Array Nat) (i : Nat) (v : U256) (h : values a = xs) :
    values (a.set! i v) = xs.set! i v.val := by
  subst xs
  simp only [values,Array.set!_eq_setIfInBounds,Array.map_setIfInBounds]

theorem laneFits (a : Array Nat) (i j x : Nat) (h : i < a.size) :
    i < (a.set! j x).size := by rwa [Array.size_set!]

theorem readSet (a : Array Nat) (i x : Nat) (h : i < a.size) :
    StdDo.uncheckedRead (a.set! i x) i = x := by
  rw [StdDo.uncheckedRead,Array.set!_eq_setIfInBounds,getElem!_def,
    Array.getElem?_setIfInBounds_self_of_lt h]

theorem readOther (a : Array Nat) (i x j : Nat) (h : i ≠ j) :
    StdDo.uncheckedRead (a.set! i x) j = StdDo.uncheckedRead a j := by
  simp only [StdDo.uncheckedRead,Array.set!_eq_setIfInBounds,getElem!_def,
    Array.getElem?_setIfInBounds_ne h]

theorem get (a : Array U256) (i : Nat) :
    StdDo.uncheckedRead (values a) i = (a[i]!).val := by
  unfold values StdDo.uncheckedRead
  rw [getElem!_def,getElem!_def,Array.getElem?_map]
  cases a[i]? <;> rfl

theorem getValue (a : Array U256) (i : Nat) :
    (values a)[i]! = (a[i]!).val := get a i

theorem pair {α β : Type} (x a : α) (y b : β) (h : x = a) (g : y = b) :
    (x,y) = (a,b) := by rw [h,g]

theorem mod_lt (a b : Nat) (h : b < W) : wmod a b < W := by
  unfold wmod; split
  · decide
  · exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero (by assumption))) h

theorem mulmod_lt (a b c : Nat) (h : c < W) : wmulmod a b c < W := mod_lt _ _ h

theorem received_eq : action Surface.Pure.callValue = received := rfl

theorem byteAt (off : Nat) :
    action (Surface.Pure.byteAt off) = (Core.callWord off >>= fun x => pure (wbyte 0 x)) := by
  unfold Core.callWord
  rfl

theorem or_lt (a b : Nat) (ha : a < W) (hb : b < W) : wor a b < W := Nat.or_lt_two_pow ha hb
theorem and_lt (a b : Nat) (hb : b < W) : wand a b < W := Nat.and_lt_two_pow _ hb
theorem and_left_lt (a b : Nat) (ha : a < W) : wand a b < W := Nat.lt_of_le_of_lt Nat.and_le_left ha

theorem shr_lt (s a : Nat) (ha : a < W) : wshr s a < W := by
  unfold wshr
  split
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
  · decide

theorem byte_lt (s a : Nat) : wbyte s a < W := by
  unfold wbyte
  split
  · exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  · decide

theorem shl_lt (a b : Nat) : wshl a b < W := by
  unfold wshl; split
  · exact Nat.mod_lt _ (by decide)
  · decide

theorem store (a : Array U256) (i : Nat) (x : U256) (k : Array U256 → Entry) :
    k (a.set! i x) = (poke a i x >>= k) := rfl

theorem load (a : Array U256) (i : Nat) (k : U256 → Entry) :
    k a[i]! = (peek a i >>= k) := rfl

private theorem read_eq (a : Array Nat) (i : Nat) : StdDo.uncheckedRead a i = a.toList.getD i 0 := by
  rw [List.getD_eq_getElem?_getD,Array.getElem?_toList,StdDo.uncheckedRead,getElem!_def]
  cases a[i]? <;> rfl

theorem table_lt (a : Array Nat) (i : Nat)
    (small : a.toList.all (Nat.blt · W) = true) : StdDo.uncheckedRead a i < W := by
  have eq := read_eq a i
  have fits : a.toList.getD i 0 < W := by
    by_cases h : i < a.toList.length
    · rw [Kernel.getD_of_lt _ h]
      exact Nat.blt_eq.mp (List.all_eq_true.mp small _ (List.getElem_mem h))
    · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
      exact Nat.zero_lt_succ _
  exact eq.symm ▸ fits

def tableWord (xs : List Nat) (i : Nat) : Tx U256 := fun _ s => .pure (wordOf (xs.getD i 0)) s

theorem literal (a : Array Nat) (i : Nat)
    (small : a.toList.all (Nat.blt · W) = true) (k : U256 → Entry) :
    k ⟨StdDo.uncheckedRead a i, table_lt a i small⟩ = (tableWord a.toList i >>= k) := by
  have eq := read_eq a i
  change k _ = k (wordOf (a.toList.getD i 0))
  apply congrArg k
  apply (Word256.eqVal _ _).mpr
  exact (Nat.mod_eq_of_lt (table_lt a i small)).symm.trans (congrArg (· % W) eq)

private theorem selected (c : Nat) (x y : U256) : choose c x.val y.val < W := by
  unfold choose
  split
  · exact y.bound
  · exact x.bound

/-- A dynamic index need not have a static bound. The remainder gives
    a safe address and the comparison selects the default on a miss. -/
theorem guardedLoad (a : Array U256) (i : Nat) (k : U256 → Entry) :
    k a[i]! = (peek a (wmod i a.size) >>= fun x =>
      k ⟨choose (wlt i a.size) x.val 0,selected _ x 0⟩) := by
  change k _ = k ⟨choose (wlt i a.size) (a[wmod i a.size]!).val 0,_⟩
  apply congrArg k
  apply (Word256.eqVal _ _).mpr
  show _ = choose _ _ _
  by_cases h : i < a.size
  · simp only [wmod,ite_eq_right (by omega : a.size ≠ 0),Nat.mod_eq_of_lt h,
      wlt,ite_eq_left h,choose,ite_eq_right (by decide : (1 : Nat) ≠ 0)]
  · rw [getElem!_def,getElem?_neg a i h]
    simp only [wlt,ite_eq_right h,choose,ite_true]
    rfl

/-- Restoring the old cell implements a missing write without exposing
    any memory outside the table. Both operands are already evaluated
    by the source write. Use arithmetic so a hash feeding the new word
    does not become a conditional effect. -/
theorem guardedStore (a : Array U256) (i : Nat) (x : U256) (k : Array U256 → Entry) :
    k (a.set! i x) = (peek a (wmod i a.size) >>= fun old =>
      poke a (wmod i a.size) ⟨wadd (wmul (wlt i a.size) x.val)
        (wmul (wiszero (wlt i a.size)) old.val),Nat.mod_lt _ (by decide)⟩ >>= k) := by
  let old := a[wmod i a.size]!
  let y : U256 := ⟨wadd (wmul (wlt i a.size) x.val)
        (wmul (wiszero (wlt i a.size)) old.val),Nat.mod_lt _ (by decide)⟩
  change k _ = k (a.set! (wmod i a.size) y)
  by_cases h : i < a.size
  · have eq : y = x := (Word256.eqVal _ _).mpr (by
      simp [y,wadd,wmul,wiszero,wlt,h,Nat.mod_eq_of_lt x.bound])
    rw [eq,wmod,ite_eq_right (by omega : a.size ≠ 0),Nat.mod_eq_of_lt h]
  · have eq : y = old := (Word256.eqVal _ _).mpr (by
      simp [y,wadd,wmul,wiszero,wlt,h,Nat.mod_eq_of_lt old.bound])
    rw [eq]
    simp only [old,Array.set!_eq_setIfInBounds,Array.setIfInBounds,dite_eq_right h]
    split
    · rename_i valid
      rw [getElem!_pos a _ valid,Array.set_getElem_self valid]
    · rfl

/-- For a read with no inferred bound, append the specified zero default
    and clamp the index to that last entry. -/
theorem guardedLiteral (a : Array Nat) (i n : Nat) (len : a.toList.length = n)
    (small : a.toList.all (Nat.blt · W) = true) (k : U256 → Entry) :
    k ⟨StdDo.uncheckedRead a i, table_lt a i small⟩ =
      (tableWord (a.toList ++ [0]) (choose (wlt i n) i n) >>= k) := by
  refine (literal a i small k).trans ?_
  subst n
  change k (wordOf _) = k (wordOf _)
  by_cases h : i < a.toList.length
  · simp only [wlt,ite_eq_left h,choose,ite_eq_right (by decide : (1 : Nat) ≠ 0),
      List.getD_eq_getElem?_getD,List.getElem?_append_left h]
  · simp only [wlt,ite_eq_right h,choose,ite_true,List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (Nat.le_of_not_lt h),List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self]
    rfl

theorem argument_eq {α : Type} (off : Nat) (k : Nat → Tx α) :
    (Core.callWord off >>= k) = (argument off >>= fun w => k w.val) := by
  unfold Core.callWord
  rfl

theorem packed {α : Type} [KeccakPart α] (v : α) :
    action (Surface.keccak v) = (Core.hashPacked (KeccakPart.parts v) >>= fun h =>
      pure (Word256.ofNat h : Bytes32)) := by
  funext cd s
  unfold Core.hashPacked
  change RunWith.pure (α := Bytes32) ⟨Surface.digest cd.toCall v,_⟩ s = RunWith.pure (Word256.ofNat (Surface.digest cd.toCall v)) s
  apply congrArg (fun x : Bytes32 => RunWith.pure x s)
  apply (Word256.eqVal _ _).mpr
  exact (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))).symm

theorem slice (off len : Nat) (small : len < 2^64) :
    action (Pure.keccakBytes off len) = (copied off len >>= fun bs =>
      (hashBytes bs).toTx >>= fun h => pure (Word256.ofNat h : Bytes32)) := by
  funext cd s
  unfold copied Core.req
  rw [decide_eq_true small]
  let data := bytesAt cd.data off len
  change RunWith.pure (α := Bytes32) ⟨cd.chain.hash (data.map (· % 256)) % W,_⟩ s =
    RunWith.pure (Word256.ofNat (cd.chain.hash data % W)) s
  have same : data.map (· % 256) = data := by
    calc
      _ = data.map id := List.map_congr_left fun x h => Nat.mod_eq_of_lt (Kernel.bytesAt_lt cd.data _ _ _ h)
      _ = data := List.map_id data
  apply congrArg (fun x : Bytes32 => RunWith.pure x s)
  apply (Word256.eqVal _ _).mpr
  change cd.chain.hash (data.map (· % 256)) % W = cd.chain.hash data % W % W
  rw [same,Nat.mod_mod]

theorem shifted (base shift : Nat) (w : U256) (room : base + (W - 1) / 2^shift < 2^64) :
    wadd base (wshr shift w.val) < 2^64 := by
  refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_le_of_lt (Nat.add_le_add_left ?_ _) room)
  unfold wshr
  split
  · exact Nat.div_le_div_right (Nat.le_sub_one_of_lt w.bound)
  · exact Nat.zero_le _

private theorem onTurns (p q : Nat → σ → Tx (ForInStep σ)) (m : Nat) (x : σ)
    (same : ∀ r, 0 < r → r ≤ m → ∀ a, p r a = q r a) : turns p m x = turns q m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [turns,turns,same _ (by omega) (by omega)]
    congr 1
    funext t
    cases t with
    | done => rfl
    | yield y => exact ih y (fun r h l => same r h (by omega))

/-- For a unit stride, saturate the count when the lower endpoint is
    already past the stop. Every executed index is below the stop. -/
theorem offsetRange (a n : Nat) (pos : 0 < 1) (init : σ) (f : Nat → σ → Tx (ForInStep σ))
    (small : n < W) :
    forIn (m := Tx) (Std.Legacy.Range.mk a n 1 pos) init f =
    forIn (m := Tx) (Std.Legacy.Range.mk 0 (wmul (wlt a n) (wsub n a)) 1 pos) init
      (fun i => f (wadd i a)) := by
  change n < 2^256 at small
  have count : wmul (wlt a n) (wsub n a) = n - a := by
    unfold wmul wlt wsub
    split
    · rw [Nat.one_mul, Nat.mod_mod, Nat.add_sub_assoc (by omega : a ≤ n),
        Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le n a) small)]
    · rw [Nat.zero_mul, Nat.zero_mod, Nat.sub_eq_zero_of_le (by omega)]
  rw [count]
  have startSize : Std.Legacy.Range.size ⟨a,n,1,pos⟩ = n - a := by simp [Std.Legacy.Range.size]
  have zero : Std.Legacy.Range.size ⟨0,n-a,1,pos⟩ = n - a := by simp [Std.Legacy.Range.size]
  change Core.forLoop (Std.Legacy.Range.size ⟨a,n,1,pos⟩) init (fun i x =>
    f (a + i * 1) x >>= fun | .done b => pure (.brk b) | .yield b => pure (.cont b)) =
    Core.forLoop (Std.Legacy.Range.size ⟨0,n-a,1,pos⟩) init (fun i x =>
    f (wadd (0 + i * 1) a) x >>= fun | .done b => pure (.brk b) | .yield b => pure (.cont b))
  rw [startSize,zero]
  unfold Core.forLoop
  simp only [Nat.mul_one,Nat.zero_add]
  apply onTurns
  intro r hr le x
  rw [show wadd (n - a - min r (n-a)) a = a + (n - a - min r (n-a)) from
    (Nat.mod_eq_of_lt (by omega : n - a - min r (n-a) + a < 2^256)).trans (Nat.add_comm _ _)]

theorem reverse32_lt (x : Nat) : Surface.ByteSwap.reverse32 x < W := by
  unfold Surface.ByteSwap.reverse32
  exact or_lt _ _ (shl_lt _ _) (and_lt _ _ (by decide))

theorem reverse64_lt (x : Nat) : Surface.ByteSwap.reverse64 x < W := by
  unfold Surface.ByteSwap.reverse64
  exact or_lt _ _ (shl_lt _ _) (and_lt _ _ (by decide))

theorem reverse128_lt (x : Nat) : Surface.ByteSwap.reverse128 x < W := by
  unfold Surface.ByteSwap.reverse128
  exact or_lt _ _ (shl_lt _ _) (and_lt _ _ (by decide))

theorem reverse_lt (x : Nat) : Surface.ByteSwap.reverse256 x < W := by
  unfold Surface.ByteSwap.reverse256
  dsimp only
  exact or_lt _ _ (shl_lt _ _) (shr_lt _ _ (or_lt _ _ (shl_lt _ _) (and_lt _ _ (by decide))))

theorem eq_nat (x y : Nat) : (decide (x = y)).toNat = weq x y := by
  by_cases h : x = y <;> simp [weq,h]

theorem le_nat (x y : Nat) : (decide (x ≤ y)).toNat = wiszero (wlt y x) := by
  by_cases h : x ≤ y
  · simp [h,wiszero,wlt,Nat.not_lt_of_le h]
  · simp [h,wiszero,wlt,Nat.lt_of_not_ge h]

theorem lt_nat (x y : Nat) : (decide (x < y)).toNat = wlt x y := by
  by_cases h : x < y <;> simp [wlt,h]

theorem ne_nat (x y : Nat) : (!decide (x = y)).toNat = wiszero (weq x y) := by
  by_cases h : x = y <;> simp [weq,wiszero,h]

theorem little32 (off : Nat) :
    action (ByteSwap.le32 off) =
      (Core.callWord off >>= fun x =>
        pure (ByteSwap.reverse32 (wshr 224 x))) := by
  unfold Core.callWord
  rfl

theorem little64 (off : Nat) :
    action (ByteSwap.le64 off) =
      (Core.callWord off >>= fun x =>
        pure (ByteSwap.reverse64 (wshr 192 x))) := by
  unfold Core.callWord
  rfl

theorem little128 (off : Nat) :
    action (ByteSwap.le128 off) =
      (Core.callWord off >>= fun x =>
        pure (ByteSwap.reverse128 (wshr 128 x))) := by
  unfold Core.callWord
  rfl

theorem maskedLength (x mask : Nat) (small : mask < 2^64) : wand x mask < 2^64 :=
  Nat.and_lt_two_pow _ small

theorem maskedLengthLeft (mask x : Nat) (small : mask < 2^64) : wand mask x < 2^64 :=
  Nat.lt_of_le_of_lt Nat.and_le_left small

theorem load32 (off : Nat) :
    action (Surface.readU32 off) = (Core.callWord off >>= fun x => pure (wshr 224 x)) := by
  unfold Core.callWord
  rfl

theorem load16 (off : Nat) :
    action (Surface.readU16 off) = (Core.callWord off >>= fun x => pure (wshr 240 x)) := by
  unfold Core.callWord
  rfl

/-- The copy length is bounded before it enters the buffer checker. -/
theorem prefixed (x off len : Nat) (small : len < 2^64) :
    action (Pure.keccakPrefixSlice x ⟨off,len⟩) =
      (copied off len >>= fun bs => (hashBytes (bytesOf 32 x ++ bs)).toTx >>= fun h =>
        pure (Word256.ofNat h : U256).val) := by
  funext cd s
  unfold copied Core.req
  rw [decide_eq_true small]
  let data := wordBytes x ++ bytesAt cd.data off len
  have same : data.map (· % 256) = data := by
    calc
      _ = data.map id := List.map_congr_left fun b h => Nat.mod_eq_of_lt (by
        rcases List.mem_append.mp h with hb | hb
        · rw [Kernel.wordBytes_eq] at hb
          exact Kernel.bytesOf_lt _ _ _ hb
        · exact Kernel.bytesAt_lt cd.data _ _ _ hb)
      _ = data := List.map_id data
  change RunWith.pure (cd.chain.hash (data.map (· % 256)) % W) s =
    RunWith.pure (cd.chain.hash (bytesOf 32 x ++ bytesAt cd.data off len) % W % W) s
  rw [same,Nat.mod_mod,← Kernel.wordBytes_eq]

/-- Materialize a fixed window in source order, including zeroes out of bounds. -/
def window (xs : Array Nat) (start off width i : Nat) : Nat → List (Nat × Nat × Nat)
  | 0 => []
  | n+1 => (StdDo.uncheckedRead xs (wadd start i),off,width) :: window xs start off width (i+1) n

theorem prefixRange (ps : List (Nat × Nat × Nat)) (xs : Array Nat) (start n off width : Nat) :
    action (Pure.keccakPrefixRange ps xs start n off width) =
    Core.hashPacked (ps ++ window xs start off width 0 n) := by
  have same : ∀ i, window xs start off width i n =
      (Read.tabulate (fun j => xs[wadd start j]!) i n).toArray.toList.map (fun x => (x,off,width)) := by
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro i
      simp only [window,Read.tabulate,List.map_cons]
      rw [ih,List.toList_toArray]
      rfl
  rw [same]
  unfold Core.hashPacked
  rfl


/-- The byte buffer backs hashes longer than the scalar scratch area. -/
def packedBytes (ps : List (Nat × Nat × Nat)) := cutBytes (ps.map Prod.fst) (ps.map Prod.snd)

theorem bytePart (x off n : Nat) (ps : List (Nat × Nat × Nat)) (bs : List Nat)
    (fit : off + n ≤ 32) (more : packedBytes ps = bs) :
    packedBytes ((x,off,n) :: ps) = bytesOf n (wshr (8*(32-off-n)) x) ++ bs := by
  rw [← more]
  change ((wordBytes x).drop off).take n ++ _ = _ ++ _
  apply congrArg (· ++ packedBytes ps)
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,wordBytes,List.length_map,List.length_range,
      Kernel.bytesOf_length]
    omega
  · intro i hi _
    simp only [List.length_take,List.length_drop,wordBytes,List.length_map,List.length_range] at hi
    simp only [List.getElem_take,List.getElem_drop,wordBytes,List.getElem_map,List.getElem_range,
      bytesOf,List.getElem_reverse]
    rw [Kernel.bytesRev_getElem,Kernel.bytesRev_length,wshr,ite_eq_left (by omega),
      Nat.div_div_eq_div_mul,Nat.pow_mul,show 2^8 = (256 : Nat) by decide,← Nat.pow_add]
    rw [show 32-off-n+(n-1-i) = 31-(off+i) by omega]

theorem wide (ps : List (Nat × Nat × Nat)) (bs : List Nat) (h : packedBytes ps = bs) :
    digestWord ps = ((hashBytes bs).toTx >>= fun x => pure (Word256.ofNat x : U256)) := by
  subst bs
  funext cd s
  change RunWith.pure (α := U256) ⟨cd.chain.hash (packedBytes ps) % W,_⟩ s =
    RunWith.pure (Word256.ofNat (cd.chain.hash (packedBytes ps) % W)) s
  apply congrArg (fun x : U256 => RunWith.pure x s)
  apply (Word256.eqVal _ _).mpr
  exact (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))).symm

/-- A prefix hash consumes at most the live cells of the array. -/
def arrayDigest (xs : Array Nat) (n : Nat) : Tx U256 := fun cd s =>
  .pure ⟨Tarn.keccakBytes cd.toCall (arrBytes xs 0 n 32), Nat.mod_lt _ (by decide)⟩ s

theorem digestArray (xs : Array Nat) (n : Nat) :
    action (Pure.keccakArray xs 0 n 32) = (arrayDigest xs n >>= fun w => pure w.val) := rfl

private theorem takeWords (xs : Array U256) (n : Nat) (rest : PUnit × List Nat → Entry)
    (bound : n ≤ xs.size) :
    Link.loop n (PUnit.unit,[]) (fun i a k =>
      peek xs i >>= fun x => leave k (a.1,a.2 ++ [x.val])) rest =
    rest (PUnit.unit, (cells xs).take n) := by
  funext cd
  let turn := fun i (a : PUnit × List Nat) k =>
    peek xs i >>= fun x => leave k (a.1,a.2 ++ [x.val])
  suffices ∀ r, r ≤ n → loopFrom n turn rest cd r (PUnit.unit,(cells xs).take (n-r)) =
      rest (PUnit.unit,(cells xs).take n) cd by
    have eq := this n (Nat.le_refl _)
    rw [Nat.sub_self,List.take_zero] at eq
    exact eq
  intro r
  induction r with
  | zero => intro; rw [Nat.sub_zero,loopFrom]
  | succ r ih =>
    intro h
    have hi : n-(r+1) < xs.size := by omega
    have hx : n-(r+1) < (cells xs).length := by simpa [cells] using hi
    have eq : (cells xs).take (n-r) =
        (cells xs).take (n-(r+1)) ++ [xs[n-(r+1)]!.val] := by
      rw [show n-r = n-(r+1)+1 by omega,List.take_succ_eq_append_getElem hx,getElem!_pos xs _ hi]
      simp only [cells,List.getElem_map,Array.getElem_toList]
    rw [loopFrom,Nat.min_eq_left h,← ih (by omega),eq]
    rfl

theorem arrayLoop (xs : Array U256) (n : Nat) (k : U256 → Entry) :
    (arrayDigest (values xs) n >>= k) =
    Link.loop (choose (wlt n xs.size) n xs.size) (PUnit.unit,[]) (fun i a next =>
      peek xs i >>= fun x => leave next (a.1,a.2 ++ [x.val])) (fun a =>
      (hashBytes (wordsBytes a.2)).toTx >>= fun h => k ⟨wand h (2^256-1),and_lt _ _ (by decide)⟩) := by
  generalize hn : choose (wlt n xs.size) n xs.size = m
  have lim : m = min n xs.size := by
    rw [← hn]
    unfold choose wlt
    split <;> simp <;> omega
  rw [takeWords _ _ _ (by omega)]
  have eq : (cells xs).take m = (values xs).toList.take n := by
    simp only [values,Array.toList_map,cells]
    by_cases h : n ≤ xs.size
    · rw [lim,Nat.min_eq_left h]
    · rw [List.take_of_length_le (by simp; omega),List.take_of_length_le (by simp; omega)]
  have same : ((arrBytes (values xs) 0 n 32).map (· % 256)) = wordsBytes ((cells xs).take m) := by
    rw [eq,← Kernel.flatMap_wordBytes]
    simp only [arrBytes,List.drop_zero]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro b hb
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hb
    change b ∈ wordBytes x at hx
    rw [Kernel.wordBytes_eq] at hx
    exact Nat.mod_eq_of_lt (Kernel.bytesOf_lt _ _ _ hx)
  funext cd s
  change k ⟨cd.chain.hash _ % W,_⟩ cd s = k ⟨wand (cd.chain.hash _ % W) (2^256-1),_⟩ cd s
  have word (x : Nat) : (⟨wand x (2^256-1),and_lt _ _ (by decide)⟩ : U256) = wordOf x :=
    (Word256.eqVal _ _).mpr (Tarn.and_low 256 x)
  rw [word]
  congr 1
  apply (Word256.eqVal _ _).mpr
  change cd.chain.hash _ % W = cd.chain.hash _ % W % W
  rw [same,Nat.mod_mod]

end Tarn.Tx.FromPure
