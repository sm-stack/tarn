import Adder.Surface.Expr
import Adder.Proof.Rewrite

/-! Folding a constant tag into a multiplier for high-byte hash inputs.
    The index is shared with its bit tests. A marker at bit 128 vanishes
    on left shifts of at least 128, and produces the tag on multiplication.
    The other cross product must lie entirely in discarded bytes.

    The two forms below are generated together. The reference form
    substitutes earlier bindings. Its equality to the original function
    is checked by the ordinary kernel link, independently of this pass. -/
namespace Adder.PrefixMul

structure Index where
  base : Nat
  mask : Nat
  input : E

def Index.word (p : Index) (fast : Bool) : E :=
  .op2 .or (.num (if fast then 2^128 ||| p.base else p.base))
    (.op2 .and p.input (.num p.mask))

def index : E → Option Index
  | .op2 .or (.num c) (.op2 .and x (.num m)) =>
    if c < 2^32 ∧ m < 2^32 then some ⟨c,m,x⟩ else none
  | _ => none

def tagged (p : Index) (s t : Nat) (fast : Bool) : E :=
  if fast then .op2 .mul (p.word true) (.num (2^s + t / 2^128))
  else .op2 .or (.num t) (.op2 .shl (.num s) (p.word false))

def atIndex (env : Trie E) (i : Nat) : Option Index := (env.get i).bind index

def field (env : Trie E) (fast : Bool) (e : E) : E :=
  match e with
  | .op2 .and (.var i) (.num m) =>
    match atIndex env i with
    | some p => if m < 2^128 then .op2 .and (p.word fast) (.num m) else e
    | none => e
  | .op2 .shl (.num s) (.var i) =>
    match atIndex env i with
    | some p => if 128 ≤ s then .op2 .shl (.num s) (p.word fast) else e
    | none => e
  | _ => e

def part (env : Trie E) (fast : Bool) (w : E) (cut : Nat × Nat) : E :=
  match w with
  | .var j =>
    match env.get j with
    | some (.op2 .or (.num t) (.op2 .shl (.num s) (.var i))) =>
      match atIndex env i with
      | some p =>
        if 160 ≤ s ∧ s ≤ 192 ∧ t < 2^256 ∧ t % 2^224 = 0 ∧ cut.1 + cut.2 ≤ 12 then
          tagged p s t fast
        else w
      | _ => w
    | _ => w
  | _ => field env fast w

def parts (env : Trie E) (fast : Bool) : E → List (Nat × Nat) → E
  | .more a b, cut :: cuts => .more (part env fast a cut) (parts env fast b cuts)
  | a, _ => a

def rewrite (env : Trie E) (fast : Bool) (e : E) : E :=
  match e with
  | .hashOf ps cuts => .hashOf (parts env fast ps cuts) cuts
  | _ => field env fast e

def run (fast : Bool) : Prog → Trie E → Nat → Prog
  | .let_ a b, env, d =>
    .let_ (rewrite env fast a) (run fast b (env.put (d+1) d a) (d+1))
  | p, _, _ => p

private theorem discard (x s : Nat) (hs : 128 ≤ s) :
    (2^128+x)*2^s % 2^256 = x * 2^s % 2^256 := by
  have h : 2^128 * 2^s = 2^256 * 2^(s-128) := by
    rw [← Nat.pow_add, ← Nat.pow_add, show 128+s = 256+(s-128) by omega]
  rw [Nat.add_mul,h,Nat.add_comm, Nat.add_mul_mod_self_left]

private theorem product (x t s : Nat) (hx : x < 2^32) (hs : 160 ≤ s) (he : s ≤ 192)
    (ht : t < 2^256) (hz : t % 2^224 = 0) :
    wmul (2^128 + x) (2^s + t / 2^128) / 2^160 =
      wor t (wshl s x) / 2^160 := by
  have hx' : x*2^s < 2^224 := Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right hx (Nat.pow_pos (by decide)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he) : 2^32 * 2^s ≤ 2^32 * 2^192)
  have ht' : t % 2^128 = 0 := by omega
  have t1 := Nat.mod_add_div t (2^128)
  have t2 := Nat.mod_add_div t (2^224)
  have et : 2^128 * (t / 2^128) = t := by omega
  have et' : 2^224 * (t / 2^224) = t := by omega
  have htag := Nat.two_pow_add_eq_or_of_lt hx' (t / 2^224)
  rw [et'] at htag
  change _ = Nat.lor t (x * 2^s) at htag
  have hsmall : x * (t / 2^128) < 2^160 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left x (by omega : t / 2^128 ≤ 2^128))
      (Nat.mul_lt_mul_of_pos_right hx (by decide))
  have hm : x * (t / 2^128) < 2^s :=
    Nat.lt_of_lt_of_le hsmall (Nat.pow_le_pow_right (by decide) hs)
  have gap : (x+1)*2^s ≤ 2^224 :=
    Nat.le_trans (Nat.mul_le_mul_right _ hx)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he) : 2^32 * 2^s ≤ 2^32 * 2^192)
  rw [Nat.succ_mul] at gap
  have hdiv : 2^160 ∣ t + x * 2^s :=
    Nat.dvd_add (Nat.dvd_of_mod_eq_zero (by omega))
      (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow _ hs) _)
  unfold wmul wor wshl
  rw [ite_eq_left (by omega), Nat.mod_eq_of_lt (by omega : x * 2^s < 2^256), ← htag,
      Nat.mul_add, Nat.add_mod, discard x s (by omega), ← Nat.add_mod,
      Nat.add_mul, et, show x*2^s + (t+x*(t/2^128)) = x*(t/2^128)+(t+x*2^s) by omega,
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨z,hz'⟩ := hdiv
  rw [hz',Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hsmall,
      Nat.zero_add,Nat.mul_div_cancel_left _ (by decide)]


variable {env : Trie E} {p : Index} {i : Nat} (μ : Nat) (cd : Call) (ctx : Trie Nat) (r : Nat)

private theorem index_den (h : atIndex env i = some p) :
    (p.word false).den μ cd ctx r < 2^32 ∧
    (p.word true).den μ cd ctx r = 2^128 + (p.word false).den μ cd ctx r := by
  unfold atIndex at h
  cases hget : env.get i <;> simp only [hget, Option.bind] at h
  · contradiction
  unfold index at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i c x m hb
  cases h
  simp only [Index.word, Bool.false_eq_true, ↓reduceIte, E.den, bin]
  have b := Nat.or_lt_two_pow hb.1 (Nat.and_lt_two_pow (x.den μ cd ctx r) hb.2)
  constructor
  · exact b
  change (2^128 ||| c) ||| (x.den μ cd ctx r &&& m) = 2^128 + (c ||| (x.den μ cd ctx r &&& m))
  rw [Nat.or_assoc]
  have a := Nat.two_pow_add_eq_or_of_lt (Nat.lt_trans b (by decide : 2^32 < 2^128)) 1
  rw [Nat.mul_one] at a
  exact a.symm

private theorem field_den (e : E) :
    (field env true e).den μ cd ctx r = (field env false e).den μ cd ctx r := by
  unfold field
  split <;> try rfl
  · split <;> try rfl
    rename_i p hp
    split <;> try rfl
    rename_i hm
    simp only [E.den, bin, (index_den μ cd ctx r hp).2]
    have a := Nat.two_pow_add_eq_or_of_lt
      (Nat.lt_trans (index_den μ cd ctx r hp).1 (by decide : 2^32 < 2^128)) 1
    rw [Nat.mul_one] at a
    rw [a]
    apply Nat.eq_of_testBit_eq
    intro j
    change Nat.testBit ((_ ||| _) &&& _) j = Nat.testBit (_ &&& _) j
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hj : 128 = j
    · subst j; simp [Nat.testBit_lt_two_pow hm]
    · simp [hj]
  · split <;> try rfl
    rename_i p hp
    split <;> try rfl
    rename_i hs
    simp only [E.den, bin, (index_den μ cd ctx r hp).2, wshl, discard _ _ hs] <;> rfl


private theorem top {x y k : Nat} (h : x / 2^160 = y / 2^160) (hk : k ≤ 12) :
    (wordBytes x).take k = (wordBytes y).take k := by
  unfold wordBytes
  rw [← List.map_take, ← List.map_take, List.take_range]
  apply List.map_congr_left
  intro j hj
  have := List.mem_range.mp hj
  have e : 256^(31-j) = 2^160 * 256^(11-j) := by
    rw [show 31-j = 20 + (11-j) by omega, Nat.pow_add]
  rw [e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

/-- The same identity for a checked graph edge, independent of syntax. -/
theorem prefixBytes (x b m t s off len : Nat)
    (h : b < 2^32 ∧ m < 2^32 ∧ 160 ≤ s ∧ s ≤ 192 ∧ t < 2^256 ∧
      t % 2^224 = 0 ∧ off + len ≤ 12) :
    ((wordBytes (wmul ((2^128 ||| b) ||| (x &&& m)) (2^s + t / 2^128))).drop off).take len =
    ((wordBytes (wor t (wshl s (b ||| (x &&& m))))).drop off).take len := by
  obtain ⟨hb,hm,hs,he,ht,hz,hc⟩ := h
  have small := Nat.or_lt_two_pow hb (Nat.and_lt_two_pow x hm)
  have mark := Nat.two_pow_add_eq_or_of_lt (Nat.lt_trans small (by decide : 2^32 < 2^128)) 1
  rw [Nat.mul_one] at mark
  rw [List.take_drop, List.take_drop, Nat.or_assoc, ← mark, top (product _ _ _ small hs he ht hz) hc]

private theorem part_den (w : E) (cut : Nat × Nat) :
    ((wordBytes ((part env true w cut).den μ cd ctx r)).drop cut.1).take cut.2 =
    ((wordBytes ((part env false w cut).den μ cd ctx r)).drop cut.1).take cut.2 := by
  rw [List.take_drop, List.take_drop]
  unfold part
  split
  · split <;> try rfl
    split <;> try rfl
    rename_i p hp
    split <;> try rfl
    rename_i h
    obtain ⟨hs, he, ht, hz, hc⟩ := h
    rw [top _ hc]
    simp only [tagged, ite_true, Bool.false_eq_true, ite_false, E.den, bin,
      (index_den μ cd ctx r hp).2]
    exact product _ _ _ (index_den μ cd ctx r hp).1 hs he ht hz
  · rw [field_den]

private theorem parts_den (e : E) (cuts : List (Nat × Nat)) :
    cutBytes ((parts env true e cuts).dens μ cd ctx r) cuts =
    cutBytes ((parts env false e cuts).dens μ cd ctx r) cuts := by
  induction cuts generalizing e with
  | nil => cases e <;> rfl
  | cons c cs ih =>
    cases e <;> try rfl
    simp only [parts, E.dens, cutBytes, part_den, ih]

private theorem rewrite_den (e : E) :
    (rewrite env true e).den μ cd ctx r = (rewrite env false e).den μ cd ctx r := by
  unfold rewrite
  split
  · simp only [E.den, Call.hashParts, parts_den]
  · exact field_den _ _ _ _ _

theorem run_den (ctx : Trie Nat) (pr : Prog) (env : Trie E) (d : Nat) (f : Fns) :
    (run true pr env d).den μ cd f ctx d r = (run false pr env d).den μ cd f ctx d r := by
  cases pr <;> try rfl
  rw [run, run, Prog.den, Prog.den, rewrite_den]
  exact run_den _ _ _ _ _

/-- Visit every shared scalar body, with fresh bindings at each entry.
    As for a single body, link the reference expansion to the input. -/
def frames (fast : Bool) : Prog → Prog
  | .fn i k body rest => .fn i k (run fast body .nil k) (frames fast rest)
  | p => p

theorem frames_out (p : Prog) (f : Fns) :
    (frames true p).out μ cd f ctx 0 r = (frames false p).out μ cd f ctx 0 r := by
  cases p <;> try rfl
  rename_i i k body rest
  rw [frames, frames, Prog.out, Prog.out]
  have eq : (fun xs => (run true body .nil k).den μ cd f (puts .nil 0 xs) k 0) =
      (fun xs => (run false body .nil k).den μ cd f (puts .nil 0 xs) k 0) :=
    funext fun _ => run_den _ _ _ _ _ _ _ _
  rw [eq]
  exact frames_out _ _

end Adder.PrefixMul

namespace Adder.Kernel.Simplify
variable {μ i : Nat} {cd : Call} {L L' : Loops} {ir : List Node} {t : Cert}

def prefixOk (d : Ctx) (x y : Nat) (cut : Nat × Nat) : Bool :=
  if x = y then true else
  match get d x, get d y with
  | some (.op .or [tag,sh]), some (.op .mul [arg,k]) =>
    match get d sh, get d arg with
    | some (.op .shl [s,idx]), some (.op .or [mark,masked]) =>
      match get d idx, get d masked with
      | some (.op .or [base,z]), some (.op .and [_v,mask]) =>
        match lit d tag, lit d s, lit d base, lit d mask with
        | some t, some r, some b, some m =>
          decide (z = masked ∧ lit d mark = some (2^128 ||| b) ∧ lit d k = some (2^r + t / 2^128) ∧
            b < 2^32 ∧ m < 2^32 ∧ 160 ≤ r ∧ r ≤ 192 ∧ t < 2^256 ∧ t % 2^224 = 0 ∧ cut.1 + cut.2 ≤ 12)
        | _,_,_,_ => false
      | _,_ => false
    | _,_ => false
  | _,_ => false

theorem prefixOk_sound {d : Ctx} {v : Nat → Nat} (h : Values d none v) {x y off len}
    (e : prefixOk d x y (off,len) = true) :
    ((wordBytes (v y)).drop off).take len = ((wordBytes (v x)).drop off).take len := by
  unfold prefixOk at e
  split at e
  · subst y; rfl
  split at e <;> try contradiction
  rename_i tag sh arg k hx hy
  split at e <;> try contradiction
  rename_i s idx mark masked hsh harg
  split at e <;> try contradiction
  rename_i base z w mask hi hm
  split at e <;> try contradiction
  rename_i t r b m ht hr hb hmask
  obtain ⟨rfl,hmark,hk,ok⟩ := of_decide_eq_true e
  simp only [h.op hx,h.op hy,h.op hsh,h.op harg,h.op hi,h.op hm,List.map,
    h.litEq ht,h.litEq hr,h.litEq hb,h.litEq hmask,h.litEq hmark,h.litEq hk]
  exact Adder.PrefixMul.prefixBytes (v w) b m t r off len ok

def prefixes (d : Ctx) : List Nat → List Nat → List (Nat × Nat) → Bool
  | [], [], [] => true
  | x::xs, y::ys, cut::cs => prefixOk d x y cut && prefixes d xs ys cs
  | _,_,_ => false

theorem prefixes_sound {d : Ctx} {v : Nat → Nat} (h : Values d none v) (xs ys cs)
    (e : prefixes d xs ys cs = true) : cutBytes (ys.map v) cs = cutBytes (xs.map v) cs := by
  induction xs generalizing ys cs with
  | nil => cases ys <;> cases cs <;> first | rfl | cases e
  | cons x xs ih =>
    cases ys <;> cases cs <;> try cases e
    rename_i y ys cut cs
    obtain ⟨off,len⟩ := cut
    simp only [prefixes,Bool.and_eq_true] at e
    simp only [List.map,cutBytes,prefixOk_sound h e.1,ih _ _ e.2]

theorem prefixSite {xs ys cs} (hd : CtxOk ir t.dst)
    (hx : renamed t i = some (.hash xs cs)) (hy : get t.dst (t.atN i) = some (.hash ys cs))
    (ok : prefixes t.dst xs ys cs = true) :
    Span μ cd L L' ir t i (i+1) := by
  apply site hx
  intro env
  rw [expose hd hy]
  have h : Values t.dst none (den μ cd L' env ir) := values hd (by simp [Bound])
  have he := prefixes_sound h _ _ _ ok
  unfold den at he
  simp only [result,evalNode,failureAt,Call.hashParts,he]
end Adder.Kernel.Simplify
