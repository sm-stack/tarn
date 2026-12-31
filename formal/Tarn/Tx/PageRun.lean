/- Compose local page checks by induction on the fuel of the ordered
   program. A back edge consumes flat fuel. A transfer between accounts
   consumes a page instead and can use the already checked suffix. -/
import Tarn.Tx.PageWrites
import Tarn.Tx.Actions

namespace Tarn.Tx.PackedCall
open EVM (From frame)

/-- An absent height is for a shared failure block. Such a block cannot
    transfer to a new account without establishing the stack size. -/
structure Point where
  pc : Nat
  pos : Nat
  depth : Option Nat
  deriving DecidableEq

structure Image where
  original : TxCall
  code : List Nat
  page : List Nat
  header : Nat
  base : Nat

def At (a : Image) (x : Point) (n : Nat) : Prop :=
  ∀ {cd : TxCall} {owner own : Own} {st : List Nat} {mem : Nat → Nat} {out : Outcome}, Input a.original cd a.header →
    (a.header = 0 → cd = a.original) →
    (∀ h, x.depth = some h → st.length = h) →
    (∀ v ∈ st, v < W) → Within a.base mem →
    EVM.segment a.original a.code n (frame ⟨x.pc,st,mem⟩ owner []) =
      some (.done (EVM.ended owner out)) →
    From cd a.page (frame ⟨x.pos,st,mem⟩ own []) (EVM.ended own out)

def Valid (a : Image) (points : Point → Prop) (x : Point) : Prop :=
  ∀ n, (∀ y, points y → ∀ m, m < n → At a y m) → At a x n

theorem checkedPoints {a : Image} {points : Point → Prop}
    (each : ∀ x, points x → Valid a points x) :
    ∀ n x, points x → At a x n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hx
    exact each x hx n fun y hy m lt => ih m lt y hy

def Point.after (x : Point) (pc pos : Nat) (f : Nat → Nat) : Point :=
  ⟨pc,pos,x.depth.map f⟩

theorem Point.after_depth {x : Point} {n : Nat}
    (h : ∀ i, x.depth = some i → n = i) {pc pos : Nat} {f : Nat → Nat} :
    ∀ j, (x.after pc pos f).depth = some j → f n = j := by
  intro j eq
  obtain ⟨i,same,rfl⟩ := Option.map_eq_some_iff.mp eq
  rw [h i same]

theorem span {a : Image} {points : Point → Prop} {x : Point} {next dest : Nat} {ops : List Instr}
    (nonempty : ops ≠ [])
    (ok : straight a.code a.page x.pc x.pos next dest ops = true)
    (go : points (x.after next dest (fun n => ops.foldl height n))) :
    Valid a points x := by
  intro n ih cd owner own st mem out input same depth words within run
  cases n with
  | zero => contradiction
  | succ n =>
    apply straight_ok input.chain.symm ops ok run words
    intro st' len small run
    refine ih _ go _ (Nat.sub_lt (by omega) (List.length_pos_iff.mpr nonempty)) input same ?_ small within run
    rw [len]
    exact Point.after_depth depth

theorem store {a : Image} {points : Point → Prop} {x : Point} {next dest upper : Nat}
    (invalid : EVM.isDest a.code 0 = false)
    (ok : storeAt a.code a.page x.pc x.pos next dest a.base upper = true)
    (go : points (x.after next dest (· - 2))) :
    Valid a points x := by
  intro n ih cd owner own st mem out input same depth words within run
  cases n with
  | zero => contradiction
  | succ n =>
    apply storeAt_ok invalid ok run within
    intro mem' fits run
    refine ih _ go _ (by omega) input same ?_ (fun _ h => words _ (List.mem_of_mem_drop h)) fits run
    rw [List.length_drop]
    exact Point.after_depth depth

theorem copy {a : Image} {points : Point → Prop} {x : Point} {next dest upper amount : Nat}
    (invalid : EVM.isDest a.code 0 = false)
    (ok : copyAt a.code a.page x.pc x.pos next dest a.header a.base upper amount = true)
    (go : points (x.after next dest (· - 3))) :
    Valid a points x := by
  intro n ih cd owner own st mem out input same depth words within run
  cases n with
  | zero => contradiction
  | succ n =>
    apply copyAt_ok invalid ok run input words within
    intro mem' fits run
    refine ih _ go _ (by omega) input same ?_ (fun _ h => words _ (List.mem_of_mem_drop h)) fits run
    rw [List.length_drop]
    exact Point.after_depth depth

theorem transfer {a : Image} {points : Point → Prop} {x : Point} {addr entry h : Nat} {page : List Nat}
    (positive : 0 < a.base) (depth : x.depth = some h)
    (ok : crossing a.page page x.pos a.header a.base h addr entry = true)
    (pin : a.original.chain.codeAt addr = page)
    (fits : a.base + 32*h + a.original.size < W)
    (suffix : ∀ n, At {a with page,header := a.base + 32*h} ⟨x.pc,entry,some h⟩ n) :
    Valid a points x := by
  intro n _ cd owner own st mem out input _ len words within run
  have size := len h depth
  subst h
  apply within.cross input ok pin fits words
  intro child data
  exact suffix n data (by intro eq; dsimp at eq; exfalso; omega) (by simp) words within run

theorem root {cd : TxCall} {code page base} {source : View (List Nat)}
    (real : cd.Padded) (pre : Own)
    (verified : EVM.Runs cd pre code (source.toTx cd pre))
    (start : ∀ n, At ⟨cd,code,page,0,base⟩ ⟨0,0,some 0⟩ n) :
    EVM.Runs cd pre page (source.toTx cd pre) := by
  have step (out : Outcome) (r : EVM.Runs cd pre code (EVM.ended pre out)) :
      EVM.Runs cd pre page (EVM.ended pre out) := by
    have ex : ∃ n, EVM.segment cd code n (EVM.start pre) = some (.done (EVM.ended pre out)) := by
      cases out <;> exact r
    obtain ⟨n,run⟩ := ex
    exact start n (Input.root real) (fun _ => rfl) (by simp) (EVM.start_words pre) (Within.empty _) run
  unfold View.toTx at verified ⊢
  split at verified
  · exact step (.returns _) verified
  · exact step (.reverts _) verified

end Tarn.Tx.PackedCall
