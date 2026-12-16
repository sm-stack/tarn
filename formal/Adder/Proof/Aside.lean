/-
MEMORY PUT ASIDE over a stretch of code: what a state remembers of memory
before the stretch is still there after it wherever the stretch does not
write.

A loop's states name the loop's own nodes, and of memory they keep the
literal words alone: a value stored before a loop and read after it, an
end of one chain waiting for the hash of all of them, is forgotten at the
loop's head. Here it is put aside while the loop is followed. The stretch
is proved for every set of machines that goes back a step that keeps
memory outside a region, so it writes in that region alone; after it, what
was remembered holds outside the region and nothing is known inside it
(`gone`, as after a call).

The rule is `asideOk` with `aside_in`, and `aside_to` where what is proved
is of any set that goes back a step. This file is its own module so that
only an artifact that puts memory aside imports it: a change here rebuilds
those and no other.

What it does not do: keep a value a turn of the loop computes for a later
turn, which is the loop's state; or keep what lies inside the region the
loop writes, which is forgotten whether or not a turn wrote over it.
-/
import Adder.Proof.Call

namespace Adder.Kernel

variable {μ : Nat}

/-- State `after` is `b` with, of memory, what `a` remembered where the
    region does not reach. -/
def asideOk (R : Region) (a b after : CState) : Bool :=
  decide (after = ⟨b.pc, b.tags, gone R ++ a.mem⟩)

/-- ASIDE, in a region that holds the stretch's. -/
theorem aside_in {cd : Call} {L : Loops} {env : Env} {g : List Node} {code : List Nat} {R R' : Region}
    {Q : Machine → Prop} (hQ : BackIn cd code R' Q) (hsub : ∀ k, inRegion R k → inRegion R' k)
    {a b after : CState} (h : asideOk R a b after = true) {m : Machine} (hm : StateOk μ cd L env g a m)
    (hin : ∀ (Q' : Machine → Prop), BackIn cd code R Q' → ∀ m0, StateOk μ cd L env g a m0 →
      (∀ m1, StateOk μ cd L env g b m1 → Q' m1) → Q' m0)
    (kont : ∀ m', StateOk μ cd L env g after m' → Q m') : Q m := by
  simp only [asideOk, decide_eq_true_eq] at h
  subst h
  refine hin (fun m' => Kept R m.mem m'.mem → Q m') ((hQ.sub hsub).kept m.mem) m hm (fun m1 hm1 hk => ?_)
    (Kept.refl R m.mem)
  obtain ⟨hpc1, hst1, _⟩ := hm1
  exact kont m1 ⟨hpc1, hst1, memOk_gone hk hm.2.2⟩

/-- ASIDE, where what is proved is of any set that goes back a step. -/
theorem aside_to {cd : Call} {L : Loops} {env : Env} {g : List Node} {code : List Nat} {R : Region}
    {Q : Machine → Prop} (hQ : Back cd code Q)
    {a b after : CState} (h : asideOk R a b after = true) {m : Machine} (hm : StateOk μ cd L env g a m)
    (hin : ∀ (Q' : Machine → Prop), BackIn cd code R Q' → ∀ m0, StateOk μ cd L env g a m0 →
      (∀ m1, StateOk μ cd L env g b m1 → Q' m1) → Q' m0)
    (kont : ∀ m', StateOk μ cd L env g after m' → Q m') : Q m :=
  aside_in (hQ.within R) (fun _ hk => hk) h hm hin kont

/-- A reverting arm has no continuation that observes the saved memory. -/
theorem aside_reaches {cd : Call} {L : Loops} {env : Env} {g : List Node} {code : List Nat} {R : Region}
    {out : Outcome} (hQ : Back cd code (fun m => Reaches cd code m out))
    {a b after : CState} (h : asideOk R a b after = true) {m : Machine} (hm : StateOk μ cd L env g a m)
    (hin : ∀ (Q' : Machine → Prop), BackIn cd code R Q' →
      (∀ m', Reaches cd code m' out → Q' m') → ∀ m0, StateOk μ cd L env g a m0 →
      (∀ m1, StateOk μ cd L env g b m1 → Q' m1) → Q' m0)
    (kont : ∀ m', StateOk μ cd L env g after m' → Reaches cd code m' out) : Reaches cd code m out := by
  simp only [asideOk, decide_eq_true_eq] at h
  subst h
  refine hin (fun m' => Kept R m.mem m'.mem → Reaches cd code m' out) ((hQ.within R).kept m.mem)
    (fun _ hr _ => hr) m hm (fun m1 hm1 hk => ?_) (Kept.refl R m.mem)
  exact kont m1 ⟨hm1.1, hm1.2.1, memOk_gone hk hm.2.2⟩

/-- info: 'Adder.Kernel.aside_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms aside_in

end Adder.Kernel
