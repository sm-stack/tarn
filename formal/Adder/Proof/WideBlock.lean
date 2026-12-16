import Adder.Proof.MemoryCall
import Adder.Proof.PrecompileBound

namespace Adder.Kernel.PureCall
open Rom

/-- Load higher lanes in reverse order, leaving the pointer above the flag.
    Only restore the flag between loads, when the next DUP2 needs it. -/
def loads : List Nat → List Instr
  | [] => [.swap 1]
  | k::ks => (if ks.isEmpty then [] else loads ks ++ [.swap 1]) ++
      [.dup 2,.push (32*k),.add,.mload,.swap 2]

theorem loads_block (cd : Call) (code : List Nat) (d ok : Nat) (s : List Nat)
    (m : Nat → Nat) (ks : List Nat) (hd : d+256 < W) (hk : ∀ k ∈ ks, k < 8) :
    Block cd code (loads ks) (ok::d::s) m
      (d::ok::(ks.map (fun k => loadWord m (d+32*k)) ++ s)) m := by
  induction ks with
  | nil => exact .cons (fun _ _ => rfl) .nil
  | cons k ks ih =>
    have room : d + 32*k < W := by have := hk k (by simp); omega
    let t := ks.map (fun j => loadWord m (d+32*j)) ++ s
    have prev : Block cd code (if ks.isEmpty then [] else loads ks ++ [.swap 1])
        (ok::d::s) m (ok::d::t) m := by
      have read := ih (fun j hj => hk j (by simp [hj]))
      cases ks with
      | nil => exact .nil
      | cons _ _ => exact read.append (.cons (fun _ _ => rfl) .nil)
    refine prev.append ?_
    exact .cons (t := d::ok::d::t) (n := m) (fun _ _ => rfl) <|
      .cons (t := (32*k)::d::ok::d::t) (n := m) (fun _ _ => rfl) <|
      .cons (t := (d+32*k)::ok::d::t) (n := m) (fun _ _ => by
        simp only [execI,Nat.add_comm (32*k) d,Nat.mod_eq_of_lt room]) <|
      .cons (t := loadWord m (d+32*k)::ok::d::t) (n := m) (fun _ _ => rfl) <|
      .cons (fun _ _ => rfl) .nil

/-- Consume the pointer directly for lane zero, or discard it for sparse outputs. -/
def results : List Nat → List Instr
  | 0::ks => loads ks ++ [.mload,.swap 1]
  | ks => loads ks ++ [.pop]

theorem results_block (cd : Call) (code : List Nat) (d ok : Nat) (s : List Nat)
    (m : Nat → Nat) (ks : List Nat) (hd : d+256 < W) (hk : ∀ k ∈ ks, k < 8) :
    Block cd code (results ks) (ok::d::s) m
      (ok::(ks.map (fun k => loadWord m (d+32*k)) ++ s)) m := by
  unfold results
  split
  · rename_i rest
    let t := rest.map (fun j => loadWord m (d+32*j)) ++ s
    refine (loads_block cd code d ok s m rest hd (fun j hj => hk j (by simp [hj]))).append ?_
    exact .cons (t := loadWord m d::ok::t) (n := m) (fun _ _ => rfl) <|
      .cons (fun _ _ => rfl) .nil
  · exact (loads_block cd code d ok s m ks hd hk).append (.cons (fun _ _ => rfl) .nil)

def wide (addr n : Nat) (ks : List Nat) : List Instr :=
  [.push n,.push 0,.not,.dup 3,.codecopy,
   .push n,.dup 2,.swap 4,.swap 1,.swap 3,
   .push addr,.push 0,.not,.staticcall] ++ results ks

def zeros (code : List Nat) (d n : Nat) (m : Nat → Nat) := copyCode code (W-1) d n m

theorem zeros_out (code d n m) : Same d (d+n) m (zeros code d n m) := by
  intro i hi
  exact ite_eq_right (by omega)

theorem wide_block (cd : Call) (code : List Nat) (p : Precompile) (addr d o n len : Nat)
    (ks s : List Nat) (mem : Nat → Nat) (input : List Nat)
    (hp : Precompile.ofAddr addr = some p) (hc : code.length < W)
    (hd : d+256 < W) (hl : len ≤ 256) (hk : ∀ k ∈ ks, 32*k+32 ≤ len)
    (hi : bytesAt (zeros code d len mem) o n = input) :
    ∃ m, Same d (d+len) mem m ∧ Block cd code (wide addr len ks) (d::o::n::s) mem
      (projectCall true (precompileWord cd p input)::
       (ks.map (fun k => projectCall false (preAt cd p input (k+1))) ++ s)) m := by
  let z := zeros code d len mem
  have clean : ∀ i, i < len → z (d+i) = 0 := by
    intro i h
    simp only [z,zeros,copyCode,ite_eq_left (by constructor <;> omega : d ≤ d+i ∧ d+i < d+len)]
    rw [getD_of_ge code (by omega)]
  have norm : input.map (· % 256) = input := by
    rw [← hi]
    simpa using List.map_congr_left (l := bytesAt z o n) (f := (· % 256)) (g := id)
      (fun b hb => Nat.mod_eq_of_lt (bytesAt_lt _ _ _ b hb))
  have call : cd.chain.precompile p (bytesAt z o n) = precompileBytes cd p input := by
    rw [hi,precompileBytes,norm]
  let out := precompileBytes cd p input
  let m := match out with
    | some bs => copyBytes bs d (min len bs.length) z
    | none => z
  have value : ∀ k ∈ ks, loadWord m (d+32*k) = projectCall false (preAt cd p input (k+1)) := by
    intro k memk
    have bound := hk k memk
    rw [preAt]
    change loadWord m _ = projectCall false (out.map _)
    unfold m
    cases out with
    | none =>
      change loadWord z _ = 0
      exact loadWord_zero (fun i h => by rw [Nat.add_assoc,clean _ (by omega)])
    | some bs =>
      change loadWord _ _ = loadWord (fun i => bs.getD i 0) (32*k)
      unfold loadWord
      apply congrArg (fun xs => beNat xs 0)
      apply bytesAt_congr
      intro i h
      rw [Nat.add_assoc]
      simp only [copyBytes,Nat.add_sub_cancel_left]
      cases Nat.lt_or_ge (32*k+i) bs.length with
      | inl lt => rw [ite_eq_left (by constructor <;> omega)]; simp
      | inr ge => rw [ite_eq_right (by omega),clean _ (by omega),getD_of_ge bs ge]
  refine ⟨m, ?_, ?_⟩
  · intro i hi'
    have hz : z i = mem i := zeros_out _ _ _ _ _ hi'
    unfold m
    cases out with
    | none => exact hz
    | some bs => simp only [copyBytes,ite_eq_right (by omega : ¬(d ≤ i ∧ i < d + min (min len bs.length) bs.length)),hz]
  let ok := projectCall true (precompileWord cd p input)
  rw [← List.map_congr_left value]
  have read := results_block cd code d ok s m ks hd (fun k h => by have := hk k h; omega)
  exact .cons (t := len::d::o::n::s) (n := mem) (fun _ _ => rfl) <|
    .cons (t := 0::len::d::o::n::s) (n := mem) (fun _ _ => rfl) <|
    .cons (t := (W-1)::len::d::o::n::s) (n := mem) (fun _ _ => rfl) <|
    .cons (t := d::(W-1)::len::d::o::n::s) (n := mem) (fun _ _ => rfl) <|
    .cons (t := d::o::n::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := len::d::o::n::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := d::len::d::o::n::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := n::len::d::o::d::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := len::n::d::o::d::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := o::n::d::len::d::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := addr::o::n::d::len::d::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := 0::addr::o::n::d::len::d::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := (W-1)::addr::o::n::d::len::d::s) (n := z) (fun _ _ => rfl) <|
    .cons (t := ok::d::s) (n := m) (fun _ _ => by
      simp only [execI,ne_eq,not_true_eq_false,ite_false,
        ite_eq_right (Nat.not_le.mpr (precompile_addr_lt hp)),hp,call,ok,m,out,precompileWord]
      cases precompileBytes cd p input <;> rfl) <|
    read

end Adder.Kernel.PureCall
