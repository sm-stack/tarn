import Scheme.Keccak
import EthLib.Execution.Evm.Instructions.Keccak

namespace Bridge.KeccakEquiv
open EthLib.Cryptography.Hash.Keccak
open leanSphincs
open leanSphincs.Model (KeccakState)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def vector (s : State) : KeccakState :=
  #v[s.a0,s.a1,s.a2,s.a3,s.a4,s.a5,s.a6,s.a7,s.a8,s.a9,s.a10,s.a11,s.a12,
     s.a13,s.a14,s.a15,s.a16,s.a17,s.a18,s.a19,s.a20,s.a21,s.a22,s.a23,s.a24]

private theorem expand5 (f : Fin 5 → UInt64) :
    Vector.ofFn f = #v[f 0, f 1, f 2, f 3, f 4] := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  repeat' first | rfl | omega | rcases i with _ | i

theorem expand25 (f : Fin 25 → UInt64) :
    Vector.ofFn f = #v[f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15, f 16, f 17, f 18, f 19, f 20, f 21, f 22, f 23, f 24] := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  repeat' first | rfl | omega | rcases i with _ | i

theorem nonlinear (s : State) (i : Fin ROUNDS) :
    vector (iota i (chi s)) =
      (let b := vector s
       let a : KeccakState := Vector.ofFn fun j =>
         Keccak.lane b j ^^^ (~~~ Keccak.lane b (j.val - j.val % 5 + (j.val + 1) % 5) &&&
           Keccak.lane b (j.val - j.val % 5 + (j.val + 2) % 5))
       a.setIfInBounds 0 (Keccak.lane a 0 ^^^ RC[i])) := by
  simp only [expand25]
  rfl

private theorem theta_eq (s : State) :
    vector (theta s) =
    (let a := vector s
     let c : Vector UInt64 5 := Vector.ofFn fun x =>
       Keccak.lane a x ^^^ Keccak.lane a (x+5) ^^^ Keccak.lane a (x+10) ^^^
         Keccak.lane a (x+15) ^^^ Keccak.lane a (x+20)
     let cAt := fun x => c.toArray.getD x 0
     Vector.ofFn fun i =>
       Keccak.lane a i ^^^ cAt ((i.val+4)%5) ^^^ Keccak.rot (cAt ((i.val+1)%5)) 1) := by
  have assoc (x y z : UInt64) : x ^^^ y ^^^ Keccak.rot z 1 = x ^^^ (y ^^^ Keccak.rot z 1) := UInt64.xor_assoc ..
  simp only [expand5, expand25, assoc]
  rfl

private theorem rot_zero (x : UInt64) : rotl x 0 = x := by
  change x <<< 0 ||| (x >>> 0) = x
  simp

private theorem shuffle (s : State) :
    vector (pi (rho s)) =
    (List.range 25).foldl (fun b i =>
      b.setIfInBounds (Keccak.keccakPi i)
        (Keccak.rot (Keccak.lane (vector s) i) (Keccak.keccakRho.getD i 0)))
      (Vector.replicate 25 0) := by
  apply Vector.toList_inj.mp
  rw [show List.range 25 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] by rfl]
  simp only [pi, rho, rot_zero, List.foldl_cons, List.foldl_nil, Vector.toList_setIfInBounds,
    Vector.toList_replicate, Keccak.keccakPi, Nat.reduceDiv, Nat.reduceMod,
    Nat.reduceMul, Nat.reduceAdd]
  rw [show List.replicate 25 (0 : UInt64) = [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] by rfl]
  simp only [List.set]
  rfl

theorem round_eq (s : State) (i : Fin ROUNDS) :
    vector (round i s) = Keccak.round (vector s) RC[i] := by
  rw [EthLib.Cryptography.Hash.Keccak.round, nonlinear, shuffle, theta_eq]
  rfl

theorem permutation (s : State) : vector (keccakF s) = Keccak.keccakF1600 (vector s) := by
  rw [keccakF, keccakF.roundsFrom, dite_eq_left (by decide),
    keccakF.roundsFrom, dite_eq_left (by decide),
    keccakF.roundsFrom, dite_eq_left (by decide),
    keccakF.roundsFrom, dite_eq_right (by decide), dite_eq_right (by decide)]
  simp only [round_eq, Keccak.keccakF1600, Keccak.keccakRC, List.foldl_cons, List.foldl_nil]
  rfl

end Bridge.KeccakEquiv
