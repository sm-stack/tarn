/- Immutable words: the last bytes of the account's own code, written by the
   constructor and read with CODECOPY. The definitions name the code the
   chain has at `self`. That it is the checked runtime with its words after
   it is a premise of the final theorem, as for satellites. -/
import Tarn.Tx.Schema
import Tarn.Tx.Image

namespace Tarn.Tx
open Lean Elab Command

/-- The last `n` words of the account's own code. -/
def ownData (n : Nat) (cd : TxCall) : List Nat :=
  let code := cd.chain.codeAt (cd.self % 2^160)
  code.drop (code.length - 32*n)

/-- Word `i` of the `n` immutable words. -/
def View.immutable (n i : Nat) : View U256 := fun cd _ =>
  .ok ⟨wordAt (ownData n cd) i,Kernel.loadWord_lt _ _⟩

def immutable (n i : Nat) : Tx U256 := (View.immutable n i).toTx

theorem View.immutable_eq (n i : Nat) : (View.immutable n i).toTx = Tx.immutable n i := rfl

theorem ownData_eq {n : Nat} {cd : TxCall} {code data : List Nat} (size : data.length = 32*n)
    (own : cd.chain.codeAt (cd.self % 2^160) = code ++ data) : ownData n cd = data := by
  unfold ownData
  rw [own]
  dsimp only
  rw [List.length_append,size,Nat.add_sub_cancel,List.drop_left]

/-- What a deployed runtime reads is what its constructor returned. -/
theorem immutable_word {n i : Nat} {cd : TxCall} {code ws : List Nat} (size : ws.length = n)
    (own : cd.chain.codeAt (cd.self % 2^160) = code ++ wordsBytes ws) (h : i < ws.length) :
    wordAt (ownData n cd) i = ws[i] % W := by
  rw [ownData_eq (by rw [wordsBytes_length,size]) own]
  have eq := wordAt_words [] ws i h
  rwa [List.append_nil] at eq

/-- `immutables! Config { owner : Address, cap : U256 }` gives a getter for
    each word and `Config.words`, the list a constructor returns. A getter
    of an Address keeps 160 bits and a Bool is true for the word 1. -/
elab "immutables! " ns:ident " {" fields:(ident " : " ident),+ "}" : command => do
  let pairs := fields.getElems
  let n := pairs.size
  let mut names := #[]
  let mut types := #[]
  let mut values := #[]
  for pair in pairs, i in [:n] do
    let ty ← match pair.raw[2].getId with
      | `Bool => pure "bool"
      | `Address => pure "address"
      | `U256 => pure "uint256"
      | _ => throwErrorAt pair "expected Address, Bool or U256"
    let x := mkIdent (.mkSimple s!"field{i}")
    names := names.push x
    types := types.push (← scalarType ty)
    values := values.push (← fieldWord ty x)
    let get := mkIdent (ns.getId ++ pair.raw[0].getId)
    elabCommand (← `(def $get : View $(← scalarType ty) :=
      View.immutable $(quote n) $(quote i) >>= fun w => pure $(← if ty == "uint256" then `(w) else fieldValue ty (← `(w.val)))))
    expose get
  let words := mkIdent (ns.getId ++ `words)
  elabCommand (← `(def $words $[($names : $types)]* : List Nat := [$values,*]))
  expose words

end Tarn.Tx
