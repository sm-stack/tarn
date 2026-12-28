/- What the build proves of a contract whose code is over the limit: the
   router and its facets together do what the source says. -/
import Main
import Bundled
import Creation
import Tarn.Tx.Segments
import Tarn.Tx.Constructor

open Tarn.Tx

set_option Elab.async false
set_option maxRecDepth 16000

/-! The build writes the codes, the addresses and the proofs. What they have to
prove is written here by hand, so a premise more or another conclusion in a
generated module does not pass. -/

/-- On calldata as a real call has it, the router and its facets do what
    `Facets.dispatch` says, if the account that runs has the router's code and
    then the two immutable words, and each facet's code is at its address. -/
theorem split (data : List Nat) (size : data.length = 32 * 2) (cd : TxCall) (pre : Own)
    (real : cd.Padded)
    (router : cd.chain.codeAt (cd.self % 2^160) = Verified.code ++ data)
    (facet0 : cd.chain.codeAt Bundled.Facet0.address = Bundled.Facet0.runtime)
    (facet1 : cd.chain.codeAt Bundled.Facet1.address = Bundled.Facet1.runtime) :
    Tarn.EVM.RunsBundle cd pre (Verified.code ++ data) (Facets.dispatch cd pre) :=
  Bundled.bytecode data size cd pre real router facet0 facet1

/-- No two of the premises are about one address with two codes. -/
theorem apart : Bundled.Facet0.address ≠ Bundled.Facet1.address := by decide +kernel

/-- info: 'split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms split

namespace Created
tx_deploys Bundled.create Verified.code code witness cuts
end Created

/-- The constructor of the source, whose body begins with a test of each facet:
    a call of an account without code would succeed and do nothing. -/
theorem looks (image args : List Nat) : Bundled.create image args =
    Constructor.unpaid (Constructor.addr args 0 fun owner => Constructor.word args 1 fun cap =>
      (codeHash Bundled.Facet0.address >>= fun h => Tarn.Core.req (decide (h = 0x5d38994bb2ea1218173985cac8a12e5c7d69a051afb6a57f3fb366b5268fb45c)) [] >>= fun _ =>
        codeHash Bundled.Facet1.address >>= fun h => Tarn.Core.req (decide (h = 0xeedf51a0b781dc291b6ced8567ba7d605dcbaa4d102952912fecf12d5f93bfa8)) [] >>= fun _ =>
          Facets.construct owner cap) >>= deploy image) := by
  unfold Bundled.create Bundled.construct Bundled.Facet0.address Bundled.Facet1.address
  rfl

/-- The creation code with the words `args` after it does what that says, which
    deploys the router where every facet is there. -/
theorem deploys (args : List Nat) (cd : TxCall) (pre : Own) :
    Tarn.EVM.Runs cd pre (Created.code ++ (Verified.code ++ args)) (Bundled.create Verified.code args cd pre) :=
  Created.bytecode args cd pre

/-- info: 'deploys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms deploys
