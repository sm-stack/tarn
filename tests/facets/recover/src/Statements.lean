/- The router and the facet that asks ecrecover do what the source says. What
   ecrecover answers is a parameter of the model (`Tx.recover`). -/
import Main
import Bundled
import Tarn.Tx.Segments

open Tarn.Tx

set_option Elab.async false
set_option maxRecDepth 16000

/-- On calldata as a real call has it, if the facet's code is at its address. -/
theorem split (cd : TxCall) (pre : Own) (real : cd.Padded)
    (facet0 : cd.chain.codeAt Bundled.Facet0.address = Bundled.Facet0.runtime) :
    Tarn.EVM.RunsBundle cd pre Verified.code (Recover.dispatch cd pre) :=
  Bundled.bytecode cd pre real facet0

/-- info: 'split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms split
