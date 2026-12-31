/- The router and the facet together do what the source says. -/
import Main
import Bundled
import Tarn.Tx.Segments

open Tarn.Tx

set_option Elab.async false
set_option maxRecDepth 16000

/-- On calldata as a real call has it, if the account that runs has the router's
    code and then the immutable word, and the facet's code is at its address. -/
theorem split (data : List Nat) (size : data.length = 32 * 1) (cd : TxCall) (pre : Own)
    (real : cd.Padded)
    (router : cd.chain.codeAt (cd.self % 2^160) = Verified.code ++ data)
    (facet0 : cd.chain.codeAt Bundled.Facet0.address = Bundled.Facet0.runtime) :
    Tarn.EVM.RunsBundle cd pre (Verified.code ++ data) (Refill.dispatch cd pre) :=
  Bundled.bytecode data size cd pre real router facet0

/-- info: 'split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms split
