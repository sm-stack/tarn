-- SPDX-License-Identifier: GPL-2.0-or-later
/- What is proved of the generated code. The pool is over the limit of a deployed
   code, so `tarn build` writes a router and two facets, and the kernel checks
   here that together they do what Main.lean says. Spec.lean carries its
   claims to those codes. That the source is the pool of Uniswap is not proved:
   ../README.md says what is compared. -/
import Main
-- An editor marks the next two as missing until the first `tarn build`.
import Bundled
import Creation
import Tarn.Tx.Segments
import Tarn.Tx.Constructor

open Tarn.Tx
open Tarn.EVM (RunsBundle)

set_option Elab.async false
set_option maxRecDepth 16000

-- Fails if the storage layout is not the one that is locked.
theorem layoutLocked : Pool.layout = include_str "../storage.lock.json" := rfl

/-- What a call finds: the code of the router and then the seven immutable words
    at the account that runs, and the code of each facet at its address. The
    constructor reverts where a facet is missing. -/
structure Deployed (cd : TxCall) (words : List Nat) : Prop where
  size : words.length = 32 * 7
  padded : cd.Padded
  router : cd.chain.codeAt (cd.self % 2^160) = Verified.code ++ words
  facet0 : cd.chain.codeAt Bundled.Facet0.address = Bundled.Facet0.runtime
  facet1 : cd.chain.codeAt Bundled.Facet1.address = Bundled.Facet1.runtime

/-- The router and its facets do what `dispatch` of Main.lean says, for every
    call, any state and any answers of the tokens and callbacks. -/
theorem split {cd : TxCall} {words : List Nat} (d : Deployed cd words) (s : Own) :
    RunsBundle cd s (Verified.code ++ words) (dispatch cd s) :=
  Bundled.bytecode words d.size cd s d.padded d.router d.facet0 d.facet1

/-- No two of the premises are about one address with two codes. -/
theorem apart : Bundled.Facet0.address ≠ Bundled.Facet1.address := by decide +kernel

/-- info: 'split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms split

-- The constructor, which looks for the facets, for the runtime above and any
-- arguments after it.
namespace Created
tx_deploys Bundled.create Verified.code code witness cuts

/-- info: 'Created.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Created.bytecode
end Created
