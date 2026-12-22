/- The name that Tx theorems are stated with. The machine is Tarn/Machine. -/
import Tarn.Machine

namespace Tarn.Tx

/-- Called as `cd` with its account in state `pre`, the code behaves as the
    tree says. -/
abbrev Runs (cd : TxCall) (pre : Own) (code : List Nat) (r : Run) : Prop := EVM.Runs cd pre code r

end Tarn.Tx
