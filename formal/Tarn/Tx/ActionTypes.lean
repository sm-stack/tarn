/- Tells `tarn_do` and the reader which types are those of an action: `Tx`,
   `View` and `Query`. It defines nothing, and no statement reads it. -/
import Lean.Elab.Command
import Tarn.Surface.Helpers
import Tarn.Tx.Query

namespace Tarn.Tx
open Lean Surface

run_cmd modifyEnv fun env => [``Tx,``View,``Query].foldl Forward.actionTypes.addEntry env

end Tarn.Tx
