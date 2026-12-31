import Tarn.Prelude
import Tarn.Precompiles
import Tarn.Tx.Constructor
import Tarn.Tx.StdInline

namespace Tarn.Surface
export Tarn.Tx (View Tx)
end Tarn.Surface

namespace Tarn
export Tx.External (dispatch)
end Tarn
