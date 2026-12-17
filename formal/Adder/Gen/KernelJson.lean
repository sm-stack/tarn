/- Data interchange between the project reader and the untrusted generator.
   Keep the instances out of the kernel language and the checker. -/
import Adder.Kernel
import Lean.Data.Json
import Lean.Elab.Deriving.FromToJson

open Lean
namespace Adder
deriving instance ToJson, FromJson for Op, Precompile
namespace Kernel
deriving instance ToJson, FromJson for Part, Out, Node, Req, Body, Compiled
end Kernel
end Adder
