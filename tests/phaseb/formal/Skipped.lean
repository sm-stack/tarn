/- An entry whose arms meet again goes through the certificate of `tarn build`
   as `fuse` leaves it, and the trace says so. The check greps for the line. -/
import Fixtures
import Tarn.Tx.Generate
open Tarn.Tx.DAG

def main : IO Unit := emitEntry "Diamond2" "Diamond2" (entry (diamonds 2))
