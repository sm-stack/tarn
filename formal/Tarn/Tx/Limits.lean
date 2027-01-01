/- Cost and splitting constants shared by the checker and scheduling tools. -/
namespace Tarn.Tx.DAG.Obligation

def portion := 80
def stretch := 512
def factStretch := 192
def visited := 1024
def bufferVisits := 384
def bufferSteps := 16
def bin := 192
def pageBin := 32
def turnBin := 512
def turnWeight (index size : Nat) := 1 + index + size / 512
def wideTurn := 192
def sourceLoops := 32
def lookups := 1024
def armThreshold := 8192
def stagedNodes := 8 * lookups
def wideBuffer := 4 * lookups
def armChunk := 512
def sourceThreshold := 65536
def sourcePasses := 5
def instructions := 90

def splitScalar (width other depth : Nat) : Bool :=
  (width > 1024 && depth < 8) ||
    (width > 96 && width ≤ 1024 && other > 4096 && depth < 80)

inductive Kind where
  | basic | graph | words | facts | nodes | block | path | buffer | page

def Kind.weight (kind : Kind) (n : Nat) : Nat :=
  match kind with
  | .basic => 1
  | .graph => 1 + n / 64
  | .words => 1 + n / 48
  | .facts => 1 + n / 16
  | .page => max 1 n
  | .nodes => 1 + n / 128
  | .block => 1 + n / 30
  -- A path retains the live buffer stack and its shared jump spans.
  -- Bound the number of such reductions in a sibling independently
  -- of how few instructions remain before the next call.
  | .path => 4
  | .buffer => 2

end Tarn.Tx.DAG.Obligation
