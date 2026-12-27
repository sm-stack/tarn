/- Vectors of fixed length in storage: a ring of packed structs, as the oracle
   of Uniswap V3 keeps its observations, an array of words and one of
   addresses, and a field behind them. An index past the end reverts with
   Panic(0x32). The sums of the oracle are left out: `observe` stores what it
   is given. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

struct! Observation {
  blockTimestamp : U32,
  tickCumulative : I56,
  secondsPerLiquidityCumulativeX128 : U160,
  initialized : Bool
}

struct! Checkpoint { since : U64, votes : U192, total : U256 }

storage! Ring {
  index : U16,
  cardinality : U16,
  observations : Vector Observation 65535,
  weights : Vector U256 8,
  guardians : Vector Address 5,
  checkpoints : Vector Checkpoint 4,
  last : U128
}

event! Observed (indexed index : U16) (blockTimestamp : U32)

/-- The next place of the ring gets a new observation. -/
@[external "observe(uint32,int56,uint160)(uint16)"]
def observe (time : U256) (tick : I56) (seconds : U256) : Tx U256 := do
  let size ← Ring.cardinality.get
  let next ← (← (← Ring.index.get) + (1 : U256)) % size
  let place ← Ring.observations.at next
  Observation.blockTimestamp.setAt place time
  Observation.tickCumulative.setAt place tick
  Observation.secondsPerLiquidityCumulativeX128.setAt place seconds
  Observation.initialized.setAt place true
  Ring.index.set next
  Observed.emit next time
  return next

/-- As `Oracle.grow`: the first write of a slot is paid for here. -/
@[external "grow(uint16)"]
def grow (size : U256) : Tx Unit := do
  let old ← Ring.cardinality.get
  if old < size then
    for i in [0:(← size - old).val] do
      Ring.observations.blockTimestamp.set (Word256.ofNat (wadd old.val i)) 1
    Ring.cardinality.set size

@[external "observations(uint256)(uint32,int56,uint160,bool)"]
def observations (i : U256) : View (List Nat) := do
  let place ← Ring.observations.at i
  let time ← Observation.blockTimestamp.getAt place
  let tick ← Observation.tickCumulative.getAt place
  let seconds ← Observation.secondsPerLiquidityCumulativeX128.getAt place
  let initialized ← Observation.initialized.getAt place
  return [time.val,tick.val,seconds.val,boolWord initialized]

@[external]
def weights (i : U256) : View U256 := Ring.weights.get i

/-- Moves weight from one place to another. -/
@[external "shift(uint256,uint256,uint256)"]
def shift (source target amount : U256) : Tx Unit := do
  Ring.weights.set source (← (← Ring.weights.get source) - amount)
  Ring.weights.set target (← (← Ring.weights.get target) + amount)

@[external "fill(uint256[])(uint256)"]
def fill (values : CallArray U256) : Tx U256 := do
  let mut total : U256 := 0
  for i in [0:values.len] do
    let value ← values.item i
    total ← total + value
    Ring.weights.set (Word256.ofNat i) value
  return total

@[external "guardians(uint256)(address)"]
def guardians (i : U256) : View Address := Ring.guardians.get i

@[external "appoint(uint256,address)"]
def appoint (i : U256) (who : Address) : Tx Unit := Ring.guardians.set i who

/-- Writes the second slot of a struct and one half of the first. -/
@[external "vote(uint256,uint192)"]
def vote (i votes : U256) : Tx Unit := do
  let old ← Ring.checkpoints.votes.get i
  Ring.checkpoints.votes.set i votes
  Ring.checkpoints.total.set i (← (← Ring.checkpoints.total.get i) + (← votes + old))

@[external "checkpoints(uint256)(uint64,uint192,uint256)"]
def checkpoints (i : U256) : View (List Nat) := do
  let place ← Ring.checkpoints.at i
  return [(← Checkpoint.since.getAt place).val,(← Checkpoint.votes.getAt place).val,(← Checkpoint.total.getAt place).val]

/-- The first of each, by a number in the source, and the field behind them. -/
@[external "mark(uint128)"]
def mark (x : U256) : Tx Unit := do
  Ring.weights.set 0 x
  Ring.checkpoints.since.set 3 1
  Ring.last.set x

tx_dispatch dispatch [observe,grow,observations,weights,shift,fill,guardians,appoint,vote,checkpoints,mark]
