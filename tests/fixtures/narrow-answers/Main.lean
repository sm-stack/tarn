/- Methods whose one U256 is a narrower type of the ABI. -/
import Tarn.Tx.Dispatch
import Tarn.Tx.Constructor
open Tarn hiding dispatch
open Tarn.Tx

storage! Book { total : U256 }

@[external "low(uint256)(uint128)"]
def low (x : U256) : Tx U256 := x + (1 : U256)

@[external "keep(uint256)"]
def keep (x : U256) : Tx Unit := Book.total.set x

@[external "fee()(uint24)"]
def fee : View U256 := return 3000

@[external "who()(uint160)"]
def who : View U256 := Book.total.get

@[external "all()(uint256)"]
def all : View U256 := Book.total.get

tx_dispatch dispatch [low, keep, fee, who, all]

def construct (start : U256) : Tx Unit := Book.total.set start

tx_constructor create := construct
