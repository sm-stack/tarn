/- Methods whose one U256 is a narrower type of the ABI. -/
import Tarn
open Tarn hiding dispatch
open Tarn.Tx

storage! Book { total : U256 }

def low (x : U256) : Tx U256 := x + (1 : U256)

def keep (x : U256) : Tx Unit := Book.total.set x

def fee : View U256 := return 3000

def who : View U256 := Book.total.get

def all : View U256 := Book.total.get

contract dispatch [low "low(uint256)(uint128)", keep "keep(uint256)", fee "fee()(uint24)", who "who()(uint160)", all "all()(uint256)"]

def construct (start : U256) : Tx Unit := Book.total.set start

tx_constructor create := construct
