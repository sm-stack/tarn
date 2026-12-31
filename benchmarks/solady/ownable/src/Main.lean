import Tarn
-- SPDX-License-Identifier: MIT
/- Solady's Ownable as a contract with nothing else in it. The first owner is
   the argument of the constructor. -/
import Owned

open Tarn hiding dispatch
open Tarn.Tx Owned

contract dispatch [
  transferOwnership, renounceOwnership, requestOwnershipHandover, cancelOwnershipHandover,
  completeOwnershipHandover, owner "owner()(address)", ownershipHandoverExpiresAt]

def construct (first : Address) : Tx Unit := setFirst first

tx_constructor create := construct
