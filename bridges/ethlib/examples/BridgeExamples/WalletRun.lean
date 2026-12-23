/- The bytecode theorems of tests/factory once more, in namespaces that can
   stand beside the token's: the wallet, its constructor and the factory. The
   last one fixes that the factory's initcode is the wallet's constructor and
   runtime. -/
import Wallet
import Factory
import Wallet.Witness
import Wallet.Creation
import Factory.Witness
import Tarn.Tx.Segments

set_option Elab.async false
set_option maxRecDepth 16000

namespace WalletRun
open Tarn.Tx
export Wallet.Witness (code witness cuts states)

tx_segments Wallet.dispatch code witness cuts states [got, owner, pay, payDone, payFailed, close]

theorem codeBytes : ∀ b ∈ code, b < 256 := by decide +kernel
end WalletRun

namespace WalletMade
open Tarn.Tx
export Wallet.Creation (code witness cuts)

tx_deploys Wallet.create WalletRun.code code witness cuts

theorem codeBytes : ∀ b ∈ code, b < 256 := by decide +kernel
end WalletMade

namespace FactoryRun
open Tarn.Tx
export Factory.Witness (code witness cuts states)

tx_segments Factory.dispatch code witness cuts states [deploy, deployFailed, deployMade,
  spawn, spawnFailed, spawnMade, collect, collectFailed, collectDone, collectRefused, inspect]

theorem initcode : Wallet.initcode = WalletMade.code ++ WalletRun.code := by decide +kernel
end FactoryRun
