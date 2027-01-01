/- Register the standard modules with the structural reader. -/
import Tarn.Tx.Std
import Tarn.Tx.Interface

tx_inline Tarn.Tx.Std.Ownable.unauthorized
tx_inline Tarn.Tx.Std.Ownable.invalid
tx_inline Tarn.Tx.Std.Ownable.only
tx_inline Tarn.Tx.Std.Ownable.transfer
tx_inline Tarn.Tx.Std.Ownable.renounce

tx_inline Tarn.Tx.Std.ReentrancyGuard.reentered
tx_inline Tarn.Tx.Std.ReentrancyGuard.enter
tx_inline Tarn.Tx.Std.ReentrancyGuard.leave
tx_inline Tarn.Tx.Std.ReentrancyGuard.guarded
tx_inline Tarn.Tx.Std.ReentrancyGuard.unlocked

tx_inline Tarn.Tx.Std.SafeERC20.failed
tx_inline Tarn.Tx.Std.SafeERC20.answered
tx_inline Tarn.Tx.Std.SafeERC20.confirmed
tx_inline Tarn.Tx.Std.SafeERC20.transfer
tx_inline Tarn.Tx.Std.SafeERC20.transferFrom
tx_inline Tarn.Tx.Std.SafeERC20.approve
