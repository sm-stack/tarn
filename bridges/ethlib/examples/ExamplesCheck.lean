import AxiomsCheck
import BridgeExamples.CreateExample
import BridgeExamples.StoreExample
import BridgeExamples.LockExample
import BridgeExamples.DestroyExample
import BridgeExamples.MakeExample
import BridgeExamples.Token
import BridgeExamples.Vault
import BridgeExamples.Deploy
import BridgeExamples.Examples

open Osaka

/-- info: 'Osaka.Examples.precompile_table' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Examples.precompile_table

/-- info: 'Osaka.Examples.coverage_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Examples.coverage_needed

/-- info: 'Osaka.Examples.short_push' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Examples.short_push

/-- info: 'Osaka.Examples.nonbyte_push' does not depend on any axioms -/
#guard_msgs in
#print axioms Examples.nonbyte_push

/-- info: 'Osaka.Examples.unsupported' does not depend on any axioms -/
#guard_msgs in
#print axioms Examples.unsupported

/-- info: 'Osaka.Examples.raw_return' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Examples.raw_return

/-- info: 'Osaka.Examples.high_address' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Examples.high_address

/-- info: 'Osaka.Examples.missing_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Examples.missing_steps

/-- info: 'Osaka.Examples.fallthrough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Examples.fallthrough

/-- info: 'Osaka.Examples.verified_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Examples.verified_empty

/-- info: 'Osaka.Examples.returns_bool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Examples.returns_bool

/-- info: 'Osaka.Examples.dispatch_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Examples.dispatch_seven

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Verified.bytecode

/-- info: 'TokenSpec.runtime_conservation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TokenSpec.runtime_conservation

/-- info: 'Osaka.Tx.Token.runtime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Token.runtime

/-- info: 'Osaka.Tx.Token.successful_runtime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Token.successful_runtime

/-- info: 'Osaka.Tx.Token.initialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Token.initialization

/-- info: 'Osaka.Tx.Token.conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Token.conservation

/-- info: 'Osaka.Tx.Token.reinitialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Token.reinitialization

/-- info: 'Osaka.Tx.Token.approval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Token.approval

/-- info: 'Osaka.Tx.Token.transferFrom_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Token.transferFrom_result

/-- info: 'Osaka.Tx.Token.storage_conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Token.storage_conservation

/-- info: 'Osaka.Tx.StoreExample.funded_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.StoreExample.funded_store

/-- info: 'Osaka.Tx.GasExample.model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.GasExample.model

/-- info: 'Osaka.Tx.GasExample.funded_gas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.GasExample.funded_gas

/-- info: 'Osaka.Tx.GasExample.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.GasExample.agrees

/-- info: 'Osaka.Tx.GasExample.refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.GasExample.refuted

/-- info: 'Osaka.Tx.LogExample.emitters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.LogExample.emitters

/-- info: 'Osaka.Tx.LogExample.model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.LogExample.model

/-- info: 'Osaka.Tx.LogExample.world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.LogExample.world

/-- info: 'Osaka.Tx.LogExample.missing_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.LogExample.missing_refused

/-- info: 'Osaka.Tx.LogExample.foreign_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.LogExample.foreign_refused

/-- info: 'Osaka.Tx.Token.creation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Token.creation

/-- info: 'Osaka.Tx.LogExample.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.LogExample.agrees

/-- info: 'Osaka.Tx.LogExample.answered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.LogExample.answered

/-- info: 'Osaka.Tx.ReentryExample.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.ReentryExample.trace

/-- info: 'Osaka.Tx.ReentryExample.model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.ReentryExample.model

/-- info: 'Osaka.Tx.ReentryExample.rewritten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.ReentryExample.rewritten

/-- info: 'Osaka.Tx.ReentryExample.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.ReentryExample.agrees

/-- info: 'Osaka.Tx.ReentryExample.answered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.ReentryExample.answered

/-- info: 'Osaka.Tx.CreateExample.assumptions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.CreateExample.assumptions

/-- info: 'Osaka.Tx.CreateExample.model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.CreateExample.model

/-- info: 'Osaka.Tx.CreateExample.installs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.CreateExample.installs

/-- info: 'Osaka.Tx.Deploy.builds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Deploy.builds

/-- info: 'SafeRun.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SafeRun.bytecode

/-- info: 'Osaka.Tx.Vault.locks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Vault.locks

/-- info: 'Osaka.Tx.Vault.untouched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Vault.untouched

/-- info: 'Osaka.Tx.Vault.reopened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Vault.reopened

/-- info: 'Osaka.Tx.Vault.withdrawal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Vault.withdrawal

/-- info: 'Osaka.Tx.LockExample.runs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Osaka.Tx.LockExample.runs

/-- info: 'Osaka.Tx.LockExample.locks' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Osaka.Tx.LockExample.locks

/-- info: 'Osaka.Tx.LockExample.outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.LockExample.outer

/-- info: 'Osaka.Tx.LockExample.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.LockExample.unchanged

/-- info: 'Osaka.Tx.LockExample.runs_tail' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Osaka.Tx.LockExample.runs_tail

/-- info: 'Osaka.Tx.LockExample.untouched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.LockExample.untouched

/-- info: 'Osaka.Tx.LockExample.reentered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.LockExample.reentered

/-- info: 'Osaka.Tx.DestroyExample.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.DestroyExample.agrees

/-- info: 'Osaka.Tx.DestroyExample.sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.DestroyExample.sent

/-- info: 'Osaka.Tx.DestroyExample.answered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.DestroyExample.answered

/-- info: 'Osaka.Tx.DestroyExample.refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.DestroyExample.refuted

/-- info: 'Osaka.Tx.MakeExample.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.MakeExample.trace

/-- info: 'Osaka.Tx.MakeExample.born_and_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.MakeExample.born_and_gone

/-- info: 'Osaka.Tx.MakeExample.model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.MakeExample.model

/-- info: 'Osaka.Tx.MakeExample.constructor_' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Osaka.Tx.MakeExample.constructor_

/-- info: 'Osaka.Tx.MakeExample.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.MakeExample.agrees

/-- info: 'Osaka.Tx.MakeExample.eip1014' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.MakeExample.eip1014

/-- info: 'Osaka.Tx.MakeExample.formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.MakeExample.formula

/-- info: 'Osaka.Tx.MakeExample.answered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.MakeExample.answered

/-- info: 'Osaka.Tx.MakeExample.lives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.MakeExample.lives

/-- info: 'Osaka.Tx.Deploy.constructor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Deploy.constructor

/-- info: 'Osaka.Tx.Deploy.deployed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Deploy.deployed

/-- info: 'WalletRun.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms WalletRun.bytecode

/-- info: 'WalletMade.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms WalletMade.bytecode

/-- info: 'FactoryRun.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FactoryRun.bytecode

/-- info: 'FactoryRun.initcode' does not depend on any axioms -/
#guard_msgs in
#print axioms FactoryRun.initcode

/-- info: 'Wallet.created' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Wallet.created

/-- info: 'Factory.deploy_entry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Factory.deploy_entry
