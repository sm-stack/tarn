import Bridge.CreateExample
import Bridge.StoreExample
import Bridge.LockExample
import Bridge.DestroyExample
import Bridge.MakeExample
import Bridge.Token
import Bridge.Template
import Bridge.Vault
import Bridge.Deploy
import Bridge.Examples

open Osaka

/-- info: 'Osaka.dest_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms dest_eq

/-- info: 'Osaka.decode_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decode_eq

/-- info: 'Osaka.growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms growth

/-- info: 'Osaka.single_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms single_step

/-- info: 'Osaka.grant_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms grant_eq

/-- info: 'Osaka.paid_grant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms paid_grant

/-- info: 'Osaka.quadratic' does not depend on any axioms -/
#guard_msgs in
#print axioms quadratic

/-- info: 'Osaka.prepare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prepare

/-- info: 'Osaka.resume_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms resume_sim

/-- info: 'Osaka.from_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms from_child

/-- info: 'Osaka.unroll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unroll

/-- info: 'Osaka.child_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms child_loop

/-- info: 'Osaka.simulate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms simulate

/-- info: 'Osaka.reflect_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reflect_run

/-- info: 'Osaka.runs_refines_ethlib_fusaka' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms runs_refines_ethlib_fusaka

/-- info: 'Osaka.successful_run_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms successful_run_agrees

/-- info: 'Osaka.successful_run_reflects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms successful_run_reflects

/-- info: 'Osaka.no_oog_forgery_under_arbitrary_gas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_oog_forgery_under_arbitrary_gas

/-- info: 'Osaka.verified_bytecode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verified_bytecode


-- Upstream dependencies of the concrete frame and interpreter.
/-- info: 'EthLib.Execution.State.TransactionState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EthLib.Execution.State.TransactionState

/-- info: 'EthLib.Execution.Evm.Evm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EthLib.Execution.Evm.Evm

/-- info: 'EthLib.Execution.Evm.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EthLib.Execution.Evm.step

/-- info: 'EthLib.Execution.Evm.runFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EthLib.Execution.Evm.runFrame

/-- info: 'EthLib.Execution.Evm.processMessage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EthLib.Execution.Evm.processMessage

/-- info: 'Osaka.failed_resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms failed_resume

/-- info: 'Osaka.direct_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms direct_call

/-- info: 'Osaka.child_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms child_success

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

/-- info: 'Osaka.discipline_of_callFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms discipline_of_callFree

/-- info: 'Osaka.matching_of_callFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms matching_of_callFree

/-- info: 'Osaka.input_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms input_ok

/-- info: 'Osaka.callFree_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms callFree_agrees

/-- info: 'Osaka.callFree_abi_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms callFree_abi_agrees

/-- info: 'Osaka.callFree_dispatch_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms callFree_dispatch_agrees

/-- info: 'Osaka.callFree_returns_abi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms callFree_returns_abi

/-- info: 'Osaka.Examples.returns_bool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Examples.returns_bool

/-- info: 'Osaka.Examples.dispatch_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Examples.dispatch_seven

/-- info: 'Osaka.dispatch_snapshot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.dispatch_snapshot

/-- info: 'Osaka.next_effects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.next_effects

/-- info: 'Osaka.child_loop_effects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.child_loop_effects

/-- info: 'Osaka.prepare_effects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.prepare_effects

/-- info: 'Osaka.precompile_result_effects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.precompile_result_effects

/-- info: 'Osaka.from_child_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.from_child_with

/-- info: 'Osaka.resume_effects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.resume_effects

/-- info: 'Osaka.simulate_effects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.simulate_effects

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Verified.bytecode

/-- info: 'TokenSpec.runtime_conservation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TokenSpec.runtime_conservation

/-- info: 'Osaka.Tx.Env.move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Env.move

/-- info: 'Osaka.Tx.World.sstore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.World.sstore

/-- info: 'Osaka.Tx.World.tstore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.World.tstore

/-- info: 'Osaka.Tx.Exceptional.failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Exceptional.failed

/-- info: 'Osaka.Tx.caller_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.caller_step

/-- info: 'Osaka.Tx.address_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.address_step

/-- info: 'Osaka.Tx.sload_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.sload_step

/-- info: 'Osaka.Tx.tload_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.tload_step

/-- info: 'Osaka.Tx.tstore_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.tstore_step

/-- info: 'Osaka.Tx.sstore_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.sstore_step

/-- info: 'Osaka.Tx.log_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.log_step

/-- info: 'Osaka.Tx.retCopy_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.retCopy_step

/-- info: 'Osaka.Tx.retSize_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.retSize_step

/-- info: 'Osaka.Tx.extension_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.extension_step

/-- info: 'Osaka.Tx.signextend_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.signextend_eq

/-- info: 'Osaka.Tx.signextend_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.signextend_step

/-- info: 'Osaka.Tx.op_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.op_cases

/-- info: 'Osaka.Tx.closed_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.closed_agrees

/-- info: 'Osaka.Tx.closed_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.closed_child

/-- info: 'Osaka.Tx.World.move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.World.move

/-- info: 'Osaka.Tx.base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.base

/-- info: 'Osaka.Tx.segment_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.segment_agrees

/-- info: 'Osaka.Tx.lift_segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.lift_segment

/-- info: 'Osaka.Tx.runs_refines_ethlib_fusaka' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.runs_refines_ethlib_fusaka

/-- info: 'Osaka.Tx.no_oog_forgery_under_arbitrary_gas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.no_oog_forgery_under_arbitrary_gas

/-- info: 'Osaka.Tx.halt_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.halt_rejected

/-- info: 'Osaka.Tx.rollback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.rollback

/-- info: 'Osaka.Tx.zero_status_no_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.zero_status_no_commit

/-- info: 'Osaka.Tx.child_oog_no_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.child_oog_no_commit

/-- info: 'Osaka.Tx.static_halt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Osaka.Tx.static_halt

/-- info: 'Osaka.Tx.static_no_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.static_no_commit

/-- info: 'Osaka.Tx.origin_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.origin_step

/-- info: 'Osaka.Tx.gasprice_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.gasprice_step

/-- info: 'Osaka.Tx.blockhash_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.blockhash_step

/-- info: 'Osaka.Tx.coinbase_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.coinbase_step

/-- info: 'Osaka.Tx.timestamp_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.timestamp_step

/-- info: 'Osaka.Tx.number_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.number_step

/-- info: 'Osaka.Tx.prevrandao_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.prevrandao_step

/-- info: 'Osaka.Tx.gaslimit_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.gaslimit_step

/-- info: 'Osaka.Tx.chainid_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.chainid_step

/-- info: 'Osaka.Tx.selfbalance_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.selfbalance_step

/-- info: 'Osaka.Tx.basefee_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.basefee_step

/-- info: 'Osaka.Tx.blobbasefee_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.blobbasefee_step

/-- info: 'Osaka.Tx.extension_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.extension_next

/-- info: 'Osaka.Tx.context_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.context_step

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

/-- info: 'Osaka.Tx.gas_dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.gas_dispatch

/-- info: 'Osaka.Tx.gas_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.gas_step

/-- info: 'Osaka.Tx.gas_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.gas_next

/-- info: 'Osaka.Tx.Agree.before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Agree.before

/-- info: 'Osaka.Tx.from_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.from_agrees

/-- info: 'Osaka.Tx.GasExample.model' depends on axioms: [propext, Quot.sound] -/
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

/-- info: 'Osaka.Tx.World.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.World.returned

/-- info: 'Osaka.Tx.World.foreign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.World.foreign

/-- info: 'Osaka.Tx.LogExample.emitters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.LogExample.emitters

/-- info: 'Osaka.Tx.LogExample.model' depends on axioms: [propext, Quot.sound] -/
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

/-- info: 'Osaka.Tx.prepared_storage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.prepared_storage

/-- info: 'Osaka.Tx.installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.installed

/-- info: 'Osaka.Tx.creation_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.creation_parts

/-- info: 'Osaka.Tx.creation_installs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.creation_installs

/-- info: 'Osaka.Tx.Token.creation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Token.creation

/-- info: 'Osaka.Tx.Answered.world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Answered.world

/-- info: 'Osaka.Tx.Went.replied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Went.replied

/-- info: 'Osaka.Tx.Went.told_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Went.told_static

/-- info: 'Osaka.Tx.Went.meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Went.meets

/-- info: 'Osaka.Tx.Went.meets_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Went.meets_static

/-- info: 'Osaka.Tx.size_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.size_meets

/-- info: 'Osaka.Tx.child_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.child_ends

/-- info: 'Osaka.Tx.run_steady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.run_steady

/-- info: 'Osaka.Tx.run_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.run_static

/-- info: 'Osaka.Tx.call_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.call_static

/-- info: 'Osaka.Tx.all_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.all_fix

/-- info: 'Osaka.Tx.Agree.wp_along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Agree.wp_along

/-- info: 'Osaka.Tx.Agree.wp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Agree.wp

/-- info: 'Osaka.Tx.Reach.gas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Reach.gas

/-- info: 'Osaka.Tx.Agree.wp_tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Agree.wp_tracked

/-- info: 'Osaka.Tx.Agree.wp_falls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Agree.wp_falls

/-- info: 'Osaka.Tx.Agree.wp_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Agree.wp_bound

/-- info: 'Osaka.Tx.Agree.cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Agree.cut

/-- info: 'Osaka.Tx.lasts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.lasts

/-- info: 'Osaka.Tx.locked_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.locked_sound

/-- info: 'Osaka.Tx.locked_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.locked_run

/-- info: 'Osaka.Tx.invariant_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.invariant_sound

/-- info: 'Osaka.Tx.invariant_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.invariant_run

/-- info: 'Osaka.Tx.static_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.static_answer

/-- info: 'Osaka.Tx.creation_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.creation_runs

/-- info: 'Osaka.Tx.Drive.Trace.runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Drive.Trace.runs

/-- info: 'Osaka.Tx.Drive.Trace.matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Drive.Trace.matches

/-- info: 'Osaka.Tx.Drive.Trace.discipline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Drive.Trace.discipline

/-- info: 'Osaka.Tx.Drive.Trace.funded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Drive.Trace.funded

/-- info: 'Osaka.Tx.Drive.Trace.faithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Drive.Trace.faithful

/-- info: 'Osaka.Tx.Drive.Trace.execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Drive.Trace.execution

/-- info: 'Osaka.Tx.LogExample.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.LogExample.agrees

/-- info: 'Osaka.Tx.LogExample.answered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.LogExample.answered

/-- info: 'Osaka.Tx.ReentryExample.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.ReentryExample.trace

/-- info: 'Osaka.Tx.ReentryExample.model' depends on axioms: [propext, Quot.sound] -/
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

/-- info: 'Osaka.Tx.CreateExample.model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.CreateExample.model

/-- info: 'Osaka.Tx.CreateExample.installs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.CreateExample.installs

/-- info: 'Osaka.Tx.plain_discipline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.plain_discipline

/-- info: 'Osaka.Tx.plain_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.plain_matches

/-- info: 'Osaka.Tx.Started.outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Started.outer

/-- info: 'Osaka.Tx.plain_faithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.plain_faithful

/-- info: 'Osaka.Tx.plain_builds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.plain_builds

/-- info: 'Osaka.Tx.keeps_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.keeps_run

/-- info: 'Osaka.Tx.Template.locks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Template.locks

/-- info: 'Osaka.Tx.Template.keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Template.keeps

/-- info: 'Osaka.Tx.Template.locked_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Template.locked_run

/-- info: 'Osaka.Tx.Template.locked_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Template.locked_sound

/-- info: 'Osaka.Tx.Template.invariant_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Template.invariant_run

/-- info: 'Osaka.Tx.Template.invariant_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Template.invariant_sound

/-- info: 'Osaka.Tx.Template.create2_installs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Template.create2_installs

/-- info: 'Osaka.Tx.Template.factory_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Template.factory_run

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

/-- info: 'Osaka.Tx.blob_inside' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Osaka.Tx.blob_inside

/-- info: 'Osaka.Tx.blob_outside' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Osaka.Tx.blob_outside

/-- info: 'Osaka.Tx.balance_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.balance_meets

/-- info: 'Osaka.Tx.hash_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.hash_meets

/-- info: 'Osaka.Tx.code_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.code_meets

/-- info: 'Osaka.Tx.own_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.own_balance

/-- info: 'Osaka.Tx.dead_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.dead_hash

/-- info: 'Osaka.Tx.live_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.live_hash

/-- info: 'Osaka.Tx.known_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.known_hash

/-- info: 'Osaka.Tx.stop_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.stop_ends

/-- info: 'Osaka.Tx.destroy_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.destroy_ends

/-- info: 'Osaka.Tx.Spent.either' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Spent.either

/-- info: 'Osaka.Matching.matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Matching.matches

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

/-- info: 'Osaka.Tx.make_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.make_cases

/-- info: 'Osaka.Tx.remade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.remade

/-- info: 'Osaka.Tx.Made.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Made.machine

/-- info: 'Osaka.Tx.Made.small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Made.small

/-- info: 'Osaka.Tx.Made.replied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Made.replied

/-- info: 'Osaka.Tx.Made.meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Made.meets

/-- info: 'Osaka.Tx.create2_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.create2_word

/-- info: 'Osaka.Tx.create2_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.create2_answer

/-- info: 'Osaka.Tx.create_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.create_answer

/-- info: 'Osaka.Tx.prepared_alive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.prepared_alive

/-- info: 'Osaka.Tx.factory_installs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.factory_installs

/-- info: 'Osaka.Tx.Drive.Trace.at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Drive.Trace.at

/-- info: 'Osaka.Tx.Drive.Trace.builds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Drive.Trace.builds

/-- info: 'Osaka.Tx.Drive.Trace.creates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Drive.Trace.creates

/-- info: 'Osaka.Tx.MakeExample.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.MakeExample.trace

/-- info: 'Osaka.Tx.MakeExample.born_and_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.MakeExample.born_and_gone

/-- info: 'Osaka.Tx.MakeExample.model' depends on axioms: [propext, Quot.sound] -/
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
