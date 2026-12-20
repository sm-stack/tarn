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
