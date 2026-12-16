import Bridge.Examples

open Osaka

#print axioms dest_eq
#print axioms decode_eq
#print axioms growth
#print axioms single_step
#print axioms grant_eq
#print axioms paid_grant
#print axioms quadratic
#print axioms prepare
#print axioms resume_sim
#print axioms from_child
#print axioms unroll
#print axioms child_loop
#print axioms simulate
#print axioms reflect_run
#print axioms runs_refines_ethlib_fusaka
#print axioms successful_run_agrees
#print axioms successful_run_reflects
#print axioms no_oog_forgery_under_arbitrary_gas
#print axioms verified_bytecode

-- Upstream dependencies of the concrete frame and interpreter.
#print axioms EthLib.Execution.State.TransactionState
#print axioms EthLib.Execution.Evm.Evm
#print axioms EthLib.Execution.Evm.step
#print axioms EthLib.Execution.Evm.runFrame
#print axioms EthLib.Execution.Evm.processMessage
#print axioms failed_resume
#print axioms direct_call
#print axioms child_success
#print axioms Examples.precompile_table
#print axioms Examples.coverage_needed
#print axioms Examples.short_push
#print axioms Examples.unsupported
#print axioms Examples.raw_return
#print axioms Examples.high_address
#print axioms Examples.missing_steps
#print axioms Examples.fallthrough
