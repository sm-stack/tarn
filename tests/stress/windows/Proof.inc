namespace Verified
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

@[irreducible] def source := entry.run
def source.read := entry
theorem source.stdCore : source = source.read.run := by unfold source source.read; rfl

tx_segments source code witness cuts states

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms bytecode
end Verified
