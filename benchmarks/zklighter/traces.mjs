// Rejection alone gives little evidence for a key without a positive
// fixture. Compare every BLS input, including the final pairing equation.
import { execFileSync } from 'node:child_process'
import assert from 'node:assert/strict'

for (const batch of [293213, 293211]) {
  const trace = execFileSync('forge', ['test', '--color', 'never', '-vvvv',
    '--match-test', '^testBatch' + batch], { encoding: 'utf8' })
  // compare() calls GitHub Solidity, GitHub Adder, Ethereum Solidity, Ethereum Adder.
  const calls = [...trace.matchAll(/PRECOMPILES::(bls12G1Msm|bls12PairingCheck|sha256)\((0x[0-9a-f, x]+)\)/g)]
    .map(([, name, bytes]) => [name, bytes.replaceAll(', 0x', '')])
  assert.equal(calls.length, 56, 'expected fourteen traced calls per verifier')
  for (const offset of [0, 28]) {
    const reference = calls.slice(offset, offset + 14)
    assert.deepEqual(reference.map(([, bytes]) => (bytes.length - 2) / 2),
      [1189, 36, 229, 324, 175, 45, 45, 1760, 965, 1120, 448, 800, 320, 768])
    assert.deepEqual(calls.slice(offset + 14, offset + 28), reference)
  }
  console.log('Matched both keys for batch', batch)
}
