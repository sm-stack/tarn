// Source and terminal text for the hero showcase.
//
// Nothing here is invented. The sources are copied from the repository:
// the starter is what `tarn init sum` writes, and the Curve excerpt is
// `productD` from `benchmarks/curve-stableswap/src/Main.lean`. Terminal
// lines follow the CLI's own format strings (`src/project.rs`,
// `src/project/verify.rs`, `src/project/audit.rs`), and the Curve size
// and digest are the ones recorded in that benchmark's README. Lines the
// CLI prints with values that vary by run (timings, gas per test) are
// left out and marked with an `elide` line rather than filled in.

import { pinnedFiles } from './tcb.ts'

export type Tone = 'plain' | 'dim' | 'ok' | 'accent' | 'stage' | 'prompt'
export type Line = { tone?: Tone; parts: (string | [text: string, tone: Tone])[] } | 'elide'

export type Example = {
  id: string
  tab: string
  tag: string
  file: string
  source: string
  cwd: string
  command: string
  lines: Line[]
  /** Under the source: what to notice in it. */
  note: string
  caption: string
}

const axioms: [string, Tone] = ['[propext, Quot.sound]', 'accent']

// `tarn audit` prints the pinned files in this order.
const auditOrder = ['Lang.lean', 'Plain.lean', 'Evm.lean', 'Check.lean', 'Core.lean']
const hashLines: Line[] = auditOrder.map((name) => {
  const file = pinnedFiles.find((f) => f.file === name)
  if (!file) throw new Error(`no digest recorded for ${name}`)
  return { tone: 'dim', parts: [`  ${name} SHA-256 ${file.sha256}`] }
})

export const examples: Example[] = [
  {
    id: 'starter',
    tab: 'sum',
    tag: 'Starter',
    file: 'src/Main.lean',
    source: `import Tarn.Prelude
open Tarn.Surface

@[external]
def add (a b : U256) : View U256 := tarn_do
  require! b != 0, stringPayload "zero increment"
  let sum ← a + b
  return sum`,
    cwd: 'sum',
    command: 'tarn ship',
    lines: [
      { tone: 'stage', parts: ['==> check'] },
      { tone: 'stage', parts: ['==> test'] },
      { parts: ['Running 2 tests in revm (execution gas)'] },
      'elide',
      { parts: [['2 passed', 'ok']] },
      { tone: 'stage', parts: ['==> build'] },
      { tone: 'stage', parts: ['==> inspect'] },
      'elide',
      { tone: 'stage', parts: ['==> verify'] },
      { parts: ['  ∀ cd, Tarn.Runs cd Verified.code (Tarn.Outcome.of (add.entry cd))'] },
      { parts: ['  Axioms ', axioms, ' · ', ['2 tamper checks passed', 'ok']] },
      { tone: 'stage', parts: ['==> audit'] },
      {
        parts: [
          '  Axioms ',
          axioms,
          ' · ',
          ['2 tamper checks passed', 'ok'],
          ' · ',
          ['kernel replay passed', 'ok'],
        ],
      },
      { parts: ['  Compiled kernel type checked · fresh replay of all modules'] },
    ],
    note: 'Tarn infers add(uint256,uint256) from the declaration, checks the selector and call value, and reverts on overflow. The proof covers each of these paths.',
    caption:
      'Abridged. Each stage also prints timings, gas per test, the runtime size and its SHA-256.',
  },
  {
    id: 'curve',
    tab: 'CurveStableSwap',
    tag: 'Benchmark',
    file: 'src/Main.lean · excerpt',
    source: `def productD (off : Nat) (n d : U256) : View U256 := tarn_do
  let mut p : U256 := d
  for i in [0:n.val] do
    let balance ← View.wordAt (balanceOffset off i)
    let product ← p * d
    p ← product / balance
  return p`,
    cwd: 'benchmarks/curve-stableswap',
    command: 'tarn audit',
    lines: [
      'elide',
      {
        parts: [
          '  Axioms ',
          axioms,
          ' · ',
          ['2 tamper checks passed', 'ok'],
          ' · ',
          ['kernel replay passed', 'ok'],
        ],
      },
      { parts: [['Audit passed', 'ok'], ' · CurveStableSwap · 2272 B identical to Verified.code'] },
      {
        tone: 'dim',
        parts: [
          '  Supplied & proved runtime SHA-256 e9d5c34a8d87c8f89ca399ba9774816eb1d9098500137ed3beecc932f6ae821a',
        ],
      },
      {
        parts: [
          '  Verified.bytecode (cd : Tarn.Call) : Tarn.Runs cd code (Tarn.Outcome.of (contract.entry cd))',
        ],
      },
      { parts: ['  Compiled kernel type checked · fresh replay of all modules'] },
      'elide',
      ...hashLines,
    ],
    note: 'A helper of the invariant solver: checked U256 multiplication and division in a loop over calldata words. The benchmark runtime is 2,272 B.',
    caption:
      'Abridged. The runtime size and digest are those recorded for this benchmark. The five file digests are from commit 08287ae.',
  },
]
