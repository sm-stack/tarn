// Source and terminal text for the hero showcase.
//
// Nothing here is invented. The sources are copied from the repository:
// the sum is from `examples/highlevel`, and the Curve excerpt is
// `productD` from `benchmarks/curve-stableswap/src/Main.lean`. Terminal
// lines follow the CLI's own format strings (`src/project.rs`,
// `src/project/verify.rs`, `src/project/audit.rs`), and the Curve size
// and digest are the ones recorded in that benchmark's README. Lines the
// CLI prints with values that vary by run (timings, gas per test) are
// left out and marked with an `elide` line rather than filled in.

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

export const examples: Example[] = [
  {
    id: 'starter',
    tab: 'sum',
    tag: 'Starter',
    file: 'src/Main.lean',
    source: `import Tarn
open Tarn.Surface

open scoped Tarn.Surface.Unchecked in
def sum [CallCtx] (xs : CallArray U256) : U256 :=
  xs.foldl 0 (· + ·)

def Balances.sum (xs : CallArray U256) : Pure U256 := tarn_do
  let mut acc : U256 := 0
  let mut pos := xs.off
  unchecked do
    for _ in [0:xs.len] do
      let x ← Pure.wordAt pos
      acc := acc + x
      pos := Tarn.wadd pos 32
    return acc

contract TypedSum [Balances.sum]`,
    cwd: 'examples/highlevel',
    command: 'tarn build && tarn audit',
    lines: [
      'elide',
      { parts: ['  ∀ cd own, Tarn.EVM.Runs cd own Verified.code (Tarn.EVM.ended own (Tarn.Outcome.of (TypedSum.entry cd.toCall)))'] },
      { parts: ['  Axioms ', axioms, ' · ', ['2 tamper checks passed', 'ok']] },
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
      { parts: ['  Compiled kernel type checked · fresh replay of all modules'] },
    ],
    note: 'The contract lists Balances.sum as its only method. The proof covers payment checks, argument decoding and the loop over calldata.',
    caption:
      'Abridged. The commands also print gas per test, the runtime size and its SHA-256.',
  },
  {
    id: 'curve',
    tab: 'CurveStableSwap',
    tag: 'Benchmark',
    file: 'src/Main.lean · excerpt',
    source: `def productD (off : Nat) (n d : U256) : Pure U256 := tarn_do
  let mut p : U256 := d
  for i in [0:n.val] do
    let balance ← Pure.wordAt (balanceOffset off i)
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
        parts: [
          '  Verified.bytecode (cd : Tarn.Tx.TxCall) (own : Tarn.Tx.Own) : Tarn.EVM.Runs cd own code (Tarn.EVM.ended own (Tarn.Outcome.of (contract.entry cd.toCall)))',
        ],
      },
      { parts: ['  Compiled kernel type checked · fresh replay of all modules'] },
    ],
    note: 'A helper of the invariant solver: checked U256 multiplication and division in a loop over calldata words. The benchmark runtime is 2,272 B.',
    caption: 'Abridged output from auditing the 2,272 B Curve StableSwap-NG runtime.',
  },
]
