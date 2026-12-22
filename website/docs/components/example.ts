import { examples } from './data/transcripts.ts'

// The proposition in the quickstart, typeset to fit beside the starter.
export const proposition = `∀ (cd : Tarn.Tx.TxCall) (own : Tarn.Tx.Own),
  Tarn.EVM.Runs cd own Verified.code
    (Tarn.EVM.ended own
      (Tarn.Outcome.of (add.entry cd.toCall)))`

export const transcripts = examples.map((example) => ({
  ...example,
  output: [
    `$ ${example.command}`,
    ...example.lines.map((line) =>
      line === 'elide'
        ? '  ⋮'
        : line.parts.map((part) => (typeof part === 'string' ? part : part[0])).join(''),
    ),
  ].join('\n'),
}))
