import { examples } from './data/transcripts.ts'

// The proposition in the quickstart, typeset to fit beside the starter.
export const proposition = `∀ cd : Tarn.Call,
  Tarn.Runs cd Verified.code
    (Tarn.Outcome.of (add.entry cd))`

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
