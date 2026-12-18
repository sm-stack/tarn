// Markdown forms of the site's React components, for the `.md` pages and
// `llms.txt` that Vocs generates beside the HTML. The components import
// CSS modules, which the export step cannot load, so their renderers are
// registered from `vocs.config.ts` instead of from the component modules.
//
// Tables are built from the same data files the components read. The
// prose of the landing page is restated here, because it lives in JSX.

import type { MarkdownComponentOverride, MarkdownRenderer } from 'vocs'
import { type Category, benchmarks, categories, formatGas } from './components/data/benchmarks.ts'
import { pinnedAt, pinnedFiles, verifyCommand } from './components/data/tcb.ts'
import { examples } from './components/data/transcripts.ts'

type Nodes = ReturnType<MarkdownRenderer>

const text = (value: string) => ({ type: 'text' as const, value })
const code = (value: string) => ({ type: 'inlineCode' as const, value })
const paragraph = (...children: object[]) => ({ type: 'paragraph' as const, children })
const heading = (depth: 1 | 2 | 3, value: string) => ({
  type: 'heading' as const,
  depth,
  children: [text(value)],
})
const fence = (lang: string, value: string) => ({ type: 'code' as const, lang, value })
const link = (url: string, value: string) => ({
  type: 'link' as const,
  url,
  children: [text(value)],
})
const list = (ordered: boolean, items: object[][]) => ({
  type: 'list' as const,
  ordered,
  spread: false,
  children: items.map((children) => ({ type: 'listItem' as const, spread: false, children })),
})
const table = (head: string[], rows: (string | object)[][]) => ({
  type: 'table' as const,
  align: head.map(() => null),
  children: [head, ...rows].map((row) => ({
    type: 'tableRow' as const,
    children: row.map((cell) => ({
      type: 'tableCell' as const,
      children: [typeof cell === 'string' ? text(cell) : cell],
    })),
  })),
})

const nodes = (...xs: object[]) => xs as Nodes

const hero: MarkdownRenderer = () =>
  nodes(
    paragraph(text('Optimized EVM bytecode, proved against your Lean source.')),
    paragraph(
      text(
        'Tarn is a formally verified optimizing compiler from Lean 4 to EVM bytecode. Every build returns the runtime and a Lean theorem that those exact bytes implement your function, for every call.',
      ),
    ),
    paragraph(
      link('/getting-started/overview', 'Get Started'),
      text(' · '),
      link('/benchmarks/overview', 'Explore Benchmarks'),
    ),
  )

const heroTerminal: MarkdownRenderer = () => {
  const starter = examples[0]
  if (!starter) return nodes()
  return nodes(
    fence('lean', starter.source),
    paragraph(text(starter.note)),
    paragraph(
      code('tarn ship'),
      text(' runs check, test, build, inspect, verify and audit. It ends with '),
      code('Axioms [propext, Quot.sound] · 2 tamper checks passed · kernel replay passed'),
      text('.'),
    ),
  )
}

const figures: MarkdownRenderer = () =>
  nodes(
    list(false, [
      [paragraph(text('−52.0% gas against Solidity via-IR on Curve StableSwap-NG math.'))],
      [paragraph(text('11 verified benchmarks, each replayed by a fresh kernel.'))],
      [paragraph(text('5 files pinned by tarn audit, 1,529 lines of core semantics.'))],
      [paragraph(text('2 axioms in the compilation theorem: propext and Quot.sound.'))],
    ]),
  )

const values: MarkdownRenderer = () =>
  nodes(
    list(false, [
      [
        paragraph(
          link('/benchmarks/curve-stableswap', 'Cheaper than solc --via-ir'),
          text(
            '. Curve StableSwap-NG math runs in 35,626 gas against 74,150 for Solidity 0.8.30 via-IR, in a runtime 553 B smaller.',
          ),
        ),
      ],
      [
        paragraph(
          link('/verification/tcb-and-axioms', 'Untrusted optimizer, pinned 5-file TCB'),
          text(
            '. A Rust search picks the bytes. A checker written in Lean and proved sound once decides whether they are accepted.',
          ),
        ),
      ],
      [
        paragraph(
          link('/verification/tarn-spec', 'Full-stack proofs with Tarn.Spec'),
          text(
            '. Prove a property of your contract, then carry it to the deployed bytes through Verified.bytecode.',
          ),
        ),
      ],
      [
        paragraph(
          link('/benchmarks/overview', 'Real production benchmarks'),
          text(
            '. Eleven verifiers and math kernels, with the losing paths listed beside the winning ones.',
          ),
        ),
      ],
    ]),
  )

const section: MarkdownRenderer<{ title?: string; lede?: string }> = (props, context) =>
  nodes(
    ...(props.title ? [heading(2, props.title)] : []),
    ...(props.lede ? [paragraph(text(props.lede))] : []),
    ...context.renderChildren(),
  )

// A step's note marks code with backticks, as the component reads it.
const step: MarkdownRenderer<{ title?: string; note?: string }> = (props, context) =>
  nodes(
    ...(props.title ? [heading(3, props.title)] : []),
    ...(props.note
      ? [paragraph(...props.note.split('`').map((part, i) => (i % 2 ? code(part) : text(part))))]
      : []),
    ...context.renderChildren(),
  )

const children: MarkdownRenderer = (_props, context) => context.renderChildren()

const scope: MarkdownRenderer = () =>
  nodes(
    heading(2, 'What the theorem covers'),
    paragraph(
      text(
        'Tarn targets stateless and view contracts today: verifiers and math kernels that other contracts call. The theorem is functional equivalence between the runtime and your Lean entry under a gasless EVM model. Gas sufficiency, memory bounds and whether the source implements your protocol need separate evidence. See ',
      ),
      link('/reference/limits', 'Current Limits & Roadmap'),
      text('.'),
    ),
  )

const pipeline: MarkdownRenderer = () =>
  nodes(
    list(true, [
      [
        paragraph(
          text(
            'Lean contract (you write and review). An ordinary Lean function that returns a View. The theorem is stated about this function.',
          ),
        ),
      ],
      [
        paragraph(
          text(
            'Frontend and single IR (checked in Lean). tarn_do expands into Tarn.Core operations, and the reader proves its array program against the function you wrote.',
          ),
        ),
      ],
      [
        paragraph(
          text(
            'Rust optimizer (untrusted). It searches for a cheap layout and emits bytecode with a witness. A bug here can stop a proof from succeeding, and nothing more.',
          ),
        ),
      ],
      [
        paragraph(
          text(
            "Core Semantic TCB (pinned trust boundary, 5 files). A checker proved sound once checks the witness for the chosen bytes, evaluated by Lean's kernel.",
          ),
        ),
      ],
    ]),
    paragraph(
      text('Result: '),
      code('Verified.bytecode : ∀ cd, Tarn.Runs cd Verified.code (Tarn.Outcome.of (entry cd))'),
      text(', with axioms '),
      code('[propext, Quot.sound]'),
      text('.'),
    ),
  )

const benchmarkChart: MarkdownRenderer<{ initial?: string }> = (props) => {
  const known = categories.some((c) => c.id === props.initial && c.id !== 'all')
  const shown = known ? benchmarks.filter((b) => b.category === (props.initial as Category)) : benchmarks
  const rows = shown.flatMap((b) =>
    b.measurements.map((m, i) => [
      i === 0 ? b.name : `${b.name} · ${m.label}`,
      formatGas(m.tarn),
      m.baseline ? `${m.baseline.name} ${formatGas(m.baseline.gas)}` : 'none recorded',
      m.delta ?? '—',
      b.runtime,
    ]),
  )
  const tradeoffs = shown
    .filter((b) => b.tradeoffs.length > 0)
    .map((b) => [paragraph(text(`${b.name}: ${b.tradeoffs.join(' ')}`))])
  return nodes(
    table(['Benchmark', 'Tarn gas', 'Baseline gas', 'Difference', 'Verified runtime'], rows),
    paragraph(
      text('Execution gas on Osaka, excluding transaction base and calldata charges. Tradeoffs:'),
    ),
    list(false, tradeoffs),
  )
}

const tcbCard: MarkdownRenderer = () =>
  nodes(
    table(
      ['Pinned file', 'Lines', 'Role', `SHA-256 at ${pinnedAt}`],
      pinnedFiles.map((f) => [code(f.file), String(f.lines), f.role, code(f.sha256)]),
    ),
    paragraph(text('Check the digests in a reviewed checkout:')),
    fence('sh', verifyCommand),
    paragraph(
      text(
        'Outside the boundary: the Rust optimizer, the proof generator, macros and elaborators, and solc. A bug in any of these can stop a proof from succeeding. It cannot make a wrong runtime pass.',
      ),
    ),
  )

const landing = './docs/components/Landing.tsx'

export const markdownComponents: MarkdownComponentOverride[] = [
  { module: landing, export: 'LandingPage', render: children },
  { module: landing, export: 'Hero', render: hero },
  { module: landing, export: 'Figures', render: figures },
  { module: landing, export: 'Values', render: values },
  { module: landing, export: 'Section', render: section as MarkdownRenderer },
  { module: landing, export: 'Steps', render: children },
  { module: landing, export: 'Step', render: step as MarkdownRenderer },
  { module: landing, export: 'Scope', render: scope },
  { module: './docs/components/HeroTerminal.tsx', export: 'HeroTerminal', render: heroTerminal },
  { module: './docs/components/PipelineDiagram.tsx', export: 'PipelineDiagram', render: pipeline },
  {
    module: './docs/components/BenchmarkChart.tsx',
    export: 'BenchmarkChart',
    render: benchmarkChart as MarkdownRenderer,
  },
  { module: './docs/components/TcbCard.tsx', export: 'TcbCard', render: tcbCard },
]
