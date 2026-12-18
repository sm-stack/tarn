// Markdown forms of the site's React components, for the `.md` pages and
// `llms.txt` that Vocs generates beside the HTML. The components import
// CSS modules, which the export step cannot load, so their renderers are
// registered from `vocs.config.ts` instead of from the component modules.
//
// Tables are built from the same data files the components read. The
// prose of the landing page is restated here, because it lives in JSX.

import type { MarkdownComponentOverride, MarkdownRenderer } from 'vocs'
import { type Category, benchmarks, categories, formatGas } from './components/data/benchmarks.ts'
import { outside, pinnedAt, pinnedFiles, verifyCommand } from './components/data/tcb.ts'
import { proposition, transcripts } from './components/example.ts'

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

const masthead: MarkdownRenderer = () =>
  nodes(
    heading(1, 'Tarn'),
    paragraph(text('A formally verified optimizing compiler from Lean 4 to EVM bytecode.')),
    paragraph(
      text(
        'Each build pairs the runtime with a Lean theorem proving that those exact bytes implement your function for every modeled call.',
      ),
    ),
    paragraph(
      link('/getting-started/overview', 'Read the docs'),
      text(' · '),
      link('/getting-started/quickstart', 'Quickstart'),
    ),
    fence('lean', transcripts[0]!.source),
    paragraph(code('Verified.bytecode')),
    fence('lean', proposition),
  )

const transcriptList: MarkdownRenderer = () =>
  nodes(
    ...transcripts.flatMap((e) => [
      heading(3, `${e.command} · ${e.cwd}`),
      paragraph(text(e.note)),
      ...(e.id === 'starter' ? [] : [fence('lean', e.source)]),
      fence('console', e.output),
      paragraph(text(e.caption)),
    ]),
  )

const chapter: MarkdownRenderer<{ title: string; href: string; link: string }> = (props, context) =>
  nodes(
    heading(2, props.title),
    ...context.renderChildren(),
    paragraph(link(props.href, props.link)),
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
            "Four files define the Core Semantic TCB. The audit pins those files and the checker. A checker proved sound once checks the witness for the chosen bytes, evaluated by Lean's kernel.",
          ),
        ),
      ],
    ]),
    paragraph(
      text('The result is '),
      code('Verified.bytecode : ∀ cd, Tarn.Runs cd Verified.code (Tarn.Outcome.of (entry cd))'),
      text(', with axioms '),
      code('[propext, Quot.sound]'),
      text('.'),
    ),
  )

const benchmarkChart: MarkdownRenderer<{ initial?: string; moreHref?: string }> = (props) => {
  const known = categories.some((c) => c.id === props.initial && c.id !== 'all')
  const shown = known
    ? benchmarks.filter((b) => b.category === (props.initial as Category))
    : benchmarks
  const rows = shown.flatMap((b) =>
    b.measurements.map((m) => [
      `${b.name} · ${m.label}`,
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
    ...(props.moreHref ? [heading(2, 'Gas benchmarks')] : []),
    table(['Benchmark', 'Tarn gas', 'Baseline gas', 'Difference', 'Verified runtime'], rows),
    paragraph(
      text(
        'Execution gas on Osaka, excluding transaction base and calldata charges. All eleven passed fresh kernel replay.',
      ),
    ),
    ...(tradeoffs.length ? [list(false, tradeoffs)] : []),
    ...(props.moreHref ? [paragraph(link(props.moreHref, 'Methodology and reproduction'))] : []),
  )
}

const tcbCard: MarkdownRenderer = () =>
  nodes(
    paragraph(
      text('Four files define the Core Semantic TCB. The fifth, '),
      code('Check.lean'),
      text(', contains the checker proved sound against those definitions. '),
      code('tarn audit'),
      text(' pins all five by SHA-256.'),
    ),
    table(
      ['Pinned file', 'Lines', 'Role', `SHA-256 at ${pinnedAt}`],
      pinnedFiles.map((f) => [code(f.file), String(f.lines), f.role, code(f.sha256)]),
    ),
    paragraph(text('Check the digests in a reviewed checkout at '), code(pinnedAt), text('.')),
    fence('sh', verifyCommand),
    heading(3, 'Outside the trust boundary'),
    paragraph(
      text(
        'A bug in these components can prevent a proof from succeeding. It cannot make an incorrect runtime pass.',
      ),
    ),
    list(false, outside.map((o) => [paragraph(text(`${o.name} (${o.where}). ${o.why}`))])),
  )

const landing = './docs/components/Landing.tsx'

export const markdownComponents: MarkdownComponentOverride[] = [
  { module: landing, export: 'LandingPage', render: children },
  { module: landing, export: 'Masthead', render: masthead },
  { module: landing, export: 'Chapter', render: chapter as MarkdownRenderer },
  { module: landing, export: 'Transcripts', render: transcriptList },
  { module: landing, export: 'Steps', render: children },
  { module: landing, export: 'Step', render: step as MarkdownRenderer },
  { module: './docs/components/PipelineDiagram.tsx', export: 'PipelineDiagram', render: pipeline },
  {
    module: './docs/components/BenchmarkChart.tsx',
    export: 'BenchmarkChart',
    render: benchmarkChart as MarkdownRenderer,
  },
  { module: './docs/components/TcbCard.tsx', export: 'TcbCard', render: tcbCard },
]
