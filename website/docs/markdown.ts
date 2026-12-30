// Markdown forms of the site's React components, for the `.md` pages and
// `llms.txt` that Vocs generates beside the HTML. The components import
// CSS modules, which the export step cannot load, so their renderers are
// registered from `vocs.config.ts` instead of from the component modules.
//
// Tables are built from the same data files the components read. The
// prose of the landing page is restated here, because it lives in JSX.

import type { MarkdownComponentOverride, MarkdownRenderer } from 'vocs'
import { type Category, benchmarks, categories, formatGas } from './components/data/benchmarks.ts'
import { outside, pinnedFiles, statefulPins } from './components/data/tcb.ts'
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
    paragraph(text('Easy to prove. Cheaper than Solidity, generated Yul, and hand-written asm.')),
    paragraph(
      text(
        'Verified, optimized EVM bytecode. Write imperative tarn_do and get profile-guided bytecode with a kernel-checked theorem for every call.',
      ),
    ),
    paragraph(
      link('/getting-started/overview', 'Read the docs'),
      text(' · '),
      link('/benchmarks/overview', 'Benchmarks'),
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
            'Lean contract (you write and review). An ordinary Lean function that returns a Pure. The theorem is stated about this function.',
          ),
        ),
      ],
      [
        paragraph(
          text(
            'Frontend and single IR (checked in Lean). The reader proves that standard do notation agrees with its Tarn.Core form and verifies the array program against your function.',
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
            "Five files define the Core Semantic TCB. The audit pins those files and the checker. A checker proved sound once checks the witness for the chosen bytes, evaluated by Lean's kernel.",
          ),
        ),
      ],
    ]),
    paragraph(
      text('The result is '),
      code('Verified.bytecode : ∀ cd own, Tarn.EVM.Runs cd own Verified.code (Tarn.EVM.ended own (Tarn.Outcome.of (entry cd.toCall)))'),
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
      `${b.name} (${b.role}) · ${m.label}`,
      m.baseline ? `${m.baseline.name} (${m.baseline.kind})` : 'None recorded',
      m.baseline?.gas !== undefined ? formatGas(m.baseline.gas) : '-',
      formatGas(m.tarn),
      m.delta ?? '-',
      b.runtime,
    ]),
  )
  const tradeoffs = shown
    .filter((b) => b.tradeoffs.length > 0)
    .map((b) => [paragraph(text(`${b.name}: ${b.tradeoffs.join(' ')}`))])
  return nodes(
    ...(props.moreHref ? [heading(2, 'Gas benchmarks')] : []),
    table(['Benchmark', 'Baseline', 'Baseline gas', 'Tarn gas', 'Delta', 'Runtime'], rows),
    paragraph(
      text(
        'Execution gas (excluding tx base & calldata). The eleven stateless builds passed fresh kernel replay.',
      ),
    ),
    ...(tradeoffs.length ? [list(false, tradeoffs)] : []),
    ...(props.moreHref ? [paragraph(link(props.moreHref, 'Methodology & reproduction'))] : []),
  )
}

const tcbCard: MarkdownRenderer = () =>
  nodes(
    paragraph(
      text('Five core semantic files (1,160 lines) define EVM execution and pure primitives, beside the 148-line '),
      code('SolidityABI.lean'),
      text(' and the optional 58-line '),
      code('DynamicReturnDef.lean'),
      text('. The checker '),
      code('Check.lean'),
      text(' is proved sound once and is outside the TCB. '),
      code('tarn audit'),
      text(` pins the ${pinnedFiles.length} files below, ${statefulPins} in a stateful project, and enforces exact axioms `),
      code('[propext, Quot.sound]'),
      text('.'),
    ),
    table(
      ['Pinned file', 'Role'],
      pinnedFiles.map((f) => [code(f.file), f.role]),
    ),
    heading(3, 'Outside the trust boundary'),
    paragraph(
      text(
        'A bug in these components can stop a build from proving. It cannot certify wrong bytecode.',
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
