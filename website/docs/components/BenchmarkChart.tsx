'use client'

// Gas comparison for the eleven verified benchmarks, filterable by
// category. Each row pairs Tarn's execution gas with the recorded
// baseline, and keeps the costs beside the savings: larger runtimes,
// adapters outside the theorem, and the one variant that is dearer.
//
// Bars are scaled within a benchmark, never across them: the workloads
// span four orders of magnitude, so a shared axis would flatten most rows.

import { useId, useMemo, useState } from 'react'
import styles from './BenchmarkChart.module.css'
import {
  type Benchmark,
  benchmarks,
  type Category,
  categories,
  formatGas,
  type Measurement,
} from './data/benchmarks'

type Filter = Category | 'all'

const categoryLabel = Object.fromEntries(categories.map((c) => [c.id, c.label])) as Record<
  Filter,
  string
>

export function BenchmarkChart(props: {
  /** Start on a category other than All. */
  initial?: Filter
  /** Link shown under the chart, for the landing page. */
  moreHref?: string
}) {
  const { initial = 'all', moreHref } = props
  const [filter, setFilter] = useState<Filter>(initial)
  const [open, setOpen] = useState<string | null>(null)
  const id = useId()

  const rows = useMemo(
    () => benchmarks.filter((b) => filter === 'all' || b.category === filter),
    [filter],
  )
  const count = (f: Filter) =>
    f === 'all' ? benchmarks.length : benchmarks.filter((b) => b.category === f).length

  return (
    <section className={styles.root} data-tarn aria-label="Verified benchmark gas comparison">
      <header className={styles.toolbar}>
        <div className={styles.filters} role="group" aria-label="Filter by category">
          {categories.map((c) => (
            <button
              key={c.id}
              type="button"
              className={styles.filter}
              aria-pressed={filter === c.id}
              onClick={() => {
                setFilter(c.id)
                setOpen(null)
              }}
            >
              {c.label}
              <span className={styles.count}>{count(c.id)}</span>
            </button>
          ))}
        </div>
        <ul className={styles.legend} aria-label="Legend">
          <li>
            <i className={styles.swatchTarn} /> Tarn, verified
          </li>
          <li>
            <i className={styles.swatchBase} /> Baseline
          </li>
          <li>
            <i className={styles.swatchDear} /> Tarn, dearer
          </li>
        </ul>
      </header>

      <ol className={styles.rows}>
        {rows.map((b) => (
          <Row
            key={`${filter}:${b.id}`}
            benchmark={b}
            open={open === b.id}
            panelId={`${id}-${b.id}`}
            onToggle={() => setOpen(open === b.id ? null : b.id)}
          />
        ))}
      </ol>

      <footer className={styles.footer}>
        <p>
          Execution gas on Osaka, excluding transaction base and calldata charges. Bars are scaled
          within each benchmark. All eleven passed fresh kernel replay with{' '}
          <code>leanchecker --fresh</code>.
        </p>
        {moreHref && (
          <a className={styles.more} href={moreHref}>
            Methodology and reproduction <span aria-hidden="true">→</span>
          </a>
        )}
      </footer>
    </section>
  )
}

function Row(props: {
  benchmark: Benchmark
  open: boolean
  panelId: string
  onToggle: () => void
}) {
  const { benchmark: b, open, panelId, onToggle } = props
  const [head, ...rest] = b.measurements

  return (
    <li className={styles.row} data-open={open}>
      <button
        type="button"
        className={styles.summary}
        aria-expanded={open}
        aria-controls={panelId}
        onClick={onToggle}
      >
        <span className={styles.identity}>
          <span className={styles.name}>{b.name}</span>
          <span className={styles.fixture}>{b.fixture}</span>
        </span>
        <Bars measurement={head} />
        <Delta measurement={head} />
        <svg className={styles.chevron} viewBox="0 0 16 16" aria-hidden="true">
          <path d="m4 6 4 4 4-4" fill="none" stroke="currentColor" strokeWidth="1.5" />
        </svg>
      </button>

      {b.tradeoffs.length > 0 && (
        <ul className={styles.tradeoffs} aria-label="Tradeoffs">
          {b.tradeoffs.map((t) => (
            <li key={t}>
              <span className={styles.tradeoffTag}>Tradeoff</span>
              {t}
            </li>
          ))}
        </ul>
      )}

      <div id={panelId} className={styles.panel} hidden={!open}>
        {rest.length > 0 && (
          <div className={styles.variants}>
            {rest.map((m) => (
              <div key={m.label} className={styles.variant}>
                <span className={styles.variantLabel}>{m.label}</span>
                <Bars measurement={m} />
                <Delta measurement={m} />
              </div>
            ))}
          </div>
        )}
        <dl className={styles.facts}>
          <div>
            <dt>Category</dt>
            <dd>{categoryLabel[b.category]}</dd>
          </div>
          <div>
            <dt>Verified runtime</dt>
            <dd>{b.runtime}</dd>
          </div>
          <div>
            <dt>Proof modules</dt>
            <dd>{b.proofModules}</dd>
          </div>
          <div>
            <dt>Forge</dt>
            <dd>{b.forge}</dd>
          </div>
        </dl>
        <p className={styles.note}>{b.note}</p>
        <p className={styles.links}>
          <a href={b.href}>Read the write-up</a>
          <a href={b.source} target="_blank" rel="noreferrer">
            Source and fixtures ↗
          </a>
        </p>
      </div>
    </li>
  )
}

function Bars({ measurement: m }: { measurement: Measurement }) {
  const scale = Math.max(m.tarn, m.baseline?.gas ?? 0)
  const width = (gas: number) => `${Math.max((gas / scale) * 100, 1.5)}%`

  return (
    <span className={styles.bars}>
      <span className={styles.barLine}>
        <span className={styles.barLabel}>Tarn</span>
        <span className={styles.track}>
          <span
            className={m.dearer ? styles.barDear : styles.barTarn}
            style={{ width: width(m.tarn) }}
          />
        </span>
        <span className={styles.gas}>{formatGas(m.tarn)}</span>
      </span>
      {m.baseline ? (
        <span className={styles.barLine}>
          <span className={styles.barLabel} title={m.baseline.name}>
            {m.baseline.name}
          </span>
          <span className={styles.track}>
            <span className={styles.barBase} style={{ width: width(m.baseline.gas) }} />
          </span>
          <span className={styles.gas}>{formatGas(m.baseline.gas)}</span>
        </span>
      ) : (
        <span className={styles.barLine}>
          <span className={styles.barLabel}>Baseline</span>
          <span className={styles.noBaseline}>none recorded</span>
          <span className={styles.gas} />
        </span>
      )}
    </span>
  )
}

function Delta({ measurement: m }: { measurement: Measurement }) {
  if (!m.delta) return <span className={styles.delta} data-kind="none" />
  const kind = m.dearer ? 'dearer' : 'saving'
  return (
    <span className={styles.delta} data-kind={kind}>
      {m.delta}
    </span>
  )
}
