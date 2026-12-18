'use client'

import { useId, useState } from 'react'
import { Link } from 'vocs'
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

const filters = categories.map((category) => ({
  ...category,
  count: benchmarks.filter((b) => category.id === 'all' || category.id === b.category).length,
}))

export function BenchmarkChart({
  initial = 'all',
  moreHref,
}: {
  initial?: Filter
  moreHref?: string
}) {
  const [filter, setFilter] = useState<Filter>(initial)
  const [open, setOpen] = useState<string | null>(null)
  const rows = benchmarks.filter((b) => filter === 'all' || b.category === filter)

  return (
    <section className={styles.root} data-tarn aria-label="Verified benchmark gas comparison">
      <header className={styles.toolbar}>
        {moreHref && <h2 data-tarn-title>Gas benchmarks</h2>}
        <div className={styles.filters} role="group" aria-label="Filter by category">
          {filters.map(({ id, label, count }) => (
            <button
              key={id}
              type="button"
              aria-pressed={filter === id}
              onClick={() => {
                setFilter(id)
                setOpen(null)
              }}
            >
              {id === 'pq' ? (
                <>
                  <span className={styles.longLabel}>{label}</span>
                  <abbr title={label}>PQC</abbr>
                </>
              ) : (
                label
              )}
              <sup>{count}</sup>
            </button>
          ))}
        </div>
      </header>

      <table aria-label="Execution gas by benchmark">
        <thead>
          <tr>
            <th scope="col">Benchmark</th>
            <th scope="col" className={styles.workload}>
              Workload
            </th>
            <th scope="col" className={styles.reference}>
              Reference
            </th>
            <th scope="col">
              Baseline<span> gas</span>
            </th>
            <th scope="col">
              Tarn<span> gas</span>
            </th>
            <th scope="col">Change</th>
          </tr>
        </thead>
        {rows.map((b) => (
          <Row
            key={b.id}
            benchmark={b}
            open={open === b.id}
            onToggle={() => setOpen(open === b.id ? null : b.id)}
          />
        ))}
      </table>

      <footer className={styles.footer}>
        <p>
          Execution gas on Osaka excludes transaction base and calldata charges. All eleven builds
          passed fresh kernel replay with <code>leanchecker --fresh</code>. Select a benchmark for
          fixtures, variants and tradeoffs.
        </p>
        {moreHref && <Link to={moreHref}>Methodology and reproduction</Link>}
      </footer>
    </section>
  )
}

function Row({
  benchmark: b,
  open,
  onToggle,
}: {
  benchmark: Benchmark
  open: boolean
  onToggle: () => void
}) {
  const id = useId()
  const [head, ...rest] = b.measurements
  // Keep cost increases alongside the primary comparison even when collapsed.
  const visible = [head, ...rest.filter((m) => m.dearer)]
  const variants = rest.filter((m) => !m.dearer)

  return (
    <tbody data-open={open}>
      {visible.map((m) => (
        <tr key={m.label} className={styles.row}>
          <th scope="row">
            <button
              type="button"
              aria-expanded={open}
              aria-label={visible.length > 1 ? `${b.name} · ${m.label}` : b.name}
              aria-controls={id}
              onClick={onToggle}
            >
              <span aria-hidden>{open ? '−' : '+'}</span>
              {b.name}
              {visible.length > 1 && (
                <span className={styles.variant}> · {m.label.split(' · ')[0]}</span>
              )}
            </button>
            <span className={styles.compact}>
              {m.baseline ? `vs. ${m.baseline.name}` : 'No baseline recorded'}
            </span>
          </th>
          <td className={styles.workload}>{m.label}</td>
          <td className={styles.reference}>{m.baseline?.name ?? 'None recorded'}</td>
          <Gas measurement={m} />
        </tr>
      ))}
      <tr id={id} hidden={!open}>
        <td className={styles.panel} colSpan={6}>
          <div className={styles.details}>
            <div>
              <strong>{b.fixture}</strong>
              <p>{b.note}</p>
              {b.tradeoffs.map((note) => (
                <p key={note}>{note}</p>
              ))}
              <div className={styles.links}>
                <Link to={b.href}>Analysis</Link>
                <Link to={b.source}>Source and fixtures ↗</Link>
              </div>
            </div>
            <dl>
              <dt>Workload</dt>
              <dd>{visible.map((m) => m.label).join(' / ')}</dd>
              <dt>Runtime</dt>
              <dd>{b.runtime}</dd>
              <dt>Proof modules</dt>
              <dd>{b.proofModules}</dd>
              <dt>Forge</dt>
              <dd>{b.forge}</dd>
            </dl>
          </div>
          {variants.length > 0 && (
            <table className={styles.variants} aria-label={`${b.name} additional measurements`}>
              <thead>
                <tr>
                  <th scope="col">Variant</th>
                  <th scope="col">Baseline</th>
                  <th scope="col">Tarn</th>
                  <th scope="col">Change</th>
                </tr>
              </thead>
              <tbody>
                {variants.map((m) => (
                  <tr key={m.label}>
                    <th scope="row">
                      {m.label}
                      {m.baseline && <small>vs. {m.baseline.name}</small>}
                    </th>
                    <Gas measurement={m} />
                  </tr>
                ))}
              </tbody>
            </table>
          )}
        </td>
      </tr>
    </tbody>
  )
}

function Gas({ measurement: m }: { measurement: Measurement }) {
  return (
    <>
      <td className={styles.number}>{m.baseline ? formatGas(m.baseline.gas) : '—'}</td>
      <td className={styles.number}>{formatGas(m.tarn)}</td>
      <td className={styles.number} data-cost={m.dearer}>
        {m.delta ?? '—'}
      </td>
    </>
  )
}
