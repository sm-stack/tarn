'use client'

import { useEffect, useId, useState } from 'react'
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

  // Keep category synchronized across Vocs client-side route transitions
  // between /benchmarks/overview, /curve-stableswap, /zk-verifiers, /pqc-and-crypto, and /contracts.
  useEffect(() => {
    setFilter(initial)
    setOpen(null)
  }, [initial])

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
            <th scope="col" className={styles.reference}>
              Baseline
            </th>
            <th scope="col" className={styles.graphCol}>
              Tarn vs. baseline
            </th>
            <th scope="col">
              Baseline<span> gas</span>
            </th>
            <th scope="col">
              Tarn<span> gas</span>
            </th>
            <th scope="col">Delta</th>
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
          Execution gas (excluding tx base &amp; calldata). Bar scale normalized to baseline = 100%.
          Click any row for variants, tradeoffs, and links to source and upstream baseline repos.
        </p>
        {moreHref && <Link to={moreHref}>Methodology &amp; reproduction</Link>}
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
  const visible = [head, ...rest.filter((m) => m.higherGas)]
  const variants = rest.filter((m) => !m.higherGas)

  return (
    <tbody data-open={open}>
      {visible.map((m) => (
        <tr
          key={m.label}
          className={styles.row}
          onClick={(e) => {
            if ((e.target as HTMLElement).closest('a, button')) return
            onToggle()
          }}
        >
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
                <span className={styles.variant}> · {m.label.split(' (')[0]}</span>
              )}
            </button>
            <span className={styles.subLabel}>
              {b.role} · {m.label}
              {m.baseline && (
                <span className={styles.compactKind}> · {m.baseline.kind}</span>
              )}
            </span>
          </th>
          <td className={styles.reference}>
            {m.baseline ? (
              <div className={styles.refCell}>
                {m.baseline.repoUrl ? (
                  <a href={m.baseline.repoUrl} target="_blank" rel="noreferrer">
                    {m.baseline.name} ↗
                  </a>
                ) : (
                  <span>{m.baseline.name}</span>
                )}
                <span className={styles.kindTag} data-kind={kindCategory(m.baseline.kind)}>
                  {m.baseline.kind}
                </span>
              </div>
            ) : (
              <span className={styles.none}>No baseline</span>
            )}
          </td>
          <td className={styles.graphCol}>
            <GasBar measurement={m} />
          </td>
          <Gas measurement={m} />
        </tr>
      ))}
      <tr id={id} hidden={!open}>
        <td className={styles.panel} colSpan={6}>
          <div className={styles.details}>
            <div>
              <strong>{b.fixture}</strong>
              <p>{b.summary}</p>
              <p>{b.note}</p>
              {b.tradeoffs.map((note) => (
                <p key={note} className={styles.tradeoff}>
                  {note}
                </p>
              ))}
              <div className={styles.links}>
                <Link to={b.href}>Full analysis</Link>
                <a href={b.source} target="_blank" rel="noreferrer">
                  Tarn source ↗
                </a>
                {head.baseline?.repoUrl && (
                  <a href={head.baseline.repoUrl} target="_blank" rel="noreferrer">
                    Upstream baseline ({head.baseline.repoLabel ?? head.baseline.name}) ↗
                  </a>
                )}
              </div>
            </div>
            <dl>
              <dt>Runtime</dt>
              <dd>{b.runtime}</dd>
              {b.proofModules && (
                <>
                  <dt>Proof modules</dt>
                  <dd>{b.proofModules}</dd>
                </>
              )}
              {b.forge && (
                <>
                  <dt>Forge</dt>
                  <dd>{b.forge}</dd>
                </>
              )}
            </dl>
          </div>
          {variants.length > 0 && (
            <table className={styles.variants} aria-label={`${b.name} additional measurements`}>
              <thead>
                <tr>
                  <th scope="col">Variant</th>
                  <th scope="col">Baseline</th>
                  <th scope="col">Tarn</th>
                  <th scope="col">Delta</th>
                </tr>
              </thead>
              <tbody>
                {variants.map((m) => (
                  <tr key={m.label}>
                    <th scope="row">
                      {m.label}
                      {m.baseline && (
                        <small>
                          {m.baseline.repoUrl ? (
                            <a href={m.baseline.repoUrl} target="_blank" rel="noreferrer">
                              {m.baseline.name} ({m.baseline.kind}) ↗
                            </a>
                          ) : (
                            `${m.baseline.name} (${m.baseline.kind})`
                          )}
                        </small>
                      )}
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

function kindCategory(kind: string): 'yul' | 'sol' {
  return kind.includes('Yul') || kind.includes('asm') ? 'yul' : 'sol'
}

function GasBar({ measurement: m }: { measurement: Measurement }) {
  if (!m.baseline || m.baseline.gas === undefined) {
    return <span className={styles.noBar}>-</span>
  }
  const ratio = m.tarn / m.baseline.gas
  // Scale so 100% baseline sits at 85% track width, leaving headroom if any build exceeds baseline.
  const basePos = 85
  const tarnWidth = Math.min(100, Math.max(6, Math.round(ratio * basePos)))
  return (
    <div
      className={styles.barWrap}
      title={`Tarn uses ${(ratio * 100).toFixed(1)}% of ${m.baseline.name} execution gas`}
      aria-hidden="true"
    >
      <div className={styles.barTrack}>
        <span className={styles.baseMark} style={{ left: `${basePos}%` }} />
        <span
          className={styles.barFill}
          data-cost={m.higherGas}
          style={{ width: `${tarnWidth}%` }}
        />
      </div>
    </div>
  )
}

function Gas({ measurement: m }: { measurement: Measurement }) {
  return (
    <>
      <td className={styles.number}>
        {m.baseline?.gas !== undefined ? formatGas(m.baseline.gas) : '-'}
      </td>
      <td className={styles.number}>{formatGas(m.tarn)}</td>
      <td className={styles.number} data-cost={m.higherGas}>
        {m.delta ?? '-'}
      </td>
    </>
  )
}
