// Building blocks of the landing page: the hero, the figure strip, the
// value cards and the section frame around the interactive components.
// They hold layout and copy only. Anything with state lives in its own
// client component, so these render on the server.

import type { ReactNode } from 'react'
import { Link } from 'vocs'
import styles from './Landing.module.css'
import { TarnMark } from './TarnMark'

const repo = 'https://github.com/sm-stack/tarn'

export function LandingPage({ children }: { children: ReactNode }) {
  return (
    <div className={styles.page} data-tarn>
      {children}
    </div>
  )
}

export function Hero() {
  return (
    <header className={styles.hero}>
      <div className={styles.waterline} aria-hidden="true" />
      <TarnMark className={styles.mark} />
      <p className={styles.eyebrow}>
        <span>Lean 4</span>
        <svg viewBox="0 0 24 12" aria-hidden="true">
          <path d="M0 6h21m-5-4.5L21 6l-5 4.5" fill="none" stroke="currentColor" />
        </svg>
        <span>EVM bytecode</span>
        <i />
        <span>translation validated</span>
      </p>
      <h1 className={styles.headline}>
        Optimized EVM bytecode,
        <br />
        <em>proved</em> against your Lean source.
      </h1>
      <p className={styles.subtitle}>
        Tarn is a formally verified optimizing compiler from Lean 4 to EVM bytecode. Every build
        returns the runtime and a Lean theorem that those exact bytes implement your function, for
        every call.
      </p>
      <div className={styles.actions}>
        <Link to="/getting-started/overview" className={styles.primary}>
          Get Started
          <svg viewBox="0 0 16 16" aria-hidden="true">
            <path d="M3 8h9m-3.5-3.5L12 8l-3.5 3.5" fill="none" stroke="currentColor" strokeWidth="1.5" />
          </svg>
        </Link>
        <Link to="/benchmarks/overview" className={styles.secondary}>
          Explore Benchmarks
        </Link>
        <a href={repo} className={styles.ghost} target="_blank" rel="noreferrer">
          GitHub ↗
        </a>
      </div>
    </header>
  )
}

const figures: { value: string; label: ReactNode }[] = [
  {
    value: '−52.0%',
    label: (
      <>
        gas against Solidity <code>--via-ir</code> on Curve StableSwap-NG math
      </>
    ),
  },
  { value: '11', label: <>verified benchmarks, each replayed by a fresh kernel</> },
  {
    value: '5',
    label: (
      <>
        files pinned by <code>tarn audit</code>, 1,529 lines of core semantics
      </>
    ),
  },
  {
    value: '2',
    label: (
      <>
        axioms in the compilation theorem: <code>propext</code>, <code>Quot.sound</code>
      </>
    ),
  },
]

export function Figures() {
  return (
    <dl className={styles.figures}>
      {figures.map((f) => (
        <div key={f.value} className={styles.figure}>
          <dt>{f.value}</dt>
          <dd>{f.label}</dd>
        </div>
      ))}
    </dl>
  )
}

const values: { title: string; body: ReactNode; to: string; cta: string; icon: ReactNode }[] = [
  {
    title: 'Cheaper than solc --via-ir',
    body: (
      <>
        Curve StableSwap-NG math runs in 35,626 gas against 74,150 for Solidity 0.8.30 via-IR, in
        a runtime 553 B smaller. The optimizer searches layouts against your own calls.
      </>
    ),
    to: '/benchmarks/curve-stableswap',
    cta: 'See the comparison',
    icon: <path d="M3 17.5h18M6 14V9m4 5V5m4 9v-3m4 3V7" />,
  },
  {
    title: 'Untrusted optimizer, pinned 5-file TCB',
    body: (
      <>
        A Rust search picks the bytes. A checker written in Lean and proved sound once decides
        whether they are accepted. <code>tarn audit</code> pins five files by SHA-256.
      </>
    ),
    to: '/verification/tcb-and-axioms',
    cta: 'Read the trust boundary',
    icon: <path d="M12 3 4.5 6v5.5c0 4.2 3 7.6 7.5 9.5 4.5-1.9 7.5-5.3 7.5-9.5V6L12 3Zm-3 9 2.2 2.2L15.5 10" />,
  },
  {
    title: 'Full-stack proofs with Tarn.Spec',
    body: (
      <>
        Prove a property of your contract with <code>vcgen</code>, then carry it to the deployed
        bytes through <code>Verified.bytecode</code>. Source to runtime, one theorem chain.
      </>
    ),
    to: '/verification/tarn-spec',
    cta: 'Prove a contract spec',
    icon: <path d="M5 5h9l5 5v9H5V5Zm9 0v5h5M8.5 14.5l2 2 4-4.5" />,
  },
  {
    title: 'Real production benchmarks',
    body: (
      <>
        Eleven verifiers and math kernels: Curve StableSwap-NG, Airbender, Ziren, ML-DSA-44,
        Falcon-512, leanSPHINCS and P-384. The losing paths are listed beside the winning ones.
      </>
    ),
    to: '/benchmarks/overview',
    cta: 'Browse all eleven',
    icon: <path d="M4 7.5 12 4l8 3.5-8 3.5-8-3.5Zm0 4.5 8 3.5 8-3.5M4 16.5 12 20l8-3.5" />,
  },
]

export function Values() {
  return (
    <ul className={styles.values}>
      {values.map((v) => (
        <li key={v.title}>
          <Link to={v.to} className={styles.value}>
            <svg className={styles.valueIcon} viewBox="0 0 24 24" aria-hidden="true">
              <g fill="none" stroke="currentColor" strokeWidth="1.4" strokeLinejoin="round">
                {v.icon}
              </g>
            </svg>
            <span className={styles.valueTitle}>{v.title}</span>
            <span className={styles.valueBody}>{v.body}</span>
            <span className={styles.valueCta}>
              {v.cta} <span aria-hidden="true">→</span>
            </span>
          </Link>
        </li>
      ))}
    </ul>
  )
}

export function Section(props: {
  kicker: string
  title: ReactNode
  lede?: ReactNode
  children: ReactNode
}) {
  const { kicker, title, lede, children } = props
  return (
    <section className={styles.section}>
      <header className={styles.sectionHead}>
        <p className={styles.kicker}>{kicker}</p>
        <h2 className={styles.sectionTitle}>{title}</h2>
        {lede && <p className={styles.sectionLede}>{lede}</p>}
      </header>
      {children}
    </section>
  )
}

/** Numbered install steps. Each child is a step holding a code fence. */
export function Steps({ children }: { children: ReactNode }) {
  return <ol className={styles.steps}>{children}</ol>
}

/** `note` is plain text, so the Markdown export can read it. Backticks
    mark code, as they do in prose. */
export function Step(props: { title: string; note?: string; children: ReactNode }) {
  const { title, note, children } = props
  return (
    <li className={styles.step}>
      <div className={styles.stepText}>
        <h3>{title}</h3>
        {note && (
          <p>{note.split('`').map((part, i) => (i % 2 ? <code key={i}>{part}</code> : part))}</p>
        )}
      </div>
      <div className={styles.stepCode}>{children}</div>
    </li>
  )
}

export function Scope() {
  return (
    <aside className={styles.scope}>
      <h2>What the theorem covers</h2>
      <p>
        Tarn targets stateless and view contracts today: verifiers and math kernels that other
        contracts call. The theorem is functional equivalence between the runtime and your Lean
        entry under a gasless EVM model. Gas sufficiency, memory bounds and whether the source
        implements your protocol need separate evidence.
      </p>
      <Link to="/reference/limits" className={styles.scopeLink}>
        Current limits and roadmap <span aria-hidden="true">→</span>
      </Link>
    </aside>
  )
}
