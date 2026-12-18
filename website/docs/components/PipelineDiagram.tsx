'use client'

// The four stages between a Lean contract and `Verified.bytecode`, with
// the trust each one asks for. The optimizer is drawn as untrusted and
// the last stage as the pinned boundary, because that split is the point
// of the design: a search finds the bytes, and a proved checker in Lean
// decides whether they are accepted.

import { type ReactNode, useState } from 'react'
import styles from './PipelineDiagram.module.css'

type Trust = 'yours' | 'checked' | 'untrusted' | 'pinned'

type Stage = {
  id: string
  step: string
  title: string
  trust: Trust
  trustLabel: string
  /** Shown beside the title. */
  count?: string
  /** Shown on the card. */
  parts: ReactNode[]
  /** Shown in the detail panel. */
  summary: ReactNode
  points: ReactNode[]
  /** What leaves this stage for the next one. */
  emits?: string
}

const stages: Stage[] = [
  {
    id: 'source',
    step: '01',
    title: 'Lean contract',
    trust: 'yours',
    trustLabel: 'You write and review',
    parts: [
      <code key="a">import Tarn.Prelude</code>,
      <>
        <code>@[external]</code> · <code>tarn_do</code>
      </>,
      <>
        Optional <code>Tarn.Spec</code> · <code>vcgen</code>
      </>,
    ],
    summary: (
      <>
        A contract is an ordinary Lean function that returns a <code>View</code>. The theorem at
        the end of the pipeline is stated about this function, so it is the specification.
      </>
    ),
    points: [
      <>
        <code>tarn_do</code> gives loops, branches, <code>require!</code> and checked{' '}
        <code>U256</code> arithmetic.
      </>,
      <>
        <code>Tarn.Spec</code> proves properties of the same function, such as{' '}
        <code>Succeeds</code> or <code>Refines</code>.
      </>,
      <>Whether the function implements your protocol is yours to establish.</>,
    ],
    emits: 'elaborated entry',
  },
  {
    id: 'frontend',
    step: '02',
    title: 'Frontend and single IR',
    trust: 'checked',
    trustLabel: 'Checked in Lean',
    parts: [
      <>
        <code>Core</code> → <code>Ap</code>
      </>,
      <>
        Verified <code>ApPass</code> rewrites
      </>,
      <>Kernel graph</>,
    ],
    summary: (
      <>
        The frontend expands <code>tarn_do</code> into <code>Tarn.Core</code> operations. The reader
        builds an array program, <code>Ap</code>, and proves its interpreter equation against the
        function you wrote.
      </>
    ),
    points: [
      <>
        <code>ApPass</code> rewrites are checked, so the graph handed on still means the source.
      </>,
      <>
        Macros and elaborators sit outside the Core Semantic TCB. Read their output with{' '}
        <code>tarn inspect --expanded</code>.
      </>,
      <>One IR serves scalar and array code. No compiler option selects it.</>,
    ],
    emits: 'kernel graph',
  },
  {
    id: 'optimizer',
    step: '03',
    title: 'Rust optimizer',
    trust: 'untrusted',
    trustLabel: 'Untrusted',
    parts: [
      <>Profile-guided layout</>,
      <>Beam stack scheduling</>,
      <>
        <code>DUPN</code> · <code>SWAPN</code> · <code>CLZ</code> · direct <code>JUMPI</code>
      </>,
    ],
    summary: (
      <>
        The optimizer searches for a cheap layout and emits bytecode with a witness. It has no
        authority to certify its own output: a bug here can stop a proof from succeeding, and
        nothing more.
      </>
    ),
    points: [
      <>
        <code>[[bench]]</code> and <code>[[test]]</code> inputs drive layout selection, measured in
        revm.
      </>,
      <>A beam search over stack layouts picks the DUP, SWAP and PUSH sequences.</>,
      <>
        Newer opcodes are used where they are cheaper: <code>DUPN</code>, <code>SWAPN</code> and{' '}
        <code>CLZ</code>.
      </>,
    ],
    emits: 'bytes + witness',
  },
  {
    id: 'kernel',
    step: '04',
    title: 'Core Semantic TCB',
    trust: 'pinned',
    trustLabel: 'Pinned trust boundary',
    count: '5 files',
    parts: [
      <>
        <code>Evm</code> · <code>Lang</code> · <code>Plain</code> · <code>Core</code> ·{' '}
        <code>Check</code>
      </>,
      <>Lean 4.36 kernel</>,
      <code key="c">[propext, Quot.sound]</code>,
    ],
    summary: (
      <>
        A checker written in Lean and proved sound once checks the witness for the chosen bytes.
        Lean’s kernel evaluates it, segment by segment, with <code>decide +kernel</code>.
      </>
    ),
    points: [
      <>
        <code>tarn audit</code> pins the SHA-256 of all five files to the CLI build.
      </>,
      <>
        The compilation theorem depends on exactly <code>[propext, Quot.sound]</code>. No{' '}
        <code>sorry</code>, no <code>native_decide</code>.
      </>,
      <>The model is gasless: gas sufficiency and memory bounds are outside the theorem.</>,
    ],
  },
]

export function PipelineDiagram() {
  const [active, setActive] = useState('optimizer')
  const stage = stages.find((s) => s.id === active) ?? stages[0]!

  return (
    <figure className={styles.root} data-tarn>
      <div className={styles.track} role="tablist" aria-label="Compilation pipeline">
        {stages.map((s) => (
          <button
            key={s.id}
            type="button"
            role="tab"
            id={`pipeline-tab-${s.id}`}
            aria-selected={s.id === active}
            aria-controls="pipeline-panel"
            className={styles.stage}
            data-trust={s.trust}
            onClick={() => setActive(s.id)}
            onMouseEnter={() => setActive(s.id)}
            onFocus={() => setActive(s.id)}
          >
            <span className={styles.stageHead}>
              <span className={styles.badge}>{s.trustLabel}</span>
              <span className={styles.step}>{s.step}</span>
            </span>
            <span className={styles.title}>
              {s.title}
              {s.count && <span className={styles.count}>{s.count}</span>}
            </span>
            <span className={styles.parts}>
              {s.parts.map((p, i) => (
                // biome-ignore lint/suspicious/noArrayIndexKey: fixed list
                <span key={i} className={styles.part}>
                  {p}
                </span>
              ))}
            </span>
            {s.emits && (
              <>
                <span className={styles.emits}>
                  <span className={styles.emitsWord}>emits</span> {s.emits}
                </span>
                <svg className={styles.arrow} viewBox="0 0 24 12" aria-hidden="true">
                  <path d="M0 6h21m-5-4.5L21 6l-5 4.5" fill="none" stroke="currentColor" />
                </svg>
              </>
            )}
            {!s.emits && (
              <span className={styles.emits}>
                <span className={styles.emitsWord}>proves</span> Verified.bytecode
              </span>
            )}
          </button>
        ))}
      </div>

      <div
        id="pipeline-panel"
        role="tabpanel"
        aria-labelledby={`pipeline-tab-${stage.id}`}
        className={styles.panel}
        data-trust={stage.trust}
      >
        <p className={styles.summary}>{stage.summary}</p>
        <ul className={styles.points}>
          {stage.points.map((p, i) => (
            // biome-ignore lint/suspicious/noArrayIndexKey: fixed list
            <li key={i}>{p}</li>
          ))}
        </ul>
      </div>

      <figcaption className={styles.result}>
        <span className={styles.resultLabel}>
          <svg viewBox="0 0 16 16" aria-hidden="true">
            <path d="m3.5 8.5 3 3 6-7" fill="none" stroke="currentColor" strokeWidth="1.6" />
          </svg>
          Verified.bytecode
        </span>
        <code className={styles.theorem}>
          ∀ cd, Tarn.Runs cd Verified.code (Tarn.Outcome.of (entry cd))
        </code>
        <span className={styles.axioms}>[propext, Quot.sound]</span>
      </figcaption>
    </figure>
  )
}
