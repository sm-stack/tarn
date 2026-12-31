'use client'

// The four stages between a Lean contract and `Verified.bytecode`, with
// the trust each one asks for. The optimizer is drawn as untrusted and
// the last stage as the pinned boundary, because that split is the point
// of the design: a search finds the bytes, and a proved checker in Lean
// decides whether they are accepted.

import { type ReactNode, useId, useState } from 'react'
import styles from './PipelineDiagram.module.css'

type Stage = {
  id: string
  title: string
  node: string
  trustLabel: string
  /** Shown beside the title. */
  count?: string
  /** References for the selected stage. */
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
    title: 'Lean contract',
    node: 'Lean contract',
    trustLabel: 'Specification',
    parts: [
      <code key="a">import Tarn</code>,
      <>
        <code>contract</code> · <code>tarn_do</code>
      </>,
      <>
        Optional <code>tarn_spec</code>
      </>,
    ],
    summary: (
      <>
        A contract lists Lean methods graded <code>Pure</code>, <code>View</code> or <code>Tx</code>.
        The theorem at the end of the pipeline relates the runtime to this entry.
      </>
    ),
    points: [
      <>
        <code>tarn_do</code> gives loops, branches, <code>require!</code> and checked{' '}
        <code>U256</code> arithmetic.
      </>,
      <>
        <code>tarn_spec</code> proves properties of the same function, such as <code>Succeeds</code>{' '}
        or <code>Refines</code>.
      </>,
      <>Whether the function implements your protocol is yours to establish.</>,
    ],
    emits: 'entry',
  },
  {
    id: 'frontend',
    title: 'Frontend and single IR',
    node: 'Frontend + IR',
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
        The reader proves that standard <code>do</code> and its <code>Tarn.Core</code> form agree. It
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
        <code>tarn audit --expanded</code>.
      </>,
      <>One IR serves scalar and array code. No compiler option selects it.</>,
    ],
    emits: 'kernel graph',
  },
  {
    id: 'optimizer',
    title: 'Rust optimizer',
    node: 'Rust optimizer',
    trustLabel: 'Untrusted',
    parts: [
      <>Profile-guided layout</>,
      <>Beam stack scheduling</>,
      <>
        <code>CLZ</code> · <code>PUSH0</code> · direct <code>JUMPI</code>
      </>,
    ],
    summary: (
      <>
        The optimizer searches for a cheap layout and emits bytecode with a witness. A bug here can
        prevent a proof from succeeding. Only the Lean kernel can certify the result.
      </>
    ),
    points: [
      <>
        <code>[[profile]]</code> and <code>[[test]]</code> inputs drive layout selection, measured in
        revm.
      </>,
      <>A beam search over stack layouts picks the DUP, SWAP and PUSH sequences.</>,
      <>
        Uses <code>CLZ</code> and direct conditional jumps where they are cheaper than standard
        sequences.
      </>,
    ],
    emits: 'bytes + witness',
  },
  {
    id: 'kernel',
    title: 'Two-Tier Minimal TCB',
    node: 'Lean kernel',
    trustLabel: 'Pinned checker',
    count: '13 Tier 1 files (1,863 LOC)',
    parts: [
      <>
        <code>Machine</code> · <code>Tx/Tree</code> · <code>Lang</code> · <code>Plain</code> ·{' '}
        <code>Core</code> · <code>Tx/*</code>
      </>,
      <>Lean 4.36 kernel</>,
      <code key="c">[propext, Quot.sound]</code>,
    ],
    summary: (
      <>
        A checker written in Lean and proved sound once checks the witness for the chosen bytes.
        <code>Tx/Obligation.lean</code> shards large proofs automatically, and Lean’s kernel
        evaluates every obligation with <code>decide +kernel</code>.
      </>
    ),
    points: [
      <>
        <code>tarn audit</code> verifies all 105 SHA-256 pins (13 Tier 1 core files, 12 Tier 2
        optional spec/library files, 2 proved integrity files, 78 hash-only files).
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
  const stage = stages.find((s) => s.id === active)!
  const id = useId()

  return (
    <figure className={styles.root} data-tarn>
      <div className={styles.diagram} role="group" aria-label="Inspect a translation stage">
        <div className={styles.refinement}>
          <span>IR refinement proof</span>
          <Arrow />
        </div>
        {stages.map((s) => (
          <div className={styles.stage} key={s.id}>
            <button
              type="button"
              data-stage={s.id}
              aria-pressed={s.id === active}
              aria-controls={id}
              onClick={() => setActive(s.id)}
            >
              {s.node}
              <span>{s.trustLabel}</span>
            </button>
            {s.emits && (
              <div className={styles.edge}>
                <span>{s.emits}</span>
                <Arrow />
              </div>
            )}
          </div>
        ))}
        <div className={styles.equivalence}>
          <span>Verified.bytecode</span>
        </div>
      </div>

      <div id={id} className={styles.panel} aria-live="polite">
        <div>
          <strong>
            {stage.title}
            {stage.count && ` · ${stage.count}`}
          </strong>
          <p>{stage.summary}</p>
        </div>
        <ul>
          {stage.points.map((p, i) => (
            <li key={i}>{p}</li>
          ))}
        </ul>
        <div className={styles.parts}>
          {stage.parts.map((p, i) => (
            <span key={i}>{p}</span>
          ))}
        </div>
      </div>
      <figcaption className={styles.result}>
        <code>∀ cd own, Tarn.EVM.Runs cd own Verified.code (Tarn.EVM.ended own (Tarn.Outcome.of (entry cd.toCall)))</code>
        <span>
          Axioms <code>[propext, Quot.sound]</code>
        </span>
      </figcaption>
    </figure>
  )
}

function Arrow() {
  return (
    <svg aria-hidden="true" width="8" height="10" viewBox="0 0 8 10" fill="currentColor">
      <path d="M0 0 8 5 0 10Z" />
    </svg>
  )
}
