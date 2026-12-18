import { outside, pinnedFiles } from './data/tcb'
import styles from './TcbCard.module.css'

export function TcbCard() {
  return (
    <section className={styles.root} data-tarn aria-label="Trusted computing base">
      <p>
        Four core semantic files (~1,500 lines total) define calls, outcomes, and EVM execution.
        The fifth file, <code>Check.lean</code>, is the checker proved sound against them.{' '}
        <code>tarn audit</code> pins all five files and enforces exact axioms{' '}
        <code>[propext, Quot.sound]</code>.
      </p>
      <table aria-label="Pinned TCB files">
        <thead>
          <tr>
            <th scope="col">File</th>
            <th scope="col">Role</th>
          </tr>
        </thead>
        <tbody>
          {pinnedFiles.map((f) => (
            <tr key={f.file} data-layer={f.layer}>
              <th scope="row">{f.file}</th>
              <td>{f.role}</td>
            </tr>
          ))}
        </tbody>
      </table>

      <details className={styles.outside}>
        <summary>Outside the trust boundary</summary>
        <p>
          A bug in these components can stop a build from proving. It cannot certify wrong bytecode.
        </p>
        <dl>
          {outside.map((o) => (
            <div key={o.name}>
              <dt>
                {o.name} <code>{o.where}</code>
              </dt>
              <dd>{o.why}</dd>
            </div>
          ))}
        </dl>
      </details>
    </section>
  )
}
