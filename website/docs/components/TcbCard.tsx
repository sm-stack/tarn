import { outside, pinnedFiles } from './data/tcb'
import styles from './TcbCard.module.css'

const coreLines = pinnedFiles.filter((f) => f.layer === 'core').reduce((sum, f) => sum + f.lines, 0)

export function TcbCard() {
  return (
    <section className={styles.root} data-tarn aria-label="Trusted computing base">
      <p>
        Four files define the Core Semantic TCB ({coreLines.toLocaleString('en-US')} lines), and{' '}
        <code>Check.lean</code> is the checker proved sound against them. <code>tarn audit</code>{' '}
        pins all five files and requires exact axioms <code>[propext, Quot.sound]</code>.
      </p>
      <table aria-label="Pinned TCB files">
        <thead>
          <tr>
            <th scope="col">File</th>
            <th scope="col">Lines</th>
            <th scope="col">Role</th>
          </tr>
        </thead>
        <tbody>
          {pinnedFiles.map((f) => (
            <tr key={f.file} data-layer={f.layer}>
              <th scope="row">{f.file}</th>
              <td>{f.lines.toLocaleString('en-US')}</td>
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
