import { coreFiles, outside, pinnedFiles } from './data/tcb'
import styles from './TcbCard.module.css'

export function TcbCard() {
  return (
    <section className={styles.root} data-tarn aria-label="Trusted computing base">
      <p>
        Zero compiler or optimizer code sits in the TCB. At Level 1, four core semantic files
        (1,000 lines total) define EVM execution and pure primitives, plus 148-line{' '}
        <code>SolidityABI.lean</code> for canonical ABI calls and 49-line{' '}
        <code>DynamicReturnDef.lean</code> when returning dynamic slices. Attach a{' '}
        <code>Tarn.Spec</code> (Level 2) to drop the frontend library out of the theorem, or
        compose with EthLib (Level 3) to drop <code>Evm.lean</code> too.
      </p>
      <table aria-label="Core semantic TCB files">
        <thead>
          <tr>
            <th scope="col">File</th>
            <th scope="col">Role</th>
          </tr>
        </thead>
        <tbody>
          {coreFiles.map((f) => (
            <tr key={f.file} data-layer={f.layer}>
              <th scope="row">{f.file}</th>
              <td>{f.role}</td>
            </tr>
          ))}
        </tbody>
      </table>

      <details className={styles.outside}>
        <summary>All {pinnedFiles.length} SHA-256 pinned files checked by tarn audit</summary>
        <p>
          <code>tarn audit</code> pins all {pinnedFiles.length} files under{' '}
          <code>formal/Tarn/</code> (7 core/IR/checker files with token scanning plus 20 pinned
          Surface and ABI stdlib files audited once per version) and enforces exact axioms{' '}
          <code>[propext, Quot.sound]</code>.
        </p>
        <table aria-label="All pinned files">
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
      </details>

      <details className={styles.outside}>
        <summary>Outside the trust boundary</summary>
        <p>
          A bug in any of these components can reject a build. It cannot certify wrong bytecode.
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
