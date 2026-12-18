// Layout slots. Vocs renders `Footer` beneath every page.

import { TarnMark } from '../components/TarnMark'
import styles from '../components/Footer.module.css'

const repo = 'https://github.com/sm-stack/tarn'

export function Footer() {
  return (
    <div className={styles.footer} data-tarn>
      <span className={styles.brand}>
        <TarnMark className={styles.mark} />
        Tarn
      </span>
      <span className={styles.license}>
        Available under <a href={`${repo}/blob/main/LICENSE-MIT`}>MIT</a> or{' '}
        <a href={`${repo}/blob/main/LICENSE-APACHE`}>Apache-2.0</a>, at your option.
      </span>
      <a className={styles.source} href={repo}>
        GitHub
      </a>
    </div>
  )
}

// Unused slots. Vocs reads all three names from this module, so stating
// them keeps the build log free of undefined-import warnings.
export const OutlineFooter = undefined
export const SidebarHeader = undefined
