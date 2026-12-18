// The eleven verified benchmarks, as recorded in the repository's
// `README.md` and `benchmarks/README.md`. Every figure here is copied from
// those tables: change them there first, then here. Percentages are the
// ones the README states, not recomputed.
//
// Execution gas excludes transaction base and calldata charges. Runtime
// sizes exclude creation code.

export type Category = 'defi' | 'zk' | 'pq' | 'storage'

export const categories: { id: Category | 'all'; label: string }[] = [
  { id: 'all', label: 'All' },
  { id: 'defi', label: 'DeFi' },
  { id: 'zk', label: 'ZK' },
  { id: 'pq', label: 'Post-Quantum' },
  { id: 'storage', label: 'Storage & ECDSA' },
]

export type Measurement = {
  /** What was measured, when a benchmark reports more than one figure. */
  label: string
  tarn: number
  /** Absent when the README records no baseline for this figure. */
  baseline?: { name: string; gas: number }
  /** Signed percentage against the baseline, as stated in the README. */
  delta?: string
  /** True when Tarn uses more gas than the baseline. */
  dearer?: boolean
}

export type Benchmark = {
  id: string
  name: string
  fixture: string
  category: Category
  /** The first measurement is the headline comparison. */
  measurements: [Measurement, ...Measurement[]]
  runtime: string
  proofModules: string
  forge: string
  /** Costs and caveats that belong beside the headline number. */
  tradeoffs: string[]
  note: string
  href: string
  source: string
}

const repo = 'https://github.com/sm-stack/tarn/tree/main/benchmarks'

export const benchmarks: Benchmark[] = [
  {
    id: 'curve-stableswap',
    name: 'Curve StableSwap-NG Math',
    fixture: '13 fixtures · get_D, get_y, get_y_D on 2-, 3- and 4-coin pools plus exp',
    category: 'defi',
    measurements: [
      {
        label: '13 fixtures, total',
        tarn: 35_626,
        baseline: { name: 'Solidity 0.8.30 via-IR', gas: 74_150 },
        delta: '−52.0%',
      },
      {
        label: 'Nine pool calls',
        tarn: 33_990,
        baseline: { name: 'Solidity 0.8.30 via-IR', gas: 71_782 },
        delta: '−40.1% to −55.7% per call',
      },
      {
        label: 'Four exp calls',
        tarn: 1_636,
        baseline: { name: 'Solidity 0.8.30 via-IR', gas: 2_368 },
      },
    ],
    runtime: '2,272 B (Solidity 2,825 B)',
    proofModules: '11',
    forge: '14/14 · 5 × 512 = 2,560 fuzz runs',
    tradeoffs: [],
    note: 'Agreement with Solidity is tested. The theorem does not establish convergence of the real-valued equations or equivalence to an upstream deployment.',
    href: '/benchmarks/curve-stableswap',
    source: `${repo}/curve-stableswap`,
  },
  {
    id: 'airbender',
    name: 'Airbender v3',
    fixture: 'ethproofs_soundcalc · one 109,268 B registry proof',
    category: 'zk',
    measurements: [
      {
        label: 'Wrapped call',
        tarn: 3_219_073,
        baseline: { name: 'ZKsync published Yul verifier', gas: 3_656_477 },
        delta: '−11.96%',
      },
      {
        label: 'Raw call',
        tarn: 3_056_812,
        baseline: { name: 'ZKsync published Yul verifier', gas: 3_656_477 },
        delta: '−16.40%',
      },
    ],
    runtime: '43,045 B across 2 contracts (raw) · 43,635 B with the adapter',
    proofModules: '133',
    forge: '54/54',
    tradeoffs: [
      'Wrapped −11.96% is the like-for-like figure. Raw −16.40% omits the 590 B adapter and the first registry mark.',
      'The adapter and the registry mark sit outside the raw theorem.',
    ],
    note: 'The wrapped call includes the 590 B IVerificationRegistry adapter and the first registry mark.',
    href: '/benchmarks/zk-verifiers',
    source: `${repo}/airbender`,
  },
  {
    id: 'ziren',
    name: 'Ziren STARK',
    fixture: 'CompactShrink · one 206 KB proof in both encodings',
    category: 'zk',
    measurements: [
      {
        label: 'Raw',
        tarn: 9_508_168,
        baseline: { name: 'OPSuccinct', gas: 10_580_055 },
        delta: '−10.13%',
      },
      {
        label: 'Mode 3',
        tarn: 9_811_299,
        baseline: { name: 'OPSuccinct', gas: 10_790_610 },
        delta: '−9.08%',
      },
    ],
    runtime: '47,046 B across 2 contracts · 48,031 B with the Mode 3 wrapper',
    proofModules: '261',
    forge: '5/5',
    tradeoffs: ['The 985 B ZeroRuns Solidity wrapper used by Mode 3 lies outside the raw theorem.'],
    note: 'Raw deployment costs 10,225,296 gas for Tarn and 144,547,894 for OPSuccinct, which uses 48 satellites.',
    href: '/benchmarks/zk-verifiers',
    source: `${repo}/ziren`,
  },
  {
    id: 'zklighter',
    name: 'Lighter BLS12-381 PLONK',
    fixture: 'Batches 293213 and 293211 · Ethereum and GitHub keys',
    category: 'zk',
    measurements: [
      {
        label: 'Batch verification',
        tarn: 354_160,
        baseline: { name: 'Solidity', gas: 357_074 },
        delta: '−0.82%',
      },
    ],
    runtime: '10,281 B (Solidity 8,073 B)',
    proofModules: '55 per key',
    forge: '12/12',
    tradeoffs: [
      'Precompiles take 95.2% of execution gas for batch 293213, so little is left to optimize.',
      'Runtime is 10,281 B against 8,073 B for Solidity.',
    ],
    note: 'Both proofs pass with the Ethereum mainnet key and fail with the GitHub key, matching the Solidity builds.',
    href: '/benchmarks/zk-verifiers',
    source: `${repo}/zklighter`,
  },
  {
    id: 'lean-sphincs-144',
    name: 'leanSPHINCS-144',
    fixture: 'key0_0',
    category: 'pq',
    measurements: [
      {
        label: 'key0_0',
        tarn: 70_642,
        baseline: { name: 'Official Solidity', gas: 81_822 },
        delta: '−13.7%',
      },
      {
        label: 'key0_0 against hand-tuned code',
        tarn: 70_642,
        baseline: { name: 'ZeroDev, hand-tuned', gas: 70_681 },
        delta: '39 gas below',
      },
    ],
    runtime: '21,690 B',
    proofModules: '219',
    forge: '4/4',
    tradeoffs: ['The ZeroDev comparison holds for the valid key0_0 call. Malformed inputs can change the ranking.'],
    note: 'The Lean source is used as written. The kat fixture used 70,629 gas.',
    href: '/benchmarks/pqc-and-crypto',
    source: `${repo}/lean-sphincs-144`,
  },
  {
    id: 'lean-sphincs-160',
    name: 'leanSPHINCS-160',
    fixture: 'key0_0 · 37 vectors · 552,000 single-bit mutations',
    category: 'pq',
    measurements: [
      {
        label: 'Ten valid calls, mean',
        tarn: 79_203.9,
        baseline: { name: 'Solidity', gas: 90_019.8 },
        delta: '−12.0%',
      },
      { label: 'key0_0', tarn: 79_193 },
    ],
    runtime: '24,558 B',
    proofModules: '190',
    forge: '12/12',
    tradeoffs: [
      'Only 18 B remain under the EIP-170 limit of 24,576 B.',
      'Solidity rejected bad checksums more cheaply by exiting early.',
    ],
    note: 'A soundness bridge proves that returning one implies valid ABI input and upstream acceptance for calls with matching oracles.',
    href: '/benchmarks/pqc-and-crypto',
    source: `${repo}/lean-sphincs-160`,
  },
  {
    id: 'mldsa',
    name: 'ML-DSA-44',
    fixture: 'seed · 100 known-answer tests',
    category: 'pq',
    measurements: [
      {
        label: '100 KATs, total',
        tarn: 160_591_095,
        baseline: { name: 'Fireblocks', gas: 172_581_722 },
        delta: '−6.95%',
      },
      {
        label: 'Seed call, adapted',
        tarn: 1_131_367,
        baseline: { name: 'Fireblocks', gas: 1_217_945 },
        delta: '86,578 gas saved',
      },
      { label: 'Seed call, kernel only', tarn: 1_124_853 },
    ],
    runtime: '19,843 B kernel',
    proofModules: '38',
    forge: '15/15',
    tradeoffs: ['The adapted figures include a separate 483 B Solidity adapter that lies outside the theorem.'],
    note: 'Tarn used less gas on 100 of 100 KATs. Both implementations use prepared keys. Measurements exclude registration, key preparation and deployment.',
    href: '/benchmarks/pqc-and-crypto',
    source: `${repo}/mldsa`,
  },
  {
    id: 'falcon512',
    name: 'Falcon-512',
    fixture: 'ETHFALCON KAT 16 · Keccak-CTR',
    category: 'pq',
    measurements: [
      { label: 'KAT 16', tarn: 827_495 },
      { label: '100 KATs, mean', tarn: 829_083.15 },
    ],
    runtime: '4,675 B',
    proofModules: '10',
    forge: '3/3',
    tradeoffs: ['No baseline is recorded for this benchmark, so it carries no saving.'],
    note: 'Uses a prepared key and ETHFALCON’s Keccak-CTR variant. Coverage includes 5,000 differential cases, and all 512 noncanonical keys reverted.',
    href: '/benchmarks/pqc-and-crypto',
    source: `${repo}/falcon512`,
  },
  {
    id: 'lean-xmss',
    name: 'leanXMSS',
    fixture: 'leanVM known-answer vector',
    category: 'pq',
    measurements: [
      {
        label: 'Against generated Yul',
        tarn: 13_137,
        baseline: { name: 'EF Yul', gas: 14_563 },
        delta: '−9.79%',
      },
      {
        label: 'Against sys-asm',
        tarn: 13_137,
        baseline: { name: 'sys-asm', gas: 17_920 },
        delta: '−26.69%',
      },
      {
        label: 'Against Solidity loops',
        tarn: 13_137,
        baseline: { name: 'Solidity', gas: 236_633 },
        delta: '−94.45%',
      },
    ],
    runtime: '7,940 B (sys-asm 702 B · Solidity 2,724 B)',
    proofModules: '62',
    forge: '2/2',
    tradeoffs: ['The 7,940 B runtime is larger than sys-asm (702 B) and Solidity (2,724 B).'],
    note: 'All runtimes receive identical, selectorless calldata.',
    href: '/benchmarks/pqc-and-crypto',
    source: `${repo}/lean-xmss`,
  },
  {
    id: 'broadcaster',
    name: 'Broadcaster',
    fixture: 'Mainnet slot 2 · storage proof against a supplied block hash',
    category: 'storage',
    measurements: [
      {
        label: 'Slot 2',
        tarn: 191_844,
        baseline: { name: 'Solidity', gas: 796_502 },
        delta: '−75.9%',
      },
      { label: 'Slot 5', tarn: 191_425 },
    ],
    runtime: '3,629 B',
    proofModules: '35',
    forge: '3/3',
    tradeoffs: ['Five expected differences from Solidity cover one inline proof and four malformed encodings.'],
    note: 'Solidity used 4.15× as much gas. The 45 vectors ran on Lean, Anvil and revm.',
    href: '/benchmarks/pqc-and-crypto',
    source: `${repo}/broadcaster`,
  },
  {
    id: 'nitro-p384',
    name: 'Nitro P-384',
    fixture: '5 signatures · ECDSA over P-384',
    category: 'storage',
    measurements: [
      {
        label: 'Hinted · ~2.77M per signature',
        tarn: 13_866_000,
        baseline: { name: 'Base Solidity', gas: 24_749_459 },
        delta: '−43.97%',
      },
      {
        label: 'Jacobian · ~5.44M per signature',
        tarn: 27_183_950,
        baseline: { name: 'Base Solidity', gas: 24_749_459 },
        delta: '+9.84%',
        dearer: true,
      },
    ],
    runtime: '4,017 B hinted · 4,896 B Jacobian',
    proofModules: '33 hinted · 32 Jacobian',
    forge: '18/18 combined',
    tradeoffs: [
      'Jacobian needs no hints and uses +9.84% execution gas against Base for −98.15% calldata.',
      'Hinted consumes off-chain inverses supplied in calldata.',
    ],
    note: 'Which variant is cheaper depends on how the calling application pays for data.',
    href: '/benchmarks/pqc-and-crypto',
    source: `${repo}/nitro-p384`,
  },
]

export const formatGas = (gas: number) =>
  gas.toLocaleString('en-US', { maximumFractionDigits: 2 })
