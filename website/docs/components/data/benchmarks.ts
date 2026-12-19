// The eleven verified benchmarks, as recorded in the repository's
// `README.md` and `benchmarks/README.md`.
//
// Execution gas excludes transaction base and calldata charges. Runtime
// sizes exclude creation code.

export type Category = 'pq' | 'zk' | 'defi' | 'storage' | 'ecdsa'

export type BaselineKind =
  | 'Solidity'
  | 'Solidity --via-ir'
  | 'Generated Yul'
  | 'Hand-tuned Yul'
  | 'Hand-written asm'

export const categories: { id: Category | 'all'; label: string }[] = [
  { id: 'all', label: 'All' },
  { id: 'pq', label: 'Post-Quantum' },
  { id: 'zk', label: 'ZK' },
  { id: 'defi', label: 'DeFi' },
  { id: 'storage', label: 'Storage Proof' },
  { id: 'ecdsa', label: 'ECDSA' },
]

export type Baseline = {
  name: string
  kind: BaselineKind
  /** Omitted when upstream repo is pinned for vectors/spec without a full-verifier gas measurement. */
  gas?: number
  repoUrl?: string
  repoLabel?: string
}

export type Measurement = {
  /** What was measured, when a benchmark reports more than one figure. */
  label: string
  tarn: number
  baseline?: Baseline
  /** Signed percentage against the baseline, as stated in the README. */
  delta?: string
  /** True when Tarn uses more gas than an apples-to-apples baseline. */
  dearer?: boolean
}

export type Benchmark = {
  id: string
  name: string
  /** Short 3-6 word role shown directly under the benchmark name. */
  role: string
  /** One-sentence explanation of what the contract computes and where it is used. */
  summary: string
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
    id: 'lean-xmss',
    name: 'leanXMSS',
    role: 'EIP-8483 hash signature',
    summary:
      'Stateful hash-based signature verifier (WOTS+ hash chains and Merkle path) from Ethereum Foundation post-quantum consensus research.',
    fixture: 'leanVM known-answer vector (selectorless)',
    category: 'pq',
    measurements: [
      {
        label: 'vs EF generated Yul',
        tarn: 13_137,
        baseline: {
          name: 'EF LeanXmss.sol',
          kind: 'Generated Yul',
          gas: 14_563,
          repoUrl:
            'https://github.com/ethereum/leanxmss-evm-verifier/tree/b3aedfbdd0dce6d40bcbd21a1e9099ae4c3c941f',
          repoLabel: 'ethereum/leanxmss-evm-verifier',
        },
        delta: '-9.79%',
      },
      {
        label: 'vs sys-asm (geas)',
        tarn: 13_137,
        baseline: {
          name: 'sys-asm',
          kind: 'Hand-written asm',
          gas: 17_920,
          repoUrl:
            'https://github.com/ethereum/sys-asm/tree/05c1c31bc179e5a3ce42b95cb5cd75745129d3a2',
          repoLabel: 'ethereum/sys-asm',
        },
        delta: '-26.69%',
      },
      {
        label: 'vs Solidity loops',
        tarn: 13_137,
        baseline: {
          name: 'EF Solidity',
          kind: 'Solidity',
          gas: 236_633,
          repoUrl:
            'https://github.com/ethereum/leanxmss-evm-verifier/tree/b3aedfbdd0dce6d40bcbd21a1e9099ae4c3c941f',
          repoLabel: 'ethereum/leanxmss-evm-verifier',
        },
        delta: '-94.45%',
      },
    ],
    runtime: '7,940 B (sys-asm 702 B · Yul 10,536 B)',
    proofModules: '62',
    forge: '2/2',
    tradeoffs: [
      'Larger runtime (7,940 B) than hand-written sys-asm (702 B) and Solidity loops (2,724 B).',
    ],
    note: 'Beats generated Yul (-9.79%), hand-written geas assembly (-26.69%), and Solidity loops (-94.45%).',
    href: '/benchmarks/pqc-and-crypto',
    source: `${repo}/lean-xmss`,
  },
  {
    id: 'lean-sphincs-144',
    name: 'leanSPHINCS-144',
    role: 'Stateless hash signature (18 B)',
    summary:
      'Stateless hash-based signature verifier (18-byte nodes) for post-quantum Ethereum account abstraction and wallet verification.',
    fixture: 'key0_0 · 18-byte nodes',
    category: 'pq',
    measurements: [
      {
        label: 'key0_0 vs Solidity',
        tarn: 70_642,
        baseline: {
          name: 'Official verifier',
          kind: 'Solidity',
          gas: 81_822,
          repoUrl: 'https://github.com/ethereum/lean-sphincs',
          repoLabel: 'ethereum/lean-sphincs',
        },
        delta: '-13.7%',
      },
      {
        label: 'key0_0 vs ZeroDev',
        tarn: 70_642,
        baseline: {
          name: 'ZeroDev',
          kind: 'Hand-written asm',
          gas: 70_681,
        },
        delta: '-39 gas',
      },
    ],
    runtime: '21,690 B',
    proofModules: '219',
    forge: '4/4',
    tradeoffs: [
      'ZeroDev comparison applies to valid key0_0; malformed inputs can change the ranking.',
    ],
    note: 'Beats the official Solidity verifier by 13.7% and edges out hand-tuned ZeroDev assembly by 39 gas.',
    href: '/benchmarks/pqc-and-crypto',
    source: `${repo}/lean-sphincs-144`,
  },
  {
    id: 'lean-sphincs-160',
    name: 'leanSPHINCS-160',
    role: 'Stateless hash signature (20 B)',
    summary:
      'Stateless hash-based signature verifier (20-byte nodes, 17 FORS trees, WOTS+C, 3-layer hypertree) bridged to upstream cryptographic security proofs.',
    fixture: '10 valid calls · 37 vectors · 552k mutations',
    category: 'pq',
    measurements: [
      {
        label: '10 valid calls, mean',
        tarn: 79_204,
        baseline: {
          name: 'Upstream verifier',
          kind: 'Solidity',
          gas: 90_020,
          repoUrl:
            'https://github.com/ethereum/lean-sphincs/tree/27c690a43fef4df2077002ab50bbbd0fd5c79f49',
          repoLabel: 'ethereum/lean-sphincs',
        },
        delta: '-12.0%',
      },
      { label: 'key0_0', tarn: 79_193 },
    ],
    runtime: '24,558 B',
    proofModules: '190',
    forge: '12/12',
    tradeoffs: [
      'Only 18 B remain under EIP-170 (24,576 B).',
      'Solidity rejected bad checksums more cheaply by exiting early.',
    ],
    note: 'Includes a Lean soundness bridge tying returning 1 to upstream cryptographic acceptance.',
    href: '/benchmarks/pqc-and-crypto',
    source: `${repo}/lean-sphincs-160`,
  },
  {
    id: 'mldsa',
    name: 'ML-DSA-44',
    role: 'NIST FIPS 204 lattice signature',
    summary:
      'Post-quantum lattice signature verifier (Dilithium-2 parameter set): NTT polynomial arithmetic, hint unpacking, and commitment norm checks.',
    fixture: '100 known-answer tests · prepared key',
    category: 'pq',
    measurements: [
      {
        label: '100 KATs, mean',
        tarn: 1_605_911,
        baseline: {
          name: 'Fireblocks',
          kind: 'Solidity',
          gas: 1_725_817,
          repoUrl:
            'https://github.com/fireblocks-labs/evm-ml-dsa-verifier/tree/cca262b537a5ac2ee55efb427e5c61de0308e566',
          repoLabel: 'fireblocks-labs/evm-ml-dsa-verifier',
        },
        delta: '-6.95%',
      },
      {
        label: 'Seed call, adapted',
        tarn: 1_131_367,
        baseline: {
          name: 'Fireblocks',
          kind: 'Solidity',
          gas: 1_217_945,
          repoUrl:
            'https://github.com/fireblocks-labs/evm-ml-dsa-verifier/tree/cca262b537a5ac2ee55efb427e5c61de0308e566',
          repoLabel: 'fireblocks-labs/evm-ml-dsa-verifier',
        },
        delta: '-7.11%',
      },
      { label: 'Seed call, kernel only', tarn: 1_124_853 },
    ],
    runtime: '19,843 B kernel',
    proofModules: '38',
    forge: '15/15',
    tradeoffs: ['Adapted figures include a 483 B Solidity adapter outside the theorem.'],
    note: 'Faster than Fireblocks on 100/100 KATs (mean 1,605,911 vs 1,725,817 gas; 160.59M vs 172.58M total).',
    href: '/benchmarks/pqc-and-crypto',
    source: `${repo}/mldsa`,
  },
  {
    id: 'falcon512',
    name: 'Falcon-512',
    role: 'ETHFALCON lattice signature',
    summary:
      'Compressed NTRU/NTT lattice signature verifier with a prepared NTT key and EVM-friendly Keccak-CTR hash-to-point.',
    fixture: 'ETHFALCON 100 KATs & KAT 16 · Keccak-CTR',
    category: 'pq',
    measurements: [
      {
        label: '100 KATs, mean',
        tarn: 829_083,
        baseline: {
          name: 'ZKNOX ETHFALCON',
          kind: 'Hand-tuned Yul',
          gas: 1_337_449,
          repoUrl: 'https://github.com/ZKNoxHQ/ETHFALCON/tree/70ba38a006fd1d4b7cb916cdc6cc13b898fe02a3',
          repoLabel: 'ZKNoxHQ/ETHFALCON',
        },
        delta: '-38.01%',
      },
      {
        label: 'KAT 16',
        tarn: 827_495,
        baseline: {
          name: 'ZKNOX ETHFALCON',
          kind: 'Hand-tuned Yul',
          gas: 1_335_452,
          repoUrl: 'https://github.com/ZKNoxHQ/ETHFALCON/tree/70ba38a006fd1d4b7cb916cdc6cc13b898fe02a3',
          repoLabel: 'ZKNoxHQ/ETHFALCON',
        },
        delta: '-38.04%',
      },
    ],
    runtime: '4,675 B (ZKNOX 7,136 B)',
    proofModules: '10',
    forge: '3/3 · 5,000 diff cases',
    tradeoffs: [
      'Encoding difference: Tarn takes selectorless packed calldata and decompresses s2 on-chain, whereas ZKNOX_ethfalcon.verify uses Solidity ABI with pre-decompressed s2 words.',
    ],
    note: 'Beats ZKNOX hand-tuned inline-Yul ETHFALCON (solc 0.8.25, 10k runs, Osaka) by 38.01% across 100 KATs while also decompressing signatures on-chain and cutting runtime size by 2,461 B.',
    href: '/benchmarks/pqc-and-crypto',
    source: `${repo}/falcon512`,
  },
  {
    id: 'airbender',
    name: 'Airbender v3',
    role: 'ZKsync GKR+WHIR STARK',
    summary:
      'ZKsync RISC-V zkVM L1 verifier: checks a 109 KB compressed GKR + WHIR STARK proof and returns (publicInput, auxInput).',
    fixture: 'ethproofs_soundcalc · 109,268 B STARK proof',
    category: 'zk',
    measurements: [
      {
        label: 'Wrapped call',
        tarn: 3_218_268,
        baseline: {
          name: 'ZKsync Airbender',
          kind: 'Generated Yul',
          gas: 3_656_477,
          repoUrl:
            'https://github.com/matter-labs/zksync-airbender/tree/cd299028a91b37fbe9f875de0986bae94c0990a1/verifier_evm',
          repoLabel: 'matter-labs/zksync-airbender',
        },
        delta: '-11.98%',
      },
      {
        label: 'Raw call',
        tarn: 3_056_007,
        baseline: {
          name: 'ZKsync Airbender',
          kind: 'Generated Yul',
          gas: 3_656_477,
          repoUrl:
            'https://github.com/matter-labs/zksync-airbender/tree/cd299028a91b37fbe9f875de0986bae94c0990a1/verifier_evm',
          repoLabel: 'matter-labs/zksync-airbender',
        },
        delta: '-16.42%',
      },
    ],
    runtime: '43,734 B (2 contracts) · 44,324 B wrapped',
    proofModules: '153',
    forge: '54/54',
    tradeoffs: [
      'Wrapped -11.98% is the like-for-like figure. Raw -16.42% omits the 590 B registry adapter and first mark.',
      'The adapter sits outside the raw theorem.',
    ],
    note: 'Beats ZKsync published verifier (GkrWhirVerifier.sol: generated inline Yul in assembly ("memory-safe"), solc 0.8.38 --via-ir, 1 run) by 438,209 gas on the wrapped call.',
    href: '/benchmarks/zk-verifiers',
    source: `${repo}/airbender`,
  },
  {
    id: 'ziren',
    name: 'Ziren STARK',
    role: 'KoalaBear CompactShrink STARK',
    summary:
      'ZKM / OPSuccinct zkVM verifier over KoalaBear quartic extension: checks Poseidon2 digest binding, GKR layers, AIR, jagged PCS, and WHIR openings.',
    fixture: 'CompactShrink · 206 KB STARK proof (raw & Mode 3)',
    category: 'zk',
    measurements: [
      {
        label: 'Raw',
        tarn: 9_542_016,
        baseline: {
          name: 'OPSuccinct',
          kind: 'Solidity',
          gas: 10_580_055,
          repoUrl:
            'https://github.com/ProjectZKM/OPSuccinct/tree/f7fcb145efb4602369ab3a2282e166612286e3f9/contracts/ziren-shrink-verifier',
          repoLabel: 'ProjectZKM/OPSuccinct',
        },
        delta: '-9.81%',
      },
      {
        label: 'Mode 3',
        tarn: 9_845_147,
        baseline: {
          name: 'OPSuccinct',
          kind: 'Solidity',
          gas: 10_790_610,
          repoUrl:
            'https://github.com/ProjectZKM/OPSuccinct/tree/f7fcb145efb4602369ab3a2282e166612286e3f9/contracts/ziren-shrink-verifier',
          repoLabel: 'ProjectZKM/OPSuccinct',
        },
        delta: '-8.76%',
      },
    ],
    runtime: '48,233 B (3 contracts) · 49,218 B in Mode 3 vs 658,679 B (49 contracts)',
    proofModules: '257',
    forge: '5/5',
    tradeoffs: ['The 985 B Mode 3 wrapper sits outside the raw theorem.'],
    note: 'The raw call saves 1,038,039 gas. OPSuccinct uses 13.7× as much deployment gas (144.5M vs 10.5M).',
    href: '/benchmarks/zk-verifiers',
    source: `${repo}/ziren`,
  },
  {
    id: 'zklighter',
    name: 'Lighter PLONK',
    role: 'BLS12-381 PLONK batch verifier',
    summary:
      'Fixed-key BLS12-381 PLONK batch proof verifier for the Lighter rollup, dominated by EIP-2537 elliptic-curve precompiles.',
    fixture: 'Batches 293213 & 293211 · BLS12-381',
    category: 'zk',
    measurements: [
      {
        label: 'Batch verification',
        tarn: 354_160,
        baseline: {
          name: 'Lighter verifier',
          kind: 'Solidity',
          gas: 357_074,
          repoUrl: 'https://github.com/elliottech/lighter-contracts',
          repoLabel: 'elliottech/lighter-contracts',
        },
        delta: '-0.82%',
      },
    ],
    runtime: '10,281 B (Solidity 8,073 B)',
    proofModules: '55 per key',
    forge: '12/12',
    tradeoffs: [
      'Precompiles account for 95.2% of gas; runtime is larger (10,281 B vs 8,073 B).',
    ],
    note: 'Precompile-bound workload; matches Solidity across Ethereum and GitHub keys.',
    href: '/benchmarks/zk-verifiers',
    source: `${repo}/zklighter`,
  },
  {
    id: 'curve-stableswap',
    name: 'Curve StableSwap-NG',
    role: 'AMM pool math (4 functions)',
    summary:
      'Four checked AMM math functions in one runtime: get_D (invariant), get_y (swap output), get_y_D (withdrawal balance), and fixed-point exp.',
    fixture: '13 fixtures · get_D, get_y, get_y_D (2/3/4-coin) + exp',
    category: 'defi',
    measurements: [
      {
        label: '13 fixtures, total',
        tarn: 35_626,
        baseline: {
          name: 'Solidity 0.8.30',
          kind: 'Solidity --via-ir',
          gas: 74_150,
          repoUrl:
            'https://github.com/curvefi/stableswap-ng/tree/3332cd44656ec64b3c048885e1dd71955254b262',
          repoLabel: 'curvefi/stableswap-ng',
        },
        delta: '-52.0%',
      },
      {
        label: 'Nine pool calls',
        tarn: 33_990,
        baseline: {
          name: 'Solidity 0.8.30',
          kind: 'Solidity --via-ir',
          gas: 71_782,
          repoUrl:
            'https://github.com/curvefi/stableswap-ng/tree/3332cd44656ec64b3c048885e1dd71955254b262',
          repoLabel: 'curvefi/stableswap-ng',
        },
        delta: '-40.1% to -55.7%',
      },
      {
        label: 'Four exp calls',
        tarn: 1_636,
        baseline: {
          name: 'Solidity 0.8.30',
          kind: 'Solidity --via-ir',
          gas: 2_368,
        },
        delta: '-30.9%',
      },
    ],
    runtime: '2,272 B (Solidity 2,825 B)',
    proofModules: '11',
    forge: '14/14 · 2,560 fuzz runs',
    tradeoffs: [],
    note: 'Over 2× cheaper than solc 0.8.30 --via-ir (10k runs) in a 553 B smaller runtime. Agreement with Solidity is tested; convergence of real-valued equations is outside the theorem.',
    href: '/benchmarks/curve-stableswap',
    source: `${repo}/curve-stableswap`,
  },
  {
    id: 'broadcaster',
    name: 'Broadcaster',
    role: 'Cross-chain MPT storage proof',
    summary:
      'Open Intents cross-chain storage verifier (getSlotFromBlockHeader): checks an RLP block header against a trusted hash, then verifies account and storage MPT proofs.',
    fixture: 'Mainnet slot 2 · block header + 2 MPT storage proofs',
    category: 'storage',
    measurements: [
      {
        label: 'Mainnet slot 2',
        tarn: 191_844,
        baseline: {
          name: 'Broadcaster',
          kind: 'Solidity',
          gas: 796_502,
          repoUrl: 'https://github.com/openintentsframework/broadcaster',
          repoLabel: 'openintentsframework/broadcaster',
        },
        delta: '-75.9%',
      },
      {
        label: 'Mainnet slot 5',
        tarn: 191_425,
        baseline: {
          name: 'Broadcaster',
          kind: 'Solidity',
          gas: 777_481,
          repoUrl: 'https://github.com/openintentsframework/broadcaster',
          repoLabel: 'openintentsframework/broadcaster',
        },
        delta: '-75.4%',
      },
    ],
    runtime: '3,629 B',
    proofModules: '35',
    forge: '3/3 · 45 vectors',
    tradeoffs: [
      'Five expected differences vs Solidity: one inline proof Tarn accepts, four malformed inputs Tarn rejects.',
    ],
    note: '4.15× cheaper than Solidity on mainnet slot 2.',
    href: '/benchmarks/storage-and-ecdsa',
    source: `${repo}/broadcaster`,
  },
  {
    id: 'nitro-p384',
    name: 'Nitro P-384',
    role: 'AWS Nitro TEE P-384 ECDSA',
    summary:
      'Single-call secp384r1 (P-384) ECDSA signature verifier (verifyP384SignatureWithHints) used in Base AWS Nitro Enclave TEE attestation.',
    fixture: '5 signatures · ECDSA over P-384',
    category: 'ecdsa',
    measurements: [
      {
        label: 'Hinted (5 sigs)',
        tarn: 13_866_000,
        baseline: {
          name: 'Base P384Verifier',
          kind: 'Solidity',
          gas: 24_749_459,
          repoUrl:
            'https://github.com/base/nitro-validator/blob/0ea0d12366b4fa44f9e07e4755f2ad36561cb674/src/P384Verifier.sol',
          repoLabel: 'base/nitro-validator',
        },
        delta: '-43.97%',
      },
      {
        label: 'Jacobian, hintless (5 sigs)',
        tarn: 27_183_950,
      },
    ],
    runtime: '4,017 B hinted · 4,896 B Jacobian',
    proofModules: '33 hinted · 32 Jacobian',
    forge: '18/18',
    tradeoffs: [
      'Hintless Jacobian is a separate mechanism (2,580 B calldata vs 139,732 B hinted, -98.15% calldata) with no hintless Solidity baseline in Base.',
    ],
    note: 'Hinted Tarn cuts Base P384Verifier gas by 43.97%. Tarn also ships a hintless Jacobian verifier that eliminates off-chain inverse hints.',
    href: '/benchmarks/storage-and-ecdsa',
    source: `${repo}/nitro-p384`,
  },
]

export const formatGas = (gas: number) =>
  gas.toLocaleString('en-US', { maximumFractionDigits: 0 })
