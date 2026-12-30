// The eleven stateless benchmarks, and the contracts and libraries beside
// their originals, as recorded in the repository's `README.md`,
// `benchmarks/README.md` and the README of each benchmark.
//
// Execution gas excludes transaction base and calldata charges. Runtime
// sizes exclude creation code. For the `contracts` category, execution gas is
// transaction gas minus the gas of an identical transaction to a bare STOP
// contract, and each baseline is the lowest-gas build of the upstream original.

export type Category = 'pq' | 'zk' | 'defi' | 'storage' | 'ecdsa' | 'contracts'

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
  { id: 'contracts', label: 'Contracts' },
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
  higherGas?: boolean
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
  /** Left out where the README has no such count. */
  proofModules?: string
  forge?: string
  /** Costs and caveats that belong beside the headline number. */
  tradeoffs: string[]
  note: string
  href: string
  source: string
}

const repo = 'https://github.com/sm-stack/tarn/tree/main/benchmarks'

export const benchmarks: Benchmark[] = [
  {
    id: 'lean-xmss-160',
    name: 'leanXMSS-160',
    role: 'Stateful hash signature (20 B)',
    summary:
      'Checks 80 WOTS+C chains and a 32-level Merkle path against the ethereum/lean-xmss specification.',
    fixture: 'key0_0, canonical Solidity ABI',
    category: 'pq',
    measurements: [
      {
        label: 'vs upstream Geas',
        tarn: 14_785,
        baseline: {
          name: 'leanXMSS Geas',
          kind: 'Hand-written asm',
          gas: 19_635,
          repoUrl:
            'https://github.com/ethereum/lean-xmss/tree/3b90ffe0b12ca3686240cb4024d1c30a3e7bc345/evm',
          repoLabel: 'ethereum/lean-xmss',
        },
        delta: '-24.70%',
      },
    ],
    runtime: '8,653 B (Geas 780 B)',
    proofModules: '67',
    forge: '4/4',
    tradeoffs: [
      'Tarn saves 24.97% across six valid calls. CREATE costs 1,764,927 gas vs 188,217 for Geas.',
    ],
    note: 'Level 3 composition proves EthLib frame execution returning one implies strict shared SolidityABI decoding and upstream acceptance.',
    href: '/benchmarks/pqc-and-crypto',
    source: `${repo}/lean-xmss-160`,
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
    note: 'Level 2 and Level 3 bridges prove EthLib frame execution agrees with upstream lean-sphincs and its Mathlib security theorems.',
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
        tarn: 1_597_079,
        baseline: {
          name: 'Fireblocks',
          kind: 'Solidity',
          gas: 1_725_817,
          repoUrl:
            'https://github.com/fireblocks-labs/evm-ml-dsa-verifier/tree/cca262b537a5ac2ee55efb427e5c61de0308e566',
          repoLabel: 'fireblocks-labs/evm-ml-dsa-verifier',
        },
        delta: '-7.46%',
      },
      {
        label: 'Seed call, adapted',
        tarn: 1_122_535,
        baseline: {
          name: 'Fireblocks',
          kind: 'Solidity',
          gas: 1_217_945,
          repoUrl:
            'https://github.com/fireblocks-labs/evm-ml-dsa-verifier/tree/cca262b537a5ac2ee55efb427e5c61de0308e566',
          repoLabel: 'fireblocks-labs/evm-ml-dsa-verifier',
        },
        delta: '-7.83%',
      },
      { label: 'Seed call, kernel only', tarn: 1_116_021 },
    ],
    runtime: '19,831 B kernel',
    proofModules: '38',
    forge: '15/15',
    tradeoffs: ['Adapted figures include a 483 B Solidity adapter outside the theorem.'],
    note: 'Faster than Fireblocks on 100/100 KATs (mean 1,597,079 vs 1,725,817 gas; 159.71M vs 172.58M total).',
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
        tarn: 3_216_788,
        baseline: {
          name: 'ZKsync Airbender',
          kind: 'Generated Yul',
          gas: 3_656_477,
          repoUrl:
            'https://github.com/matter-labs/zksync-airbender/tree/cd299028a91b37fbe9f875de0986bae94c0990a1/verifier_evm',
          repoLabel: 'matter-labs/zksync-airbender',
        },
        delta: '-12.02%',
      },
      {
        label: 'Raw call',
        tarn: 3_054_527,
        baseline: {
          name: 'ZKsync Airbender',
          kind: 'Generated Yul',
          gas: 3_656_477,
          repoUrl:
            'https://github.com/matter-labs/zksync-airbender/tree/cd299028a91b37fbe9f875de0986bae94c0990a1/verifier_evm',
          repoLabel: 'matter-labs/zksync-airbender',
        },
        delta: '-16.46%',
      },
    ],
    runtime: '43,443 B raw (2 contracts) · 44,033 B wrapped (3 contracts)',
    proofModules: '153',
    forge: '54/54',
    tradeoffs: [
      'Wrapped -12.02% is the like-for-like figure. Raw -16.46% omits the 590 B registry adapter and first mark.',
      'The adapter sits outside the raw theorem.',
    ],
    note: 'Beats ZKsync published verifier (GkrWhirVerifier.sol: generated inline Yul in assembly ("memory-safe"), solc 0.8.38 --via-ir, 1 run) by 439,689 gas on the wrapped call.',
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
        tarn: 9_482_853,
        baseline: {
          name: 'OPSuccinct',
          kind: 'Solidity',
          gas: 10_580_055,
          repoUrl:
            'https://github.com/ProjectZKM/OPSuccinct/tree/f7fcb145efb4602369ab3a2282e166612286e3f9/contracts/ziren-shrink-verifier',
          repoLabel: 'ProjectZKM/OPSuccinct',
        },
        delta: '-10.37%',
      },
      {
        label: 'Mode 3',
        tarn: 9_785_984,
        baseline: {
          name: 'OPSuccinct',
          kind: 'Solidity',
          gas: 10_790_610,
          repoUrl:
            'https://github.com/ProjectZKM/OPSuccinct/tree/f7fcb145efb4602369ab3a2282e166612286e3f9/contracts/ziren-shrink-verifier',
          repoLabel: 'ProjectZKM/OPSuccinct',
        },
        delta: '-9.31%',
      },
    ],
    runtime: '48,690 B (3 contracts) · 49,675 B in Mode 3 vs 658,679 B (49 contracts)',
    proofModules: '256',
    forge: '5/5',
    tradeoffs: ['The 985 B Mode 3 wrapper sits outside the raw theorem.'],
    note: 'The raw call saves 1,097,202 gas. OPSuccinct uses 13.6× as much deployment gas (144.5M vs 10.6M).',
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
        tarn: 191_850,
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
        tarn: 191_431,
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
    runtime: '3,638 B',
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
        tarn: 12_859_968,
        baseline: {
          name: 'Base P384Verifier',
          kind: 'Solidity',
          gas: 24_749_459,
          repoUrl:
            'https://github.com/base/nitro-validator/blob/0ea0d12366b4fa44f9e07e4755f2ad36561cb674/src/P384Verifier.sol',
          repoLabel: 'base/nitro-validator',
        },
        delta: '-48.04%',
      },
      {
        label: 'Jacobian, hintless (5 sigs)',
        tarn: 23_692_207,
      },
    ],
    runtime: '4,796 B hinted · 7,562 B Jacobian',
    proofModules: '28 hinted · 26 Jacobian',
    forge: '18/18',
    tradeoffs: [
      'Hintless Jacobian is a separate mechanism (2,580 B calldata vs 139,732 B hinted, -98.15% calldata) with no hintless Solidity baseline in Base.',
    ],
    note: 'Hinted Tarn cuts Base P384Verifier gas by 48.04%. Tarn also ships a hintless Jacobian verifier that eliminates off-chain inverse hints.',
    href: '/benchmarks/storage-and-ecdsa',
    source: `${repo}/nitro-p384`,
  },
  {
    id: 'erc20',
    name: 'ERC-20',
    role: 'OpenZeppelin ERC-20 v5 semantics',
    summary:
      'Storage, events, custom errors, and owner minting matching OpenZeppelin ERC-20 v5 behavior on every call.',
    fixture: '20 calls and deployment · 200 runs',
    category: 'contracts',
    measurements: [
      {
        label: 'transfer (existing holder)',
        tarn: 12_111,
        baseline: {
          name: 'Solady',
          kind: 'Solidity --via-ir',
          gas: 12_409,
          repoUrl:
            'https://github.com/Vectorized/solady/tree/ca783f241435e5c4662b0175a1fae58f8cf7e3c5',
          repoLabel: 'Vectorized/solady',
        },
        delta: '-2.4%',
      },
      {
        label: 'transfer (existing holder) vs OpenZeppelin',
        tarn: 12_111,
        baseline: {
          name: 'OpenZeppelin',
          kind: 'Solidity --via-ir',
          gas: 12_552,
          repoUrl:
            'https://github.com/OpenZeppelin/openzeppelin-contracts/tree/cab19933c33c2ad1d4c7a84864a3601dddfd16f3',
          repoLabel: 'OpenZeppelin/openzeppelin-contracts',
        },
        delta: '-3.5%',
      },
      {
        label: 'decimals',
        tarn: 280,
        baseline: { name: 'Solady', kind: 'Solidity --via-ir', gas: 233 },
        delta: '+20.2%',
        higherGas: true,
      },
    ],
    runtime: '1,292 B (OpenZeppelin 1,791 B, Solady 2,032 B)',
    tradeoffs: [
      'totalSupply and decimals use up to 22 and 47 more gas because they sit later in the selector dispatch order.',
    ],
    note: 'Proved: exact balance, allowance, and supply updates for every state-changing method.',
    href: '/benchmarks/contracts#erc-20',
    source: `${repo}/erc20`,
  },
  {
    id: 'morpho-blue',
    name: 'Morpho Blue',
    role: 'Lending market, all 28 methods',
    summary:
      'Complete contract: supply, borrow, liquidation, callbacks, flash loans, interest accrual, and signature authorization. Built with opt = "size".',
    fixture: '55 calls and deployment · callees included',
    category: 'contracts',
    measurements: [
      {
        label: 'supply (assets)',
        tarn: 72_812,
        baseline: {
          name: 'Morpho Blue, solc 0.8.19',
          kind: 'Solidity --via-ir',
          gas: 77_531,
          repoUrl:
            'https://github.com/morpho-org/morpho-blue/tree/019087435a57416792e0d6f074f65ca01c394a90',
          repoLabel: 'morpho-org/morpho-blue',
        },
        delta: '-6.1%',
      },
      {
        label: 'borrow (assets)',
        tarn: 80_644,
        baseline: { name: 'Morpho Blue, solc 0.8.19', kind: 'Solidity --via-ir', gas: 87_688 },
        delta: '-8.0%',
      },
      {
        label: 'liquidate (collateral)',
        tarn: 99_933,
        baseline: { name: 'Morpho Blue, solc 0.8.19', kind: 'Solidity --via-ir', gas: 108_329 },
        delta: '-7.8%',
      },
    ],
    runtime: '11,568 B (smallest solc build 12,746 B)',
    tradeoffs: [],
    note: 'Proved: a market never owes more than its total supply, and callers without authorization cannot take supply shares, increase an account\'s borrow shares, or seize collateral except via liquidation (and cannot liquidate a zero-debt position), across arbitrary reentrancy depth under the premises listed in its README.',
    href: '/benchmarks/contracts#morpho-blue',
    source: `${repo}/morpho-blue`,
  },
  {
    id: 'safe',
    name: 'Safe v1.4.1',
    role: 'Multisig singleton, all 30 methods',
    summary:
      'Complete Safe singleton: owners, thresholds, contract signatures, modules, guards, gas refunds, and delegatecalls.',
    fixture: '98 calls through the original proxy',
    category: 'contracts',
    measurements: [
      {
        label: 'execTransaction (2 signatures)',
        tarn: 32_440,
        baseline: {
          name: 'Safe, solc 0.8.34',
          kind: 'Solidity --via-ir',
          gas: 34_464,
          repoUrl: 'https://github.com/safe-global/safe-smart-account/tree/v1.4.1',
          repoLabel: 'safe-global/safe-smart-account',
        },
        delta: '-5.9%',
      },
      {
        label: 'execTransaction (2 signatures) vs deployed',
        tarn: 32_440,
        baseline: { name: 'Safe, solc 0.7.6 as deployed', kind: 'Solidity', gas: 34_802 },
        delta: '-6.8%',
      },
      {
        label: 'fallback (to handler)',
        tarn: 5_458,
        baseline: { name: 'Safe, solc 0.8.34', kind: 'Solidity', gas: 5_410 },
        delta: '+0.9%',
        higherGas: true,
      },
    ],
    runtime: '16,466 B (deployed 23,579 B, smallest solc build 10,429 B)',
    tradeoffs: [
      'Tarn uses wrapping arithmetic where solc 0.7.6 does, whereas solc 0.8.34 adds overflow checks; part of the gas savings against 0.8.34 reflects checks omitted to match 0.7.6 semantics.',
    ],
    note: 'Proved: bytecode equivalence to the Lean source. No functional Spec is attached yet (for example, signature requirements are not proved).',
    href: '/benchmarks/contracts#safe-v141',
    source: `${repo}/safe`,
  },
  {
    id: 'seaport',
    name: 'Seaport 1.6 (basic orders)',
    role: 'NFT market, six basic-order routes',
    summary:
      'Both fulfillBasicOrder entrypoints with conduits, zones, tips, bulk signatures, and ERC-1271, plus incrementCounter and views. Other order fulfillment modes are not included in this benchmark.',
    fixture: '39 calls · callees included',
    category: 'contracts',
    measurements: [
      {
        label: 'ETH to ERC721, 1 recipient',
        tarn: 61_418,
        baseline: {
          name: 'Same methods, solc 0.8.24',
          kind: 'Solidity --via-ir',
          gas: 62_388,
          repoUrl:
            'https://github.com/ProjectOpenSea/seaport-core/tree/1a0a4758cced1d3de962817cd37c2387fb290eea',
          repoLabel: 'ProjectOpenSea/seaport-core',
        },
        delta: '-1.6%',
      },
      {
        label: 'ERC20 to ERC721, shared conduit',
        tarn: 85_346,
        baseline: { name: 'Same methods, solc 0.8.24', kind: 'Solidity --via-ir', gas: 86_844 },
        delta: '-1.7%',
      },
      {
        label: 'name',
        tarn: 190,
        baseline: { name: 'Same methods, solc 0.8.24', kind: 'Solidity --via-ir', gas: 80 },
        delta: '+137.5%',
        higherGas: true,
      },
    ],
    runtime: '17,655 B (smallest solc build 7,333 B)',
    tradeoffs: [
      'Runtime is more than 2× the smallest solc build for the same methods because Tarn is built with opt = "gas".',
    ],
    note: 'Proved: any committed call either fills one open order, increments the caller\'s counter, or leaves storage unchanged, and no reentrant call can mutate storage while an order is being filled.',
    href: '/benchmarks/contracts#seaport-16-basic-orders',
    source: `${repo}/seaport`,
  },
  {
    id: 'uniswap-v3',
    name: 'Uniswap v3 (pool math)',
    role: '15 core pool math functions',
    summary:
      'FullMath, TickMath, SqrtPriceMath, SwapMath, BitMath, and LiquidityMath compiled as methods of one contract. The pool contract itself is not included in this benchmark.',
    fixture: '30 calls',
    category: 'contracts',
    measurements: [
      {
        label: 'computeSwapStep, input ends, token0',
        tarn: 2_126,
        baseline: {
          name: 'Uniswap v3, solc 0.8.34',
          kind: 'Solidity --via-ir',
          gas: 3_006,
          repoUrl:
            'https://github.com/Uniswap/v3-core/tree/6562c52e8f75f0c10f9deaf44861847585fc8129',
          repoLabel: 'Uniswap/v3-core',
        },
        delta: '-29.3%',
      },
      {
        label: 'mulDiv (512-bit)',
        tarn: 509,
        baseline: { name: 'Uniswap v3, solc 0.8.34', kind: 'Solidity --via-ir', gas: 818 },
        delta: '-37.8%',
      },
      {
        label: 'getSqrtRatioAtTick(0), method body only',
        tarn: 872,
        baseline: { name: 'Uniswap v3, solc 0.8.34', kind: 'Solidity --via-ir', gas: 797 },
        delta: '+9.4%',
        higherGas: true,
      },
    ],
    runtime: '8,256 B (smallest solc build 5,506 B)',
    tradeoffs: [
      'Part of each end-to-end gain comes from cheaper selector dispatch: mulDiv method body alone saves 21.6% rather than 37.8%.',
    ],
    note: 'Proved: mulDiv is exact on compiled bytecode. TickMath, SqrtPriceMath, and SwapMath are differentially tested against upstream without separate functional proofs.',
    href: '/benchmarks/contracts#uniswap-v3-pool-math',
    source: `${repo}/uniswap-v3`,
  },
  {
    id: 'solady',
    name: 'Solady libraries',
    role: 'Math, bits, Merkle, dates, ECDSA, hashes, sorting',
    summary:
      'Eight Solady libraries compiled as one-method-per-function contracts, compared against the lowest-gas build among four upstream solc configurations.',
    fixture: '77 methods across 7 libraries · 1,000 runs',
    category: 'contracts',
    measurements: [
      {
        label: 'fullMulDiv (512-bit)',
        tarn: 602,
        baseline: {
          name: 'Solady, solc 0.8.34',
          kind: 'Solidity --via-ir',
          gas: 759,
          repoUrl:
            'https://github.com/Vectorized/solady/tree/213c210e269b143b8e5728ac823aa71dbad2719d',
          repoLabel: 'Vectorized/solady',
        },
        delta: '-20.7%',
      },
      {
        label: 'MerkleProofLib.verify (10 levels)',
        tarn: 1_822,
        baseline: { name: 'Solady, solc 0.8.34', kind: 'Solidity --via-ir', gas: 2_473 },
        delta: '-26.3%',
      },
      {
        label: 'sqrt',
        tarn: 445,
        baseline: { name: 'Solady with CLZ, solc 0.8.34', kind: 'Solidity --via-ir', gas: 363 },
        delta: '+22.6%',
        higherGas: true,
      },
      {
        label: 'verifyCalldata (32 levels)',
        tarn: 5_178,
        baseline: { name: 'Solady, solc 0.8.34', kind: 'Solidity --via-ir', gas: 4_352 },
        delta: '+19.0%',
        higherGas: true,
      },
    ],
    runtime: 'FixedPointMathLib 2,069 B (smallest solc build 1,847 B)',
    tradeoffs: [
      'Excluded from the 77-method tally: sort uses up to 10.5× baseline gas on reverse-sorted input, hasDuplicate up to 2.4×, and Base64 loses on all but short inputs.',
    ],
    note: 'Proved: exact bytecode return values for 67 of the 77 methods, including exactness of sqrt and fullMulDiv.',
    href: '/benchmarks/contracts#solady',
    source: `${repo}/solady`,
  },
]

export const formatGas = (gas: number) =>
  gas.toLocaleString('en-US', { maximumFractionDigits: 0 })
