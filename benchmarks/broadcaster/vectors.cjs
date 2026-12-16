const fs = require('node:fs')
const paths = require('node:path')
const bench = paths.resolve(process.env.TMPDIR || '/tmp', 'adder-bench')
const upstream = paths.join(bench, 'broadcaster-upstream')
const { utils: u } = require(upstream + '/node_modules/ethers')
const { encode, decode } = u.RLP
const hash = u.keccak256
const word = (n) => u.hexZeroPad(u.hexlify(n), 32)
const abi = new u.Interface(require(upstream + '/out/Reference.sol/Reference.json').abi)
const cases = []
function add(name, args, value, reference = value) {
  const data = abi.encodeFunctionData('getSlotFromBlockHeader', args)
  const result = (v) => (v === null ? 'revert' : word(v).toLowerCase())
  cases.push({
    name,
    data,
    expected: result(value),
    solidity: result(reference),
    depth: [4, 5]
      .map((i) => {
        try {
          return decode(args[i]).length
        } catch {
          return '-'
        }
      })
      .join('/'),
  })
}

// Public mainnet EIP-1186 responses. Keep the proof nodes in RPC order.
const main = require('./mainnet.json')
if (hash(main.header) !== main.hash) throw Error('mainnet header')
for (const { key, proof, value } of main.storageProof)
  add(
    'mainnet-slot-' + Number(key),
    [main.hash, main.header, main.address, key, encode(main.accountProof), encode(proof)],
    BigInt(value),
  )

let header
for (const chain of ['ethereum', 'arbitrum', 'taiko']) {
  const dir = upstream + '/test/payloads/' + chain
  for (const f of fs
    .readdirSync(dir)
    .sort()
    .filter((f) => f.endsWith('.json') && !f.endsWith('-info.json'))) {
    const v = require(dir + '/' + f)
    header ??= decode(v.rlpBlockHeader)
    add(
      chain + '-' + Number(v.blockNumber),
      [v.blockHash, v.rlpBlockHeader, v.account, v.slot, v.rlpAccountProof, v.rlpStorageProof],
      v.slotValue,
    )
  }
}

const address = '0x' + 'ab'.repeat(20),
  slot = word(7)
const key = hash(slot).slice(2),
  accountKey = hash(address).slice(2)
function hp(path, leaf) {
  return '0x' + (leaf ? (path.length % 2 ? '3' : '20') : path.length % 2 ? '1' : '00') + path
}
const leaf = (path, v) => [hp(path, true), v]
const ref = (node) => (u.hexDataLength(encode(node)) < 32 ? node : hash(encode(node)))
function branch(nibble, child, sibling) {
  const children = Array(17).fill('0x'),
    i = parseInt(nibble, 16)
  children[i] = ref(child)
  children[i ^ 1] = ref(sibling)
  return children
}
function fixture(nodes, options = {}) {
  const root = options.storageRoot ?? hash(encode(nodes[0]))
  const account = encode(['0x01', '0x', root, hash('0x')])
  const accountNode = encode(leaf(accountKey, account))
  const h = [...header]
  h[3] = options.stateRoot ?? hash(accountNode)
  const block = encode(h)
  return [hash(block), block, address, slot, encode([accountNode]), encode(nodes.map(encode))]
}
const single = [leaf(key, encode('0x2a'))]
const base = fixture(single)
add('shallow', base, 42)
add('encoded-zero', fixture([leaf(key, encode('0x'))]), 0)
add('full-word', fixture([leaf(key, encode(word(2n ** 256n - 1n)))]), 2n ** 256n - 1n)
add('oversize-value', fixture([leaf(key, encode('0x' + '01'.repeat(33)))]), null)
add('empty-proof', [...base.slice(0, 5), '0xc0'], null)

const tip = leaf('', encode('0x2a'))
const fork = branch(key[63], tip, leaf('', encode(word(256n ** 31n))))
const path = [[hp(key.slice(0, 63), false), ref(fork)], fork, tip]
add('embedded', fixture(path), 42)
add('inline-only', fixture(path.slice(0, 2)), 42, null)
// Two leaf lengths straddling the threshold for a hashed reference.
for (const length of [31, 32]) {
  const value = '0x' + 'aa'.repeat(length - 4)
  const terminal = leaf('', encode(value))
  if (u.hexDataLength(encode(terminal)) !== length) throw Error('fixture size')
  const b = branch(key[63], terminal, tip)
  add('child-' + length, fixture([[path[0][0], ref(b)], b, terminal]), value)
}
const end = leaf(key.slice(5), encode('0x80'))
const mid = branch(key[4], end, leaf(key.slice(5), encode('0x01')))
const medium = [[hp(key.slice(0, 4), false), ref(mid)], mid, end]
add('extension-even', fixture(medium), 128)
const replace = (xs, i, v) => xs.map((x, j) => (i === j ? v : x))
add('missing-leaf', replace(base, 3, word(8)), 0)
add('missing-extension', replace(fixture(medium.slice(0, 1)), 3, word(8)), 0)
const empty = [...mid]
empty[parseInt(key[4], 16)] = '0x'
empty[parseInt(key[4], 16) ^ 2] = ref(end)
add('missing-branch', fixture([[medium[0][0], ref(empty)], empty]), 0)
add('wrong-hash', replace(base, 0, word(1)), null)
add('wrong-account', replace(base, 2, '0x' + 'bc'.repeat(20)), null)
add('wrong-state-root', fixture(single, { stateRoot: word(5) }), null)
add('wrong-storage-root', fixture(single, { storageRoot: word(5) }), null)
add('forged-leaf', replace(base, 5, fixture([leaf(key, '0x01')])[5]), null)
add('forged-branch', replace(fixture(medium), 5, fixture([medium[0], empty, end])[5]), null)
add('incomplete', fixture(medium.slice(0, 2)), null)
add('corrupt-path', replace(base, 5, fixture([leaf('f'.repeat(64), '0x2a')])[5]), null)
add('bad-flag', fixture([['0x40' + key, '0x2a']]), null)
add('bad-padding', fixture([['0x21' + key, '0x2a']]), null, 42)
add('trailing-node', fixture([...single, ...single]), null, 42)
for (const [name, h] of [
  ['truncated', base[1].slice(0, -2)],
  ['trailing', base[1] + '00'],
  ['leading-length-zero', '0xfa00' + base[1].slice(4)],
  ['nonminimal', '0xf80180'],
]) {
  add(name, [hash(h), h, ...base.slice(2)], null)
}
add('truncated-proof', replace(base, 5, base[5].slice(0, -2)), null)
add('nonminimal-value', fixture([leaf(key, '0x812a')]), null)
add('integer-zero-prefix', fixture([leaf(key, '0x82002a')]), null, 42)
add('value-trailer', fixture([leaf(key, '0x2aff')]), null, 42)
fs.writeFileSync('.adder/vectors.json', JSON.stringify(cases))
fs.writeFileSync(
  '.adder/replay.txt',
  cases
    .map((c) =>
      [c.name, c.data.slice(2), c.expected === 'revert' ? 'revert' : c.expected.slice(2)].join(' '),
    )
    .join('\n'),
)
// Keep the published profile tied to the same ABI encoding as the replay.
const mainnet = cases.find((c) => c.name === 'mainnet-slot-2')
if ('0x' + fs.readFileSync('fixtures/mainnet-slot-2.bin', 'hex') !== mainnet.data)
  throw Error('mainnet-slot-2 fixture differs from mainnet.json')

const profile = ['shallow', 'embedded'].map((name) => {
  const c = cases.find((c) => c.name === name)
  fs.writeFileSync(`.adder/${name}.bin`, Buffer.from(c.data.slice(2), 'hex'))
  return `[[bench]]
name = "${name}"
calldata_file = "fixtures/${name}.bin"
returns = ["${c.expected}"]`
})
fs.writeFileSync('.adder/profile.toml', '\n' + profile.join('\n\n') + '\n')
