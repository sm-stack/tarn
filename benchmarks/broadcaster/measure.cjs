const { execFileSync } = require('node:child_process')
const fs = require('node:fs')
const paths = require('node:path')
const bench = paths.resolve(process.env.TMPDIR || '/tmp', 'adder-bench')
const upstream = paths.join(bench, 'broadcaster-upstream')
const { utils: u } = require(upstream + '/node_modules/ethers')
const reference = require(upstream + '/out/Reference.sol/Reference.json')
const osaka = require(upstream + '/out-osaka/Reference.sol/Reference.json')
for (const k of ['bytecode', 'deployedBytecode']) {
  if (reference[k].object.slice(0, -106) !== osaka[k].object.slice(0, -106))
    throw Error('Solidity executable differs across targets')
}
const vectors = require('./.adder/vectors.json')
const read = (ext) => '0x' + fs.readFileSync('.adder/out/broadcaster' + ext + '.hex', 'utf8').trim()
const factory = '0x4e59b44847b379578588920ca78fbf26c0b4956c'
async function rpc(method, ...params) {
  const response = await fetch(process.env.RPC || 'http://127.0.0.1:18788', {
    method: 'POST',
    headers: { 'content-type': 'application/json' },
    body: JSON.stringify({ jsonrpc: '2.0', id: 1, method, params }),
  })
  const { result, error } = await response.json()
  if (error) throw Object.assign(new Error(error.message), error)
  return result
}
async function main() {
  const [from] = await rpc('eth_accounts')
  const send = async (to, data, revert = false) => {
    const hash = await rpc('eth_sendTransaction', { from, to, data, gas: '0xf00000' })
    let receipt
    for (let i = 0; i < 100 && !receipt; i++) {
      receipt = await rpc('eth_getTransactionReceipt', hash)
      if (!receipt) await new Promise((r) => setTimeout(r, 20))
    }
    if (receipt?.status !== (revert ? '0x0' : '0x1')) throw Error(hash)
    return Number(receipt.gasUsed)
  }
  const targets = []
  for (const [name, init, code] of [
    ['solidity', reference.bytecode.object, reference.deployedBytecode.object],
    ['osaka', osaka.bytecode.object, osaka.deployedBytecode.object],
    ['adder', read('.creation'), read('')],
  ]) {
    const salt = u.hexZeroPad(u.hexlify(0), 32)
    const addr = u.getCreate2Address(factory, salt, u.keccak256(init))
    const gas = await send(factory, salt + init.slice(2))
    if ((await rpc('eth_getCode', addr, 'latest')) !== code) throw Error(name)
    console.log(name, u.hexDataLength(code), gas)
    const path = '.adder/' + name + '.runtime.hex'
    fs.writeFileSync(path, code.slice(2))
    targets.push([name, addr, path])
  }
  const rows = []
  for (const v of vectors) {
    const row = { name: v.name, depth: v.depth }
    for (const [name, to, path] of targets) {
      let actual
      try {
        actual = await rpc('eth_call', { from, to, data: v.data }, 'latest')
      } catch (e) {
        if (!e.message.includes('revert')) throw e
        actual = 'revert'
      }
      const want = name === 'adder' ? v.expected : v.solidity
      if (actual !== want)
        throw Error(v.name + ' ' + name + ' returned ' + actual + ' expected ' + want)
      const result = execFileSync(
        '../../target/release/evmrun',
        ['call', path, v.data.slice(2)],
        { encoding: 'utf8' },
      )
      const match = /^ret=(\w*) gas=(\d+) err=(.*)/.exec(result)
      if (
        !match ||
        (actual === 'revert'
          ? match[3] !== 'execution reverted'
          : match[3] !== 'none' || '0x' + match[1] !== actual)
      )
        throw Error(v.name + ' ' + result)
      const exec = Number(match[2])
      const tx = await send(to, v.data, actual === 'revert')
      const tokens = [...u.arrayify(v.data)].reduce((s, b) => s + (b ? 4 : 1), 0)
      if (tx !== 21000 + Math.max(10 * tokens, exec + 4 * tokens))
        throw Error(v.name + ' gas ' + tx + ' ' + exec)
      row[name] = { exec, tx, actual }
    }
    if (JSON.stringify(row.solidity) !== JSON.stringify(row.osaka)) throw Error('target mismatch')
    rows.push(row)
    console.log(
      row.name,
      row.depth,
      row.solidity.exec,
      row.solidity.tx,
      row.adder.exec,
      row.adder.tx,
      row.solidity.actual === row.adder.actual ? 'agree' : 'different',
    )
  }
  fs.writeFileSync('.adder/receipts.json', JSON.stringify(rows, null, 2))
}
// Stage a self-contained Forge replay of the same already-compiled runtimes.
const dir = paths.join(bench, 'broadcaster-forge')
fs.mkdirSync(dir + '/test', { recursive: true })
fs.copyFileSync('Compare.t.sol', dir + '/test/Compare.t.sol')
fs.writeFileSync(
  dir + '/foundry.toml',
  `[profile.default]
evm_version = "osaka"
fs_permissions = [{access="read",path="./"}]
`,
)
const binary = (name, hex) => fs.writeFileSync(dir + '/' + name + '.bin', u.arrayify(hex))
binary('adder', read(''))
binary('solidity', reference.deployedBytecode.object)
binary(
  'vectors',
  u.defaultAbiCoder.encode(
    ['bytes[]', 'bytes[]', 'bytes[]'],
    ['data', 'solidity', 'expected'].map((k) =>
      vectors.map((v) => (v[k] === 'revert' ? '0x' : v[k])),
    ),
  ),
)

main().catch((e) => {
  console.error(e)
  process.exitCode = 1
})
