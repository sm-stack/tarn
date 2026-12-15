// Reproduce the deployed key as a second, independent build. Fail if
// either the source or the difference from the GitHub pin changes.
import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { mkdirSync, readFileSync, writeFileSync, copyFileSync } from 'node:fs'

const read = file => readFileSync(file, 'utf8')
const root = '.adder/reference'
const git = read(root + '/contracts/ZkLighterVerifier.sol')
assert.equal(createHash('sha256').update(git).digest('hex'),
  'fb39792a0deb4087c405b90ce831c3b798f12957b90cd22c30ee1a6f04873c8a')
const eth = JSON.parse(read(root + '/mainnet.json')).source_code
assert.equal(createHash('sha256').update(eth).digest('hex'),
  'cf25de48f02b1849ed3b7bbfa677d2264d6f1fe16986ccdc1b77b8c92d92e749')
const constants = source => Object.fromEntries(
  [...source.matchAll(/constant (VK_Q[LK]_COM_[XY]_(?:hi|lo)) = (\d+);/g)].map(([, k, v]) => [k, v]))
const current = constants(eth)
assert.equal(Object.keys(current).length, 8)
let baseline = git
let vk = read('src/Constants.lean')
for (const [key, from] of Object.entries(constants(git))) {
  assert.equal(vk.split(from).length, 2)
  vk = vk.replace(from, current[key])
  baseline = baseline.replace(from, current[key])
}
const code = source => source.replace(/\/\/[^\n]*/g, '').replace(/\s+/g, ' ').trim()
assert.equal(code(baseline), code(eth))
writeFileSync(root + '/contracts/Mainnet.sol', eth)

const project = '.adder/mainnet'
mkdirSync(project + '/src', { recursive: true })
for (const file of ['Main.lean', 'Calls.lean'])
  copyFileSync('src/' + file, project + '/src/' + file)
writeFileSync(project + '/src/Constants.lean', vk)
writeFileSync(project + '/Adder.toml', read('Adder.toml')
  .replace('adder_path = "../.."', 'adder_path = "../../../.."')
  .replace(/(name = "Lighter batch (?:293213|293211)"\nselector = "0x7e4f7a8a"\nreturns = )\[0\]/g, '$1[1]'))
