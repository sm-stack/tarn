// Run against an ephemeral local Osaka chain. No external RPC or keys.
import { spawn, execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { once } from 'node:events';
import { readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import assert from 'node:assert/strict';

const read = file => readFileSync(file, 'utf8').trim();
const hex = file => '0x' + read('.adder/' + file + '.hex');
const proxy = '0x4e59b44847b379578588920ca78fbf26c0b4956c';
const word = n => BigInt(n).toString(16).padStart(64, '0');

// The profile and both gas runners must measure the same public fixture.
const words = Array.from(read('Adder.toml').matchAll(/"0x([0-9a-f]{64})"/g), m => m[1]);
assert.equal('0x' + words.join(''), hex('kat16'));

async function shakeProbe(call, deploy, root) {
  const sources = { 'Measure.sol': { content: read('Measure.sol') } };
  for (const name of ['ZKNOX_shake.sol', 'ZKNOX_HashToPoint.sol', 'ZKNOX_falcon_utils.sol']) {
    sources[name] = { content: read(join(root, 'src', name)) };
  }
  const settings = {
    viaIR: true, optimizer: { enabled: true, runs: 500 }, evmVersion: 'osaka',
    outputSelection: { '*': { '*': ['evm.bytecode.object'] } }
  };
  const output = JSON.parse(execFileSync(process.env.SOLC || 'solc', ['--standard-json'], {
    input: JSON.stringify({ language: 'Solidity', sources, settings })
  }));
  assert.ok(output.contracts, JSON.stringify(output.errors));
  const init = output.contracts['Measure.sol'].Measure.evm.bytecode.object;
  const to = await deploy(init);
  const perm = await call(to, '0x');
  assert.equal(BigInt('0x' + perm.slice(66, 130)), 0xf1258f7940e1dde7n);
  console.log('Upstream f1600(0) delta', Number(perm.slice(0, 66)));

  const bytes = Buffer.from(hex('kat0').slice(2), 'hex').subarray(1028, 1101);
  const response = await call(to, '0x' + bytes.toString('hex'));
  const stream = createHash('shake256', { outputLength: 2048 }).update(bytes).digest();
  const c = [];
  let offset = 0;
  while (c.length < 512) {
    const x = stream.readUInt16BE(offset);
    offset += 2;
    if (x < 61445) c.push(x % 12289);
  }
  assert.equal(response.slice(66), word(64) + word(512) + c.map(word).join(''));
  console.log('Upstream SHAKE256 HashToPoint KAT 0 delta', Number(response.slice(0, 66)),
              'squeezed blocks', Math.ceil(offset / 136));
}

const node = spawn('anvil', ['--hardfork', 'osaka', '--host', '127.0.0.1',
  '--port', '0', '--threads', '2'], { stdio: ['ignore', 'pipe', 'inherit'] });
try {
  const port = await new Promise((resolve, reject) => {
    node.on('exit', () => reject(Error('anvil exited')));
    node.stdout.on('data', chunk => {
      const m = chunk.toString().match(/Listening on 127.0.0.1:(\d+)/);
      if (m) resolve(m[1]);
    });
    setTimeout(() => reject(Error('anvil timeout')), 10000).unref();
  });
  async function rpc(method, ...params) {
    const res = await (await fetch('http://127.0.0.1:' + port, {
      method: 'POST', headers: { 'content-type': 'application/json' },
      body: JSON.stringify({ jsonrpc: '2.0', id: 1, method, params })
    })).json();
    assert.ok(!res.error, JSON.stringify(res.error));
    return res.result;
  }
  const [from] = await rpc('eth_accounts');
  const call = (to, data) => rpc('eth_call', { from, to, data }, 'latest');
  async function send(name, to, data) {
    const hash = await rpc('eth_sendTransaction', { from, to, data, gas: '0x800000' });
    let receipt;
    for (let i = 0; i < 100 && !receipt; ++i) {
      receipt = await rpc('eth_getTransactionReceipt', hash);
      if (!receipt) await new Promise(resolve => setTimeout(resolve, 25));
    }
    assert.ok(receipt, 'missing receipt for ' + hash);
    assert.equal(receipt.status, '0x1');
    const bytes = Buffer.from(data.slice(2), 'hex');
    const calldata = bytes.reduce((sum, x) => sum + (x === 0 ? 4 : 16), 0);
    const tx = Number(receipt.gasUsed);
    assert.ok(tx > 21000 + calldata * 2.5); // EIP-7623 floor inactive
    const execution = tx - 21000 - calldata;
    if (name) assert.equal(execution, Number(read('.adder/' + name + '.gas')), 'revm vs Anvil');
    console.log(name || 'SHAKE probe deployment', { bytes: bytes.length, execution, calldata, tx });
  }
  async function deploy(init, name) {
    const data = '0x' + word(0) + init;
    const to = await call(proxy, data);
    await send(name, proxy, data);
    return to;
  }
  const address = await deploy(hex('out/falcon512.creation').slice(2), 'CREATE2');
  console.log('Verifier', address);
  const code = await rpc('eth_getCode', address, 'latest');
  assert.equal(code, hex('out/falcon512'));
  writeFileSync('.adder/deployed.hex', code.slice(2));
  const mutant = Buffer.from(code.slice(2), 'hex');
  writeFileSync('.adder/short.hex', mutant.subarray(0, -1).toString('hex'));
  mutant[mutant.length - 1] ^= 1;
  writeFileSync('.adder/flip.hex', mutant.toString('hex'));
  for (const name of ['kat0', 'kat16', 'norm34034726', 'norm34034727']) {
    const data = hex(name);
    assert.equal(await call(address, data), '0x' + word(name === 'norm34034727' ? 0 : 1));
    await send(name, address, data);
  }
  if (process.argv[2]) await shakeProbe(call, deploy, process.argv[2]);
} finally {
  if (node.exitCode === null) {
    node.kill();
    await once(node, 'exit');
  }
}
