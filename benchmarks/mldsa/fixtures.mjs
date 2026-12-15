// Regenerate public inputs from a local checkout of the pinned Fireblocks tree.
// Only vecgen.py (the seed and padding fixtures) needs upstream's Python dependencies.
import { execFileSync } from "node:child_process";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { resolve } from "node:path";
import assert from "node:assert/strict";

const upstream = resolve(process.argv[2]);
const run = (cmd, args) => execFileSync(cmd, args, { cwd: upstream, encoding: "utf8" }).trim();
assert.equal(run("git", ["rev-parse", "HEAD"]), "cca262b537a5ac2ee55efb427e5c61de0308e566");
const read = path => readFileSync(resolve(upstream, path), "utf8");
const python = process.env.PYTHON || "python3";
function input(pk, signature, message) {
  const blob = run(python, ["prepare/prepare.py", pk]);
  assert.equal(blob.length, 20545 * 2);
  assert.equal(blob.slice(0, 2), "00");
  assert.equal(signature.length, 2420 * 2);
  return Buffer.from(blob.slice(2) + signature + message, "hex");
}

const dest = "test/vectors";
// Each shard contains consecutive uint16 big-endian lengths and raw kernel inputs.
function shard(name, inputs) {
  const records = inputs.flatMap(data => {
    const size = Buffer.alloc(2);
    size.writeUInt16BE(data.length);
    return [size, data];
  });
  writeFileSync(`${dest}/${name}.bin`, Buffer.concat(records));
}

mkdirSync(dest, { recursive: true });
const records = read("pythonref/assets/PQCsignKAT_Dilithium2.rsp").split("count = ").slice(1);
assert.equal(records.length, 100);
const manifest = readFileSync("Adder.toml", "utf8").split("[[test]]").slice(1);
const kats = records.map((record, i) => {
  const test = manifest.find(t => t.includes(`"Fireblocks KAT ${i}"`));
  const { pk, msg, sm } = Object.fromEntries(record.split("\n").map(line => line.split(" = ")));
  assert(sm.endsWith(msg));
  const data = input(pk, sm.slice(0, -msg.length), msg);
  if (test) assert.equal(test.match(/(?<=0x)[0-9a-f]{64}/g).join(""), data.toString("hex"));
  return data;
});
for (let start = 0; start < kats.length; start += 25) {
  shard("kat" + start, kats.slice(start, start + 25));
}

const acvp = JSON.parse(read("tools/fixtures/acvp_data/mldsa44.json"));
assert.equal(acvp.sigVer.pure.length, 15);
shard("sigVer", acvp.sigVer.pure.map(v => {
  assert(!v.testPassed || v.context.length > 0);
  return input(v.pk, v.signature, v.message);
}));
for (const group of ["sigGen", "tr1"]) {
  for (const v of acvp[group].pure.filter(v => !v.context)) {
    writeFileSync(`${dest}/${group}-${v.tcId}.bin`, input(v.pk, v.signature, v.message));
  }
}
// ABI (signature, prepared payload, message), as in upstream E2E.t.sol.
function seedVector(message) {
  const encoded = Buffer.from(run(python, ["tools/fixtures/vecgen.py", "seed",
    "cafe".repeat(16), "0x" + message]), "hex");
  function field(offset) {
    const start = encoded.readUInt32BE(offset + 28);
    const length = encoded.readUInt32BE(start + 28);
    return encoded.subarray(start + 32, start + 32 + length);
  }
  assert.deepEqual([field(32).length, field(0).length], [20544, 2420]);
  assert.equal(field(64).toString("hex"), message);
  return Buffer.concat([field(32), field(0), field(64)]);
}
const seed = seedVector("1111222233334444".repeat(4));
writeFileSync(`${dest}/seed.bin`, seed);
// tr || 00 00 consumes 66 bytes of the first 136-byte block.
for (const n of [0, 69, 70, 71]) {
  const vector = seedVector("00".repeat(n));
  assert.deepEqual(vector.subarray(0, 20544), seed.subarray(0, 20544));
  writeFileSync(`${dest}/zero-${n}.sig`, vector.subarray(20544, 20544 + 2420));
}
