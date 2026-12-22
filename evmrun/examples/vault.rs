//! Osaka differential runner of tests/vault: packed storage fields and
//! immutable words after the runtime. The model writes bytes of a slot where
//! the source masks words, and the whole storage is compared after each
//! call. `--solc` adds the contract of Reference.sol in lockstep, and its
//! storage layout against the committed lock. Invoke via the Makefile there.
use evmrun::{from_hex, keccak, load_code, World};
use revm::context::result::{ExecutionResult, Output};
use revm::primitives::{address, Address, Bytes, Log, TxKind, U256};
use serde_json::{json, Value};
use std::{collections::BTreeMap, fs};

const PEOPLE: [Address; 3] = [
    address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266"),
    address!("70997970c51812dc3a010c7d01b50e0d17dc79c8"),
    address!("ffffffffffffffffffffffffffffffffffffffff"),
];
const COUNT: usize = 5000;
const SEED: u64 = 0x7a017;

const METHODS: [&str; 7] = [
    "admin()",
    "cap()",
    "fields()",
    "setOwner(address)",
    "setPaused(bool)",
    "setFee(uint256)",
    "deposit(uint256,uint256)",
];

/// Byte offset from the low end and width, as in storage.lock.json.
const OWNER: (usize, usize) = (0, 20);
const PAUSED: (usize, usize) = (20, 1);
const FEE: (usize, usize) = (21, 2);
const NONCE: (usize, usize) = (23, 8);
const LOW: (usize, usize) = (0, 16);
const HIGH: (usize, usize) = (16, 16);

fn get(slot: U256, (at, n): (usize, usize)) -> U256 {
    U256::from_be_slice(&slot.to_be_bytes::<32>()[32 - at - n..32 - at])
}

fn put(slot: &mut U256, (at, n): (usize, usize), v: U256) {
    let mut bytes = slot.to_be_bytes::<32>();
    bytes[32 - at - n..32 - at].copy_from_slice(&v.to_be_bytes::<32>()[32 - n..]);
    *slot = U256::from_be_bytes(bytes);
}

fn word(a: Address) -> U256 {
    U256::from_be_bytes(a.into_word().0)
}

fn bits(n: usize) -> U256 {
    (U256::ONE << n) - U256::ONE
}

#[derive(Debug, Clone)]
struct Tx {
    from: Address,
    value: U256,
    data: Vec<u8>,
}

fn encode(signature: &str, args: &[U256]) -> Vec<u8> {
    let mut bytes = keccak(signature.as_bytes())[..4].to_vec();
    for a in args {
        bytes.extend(a.to_be_bytes::<32>());
    }
    bytes
}

fn tx(from: Address, signature: &str, args: &[U256]) -> Tx {
    Tx { from, value: U256::ZERO, data: encode(signature, args) }
}

#[derive(Debug, Clone)]
struct Model {
    at: Address,
    admin: Address,
    cap: U256,
    slots: [U256; 3],
}

/// Words returned with the logs, or the revert payload.
type Expected = Result<(Vec<U256>, Vec<Log>), Vec<u8>>;

impl Model {
    fn storage(&self) -> BTreeMap<U256, U256> {
        let slots = self.slots.iter().enumerate();
        slots.filter(|(_, v)| !v.is_zero()).map(|(k, &v)| (U256::from(k), v)).collect()
    }

    fn call(&self, t: &Tx, s: &mut [U256; 3]) -> Expected {
        let panic = || encode("Panic(uint256)", &[U256::from(17)]);
        let no = || Err(vec![]);
        let done = Ok((vec![U256::ONE], vec![]));
        let arg = |i: usize| U256::from_be_slice(&t.data[4 + 32 * i..36 + 32 * i]);
        let is = |signature: &str| t.data.starts_with(&keccak(signature.as_bytes())[..4]);
        let has = |n: usize| t.data.len() >= 4 + 32 * n;
        if !t.value.is_zero() {
            return no();
        }
        if is("admin()") {
            return Ok((vec![word(self.admin)], vec![]));
        }
        if is("cap()") {
            return Ok((vec![self.cap], vec![]));
        }
        if is("fields()") {
            let one = [OWNER, PAUSED, FEE, NONCE].map(|f| get(s[0], f));
            let two = [LOW, HIGH].map(|f| get(s[2], f));
            return Ok(([&one[..], &[s[1]], &two].concat(), vec![]));
        }
        if is("deposit(uint256,uint256)") && has(2) {
            let next = get(s[0], NONCE) + U256::ONE;
            let (a, b) = (arg(0), arg(1));
            if get(s[0], PAUSED) == U256::ONE || next > bits(64) || a > bits(128) || b > bits(128) {
                return no();
            }
            let Some(total) = s[1].checked_add(a).and_then(|n| n.checked_add(b)) else {
                return Err(panic());
            };
            if total > self.cap {
                return no();
            }
            put(&mut s[0], NONCE, next);
            s[1] = total;
            put(&mut s[2], LOW, a);
            put(&mut s[2], HIGH, b);
            return Ok((vec![total], vec![]));
        }
        if !has(1) || t.from != self.admin {
            return no();
        }
        if is("setOwner(address)") && arg(0) <= bits(160) {
            put(&mut s[0], OWNER, arg(0));
            return done;
        }
        if is("setPaused(bool)") && arg(0) <= U256::ONE {
            put(&mut s[0], PAUSED, arg(0));
            return done;
        }
        if is("setFee(uint256)") && arg(0) <= bits(16) {
            put(&mut s[0], FEE, arg(0));
            let topics = vec![keccak(b"FeeSet(address,uint256)").into(), t.from.into_word()];
            let data = Bytes::from(arg(0).to_be_bytes::<32>());
            return Ok((vec![U256::ONE], vec![Log::new(self.at, topics, data).unwrap()]));
        }
        no()
    }

    /// A reverted call leaves the slots as they were.
    fn apply(&mut self, t: &Tx) -> Expected {
        let mut next = self.slots;
        let out = self.call(t, &mut next);
        if out.is_ok() {
            self.slots = next;
        }
        out
    }
}

/// Run one transaction and say what differs from the model after it.
fn step(w: &mut World, m: &Model, t: &Tx, expected: &Expected) -> Result<u64, String> {
    let (result, _) = w.transact_to(TxKind::Call(m.at), t.from, t.value, &t.data);
    let gas = result.tx_gas_used();
    let got = match &result {
        ExecutionResult::Success { output, .. } => {
            let words = output.data().chunks(32).map(U256::from_be_slice).collect();
            Ok((words, result.logs().to_vec()))
        }
        ExecutionResult::Revert { output, .. } => Err(output.to_vec()),
        halt => return Err(format!("{t:?} halted {halt:?}")),
    };
    if got != *expected {
        return Err(format!("{t:?} expected {expected:?}, got {got:?}"));
    }
    let storage = w.storage(m.at);
    if storage != m.storage() {
        return Err(format!("{t:?} left {storage:x?}, expected {:x?}", m.storage()));
    }
    Ok(gas)
}

fn world() -> World {
    let mut w = World::new(&[]);
    for a in PEOPLE {
        w.fund(a, U256::from(1_000_000));
    }
    w
}

/// Send the creation transaction and return the new world, the installed
/// code and a model with what the constructor must have stored.
fn create(init: &[u8], admin: Address, owner: U256, cap: U256, paused: U256) -> (World, Model, Vec<u8>) {
    let mut w = world();
    let args = encode("", &[word(admin), owner, cap, paused])[4..].to_vec();
    let result = w.transact_to(TxKind::Create, PEOPLE[1], U256::ZERO, &[init, &args].concat()).0;
    let ExecutionResult::Success { output: Output::Create(_, Some(at)), .. } = &result else {
        panic!("creation failed {result:?}")
    };
    let mut m = Model { at: *at, admin, cap, slots: [U256::ZERO; 3] };
    put(&mut m.slots[0], OWNER, owner);
    put(&mut m.slots[0], PAUSED, paused);
    assert_eq!(w.storage(*at), m.storage());
    assert!(result.logs().is_empty());
    let code = w.code_at(*at);
    (w, m, code)
}

fn refused(init: &[u8], value: U256, args: &[U256]) {
    let mut w = world();
    let args = encode("", args)[4..].to_vec();
    let result = w.transact_to(TxKind::Create, PEOPLE[1], value, &[init, &args].concat()).0;
    let ExecutionResult::Revert { output, .. } = &result else {
        panic!("expected a revert, got {result:?}")
    };
    let at = PEOPLE[1].create(0);
    assert!(output.is_empty() && w.code_at(at).is_empty() && w.storage(at).is_empty());
}

/// Every setter over words with all their bits set, and with none.
fn directed(admin: Address) -> Vec<Tx> {
    let other = PEOPLE[1];
    let one = U256::ONE;
    let mut all = vec![];
    for n in [bits(256), U256::ZERO] {
        for (signature, width) in [("setOwner(address)", 160), ("setPaused(bool)", 1), ("setFee(uint256)", 16)] {
            all.push(tx(admin, signature, &[n & bits(width)]));
            all.push(tx(admin, "fields()", &[]));
            all.push(tx(admin, signature, &[bits(width) + one]));
            all.push(tx(other, signature, &[n & bits(width)]));
        }
        let half = n & bits(128);
        all.push(tx(other, "setPaused(bool)", &[U256::ZERO]));
        all.push(tx(admin, "setPaused(bool)", &[U256::ZERO]));
        all.push(tx(other, "deposit(uint256,uint256)", &[half, U256::ZERO]));
        all.push(tx(other, "deposit(uint256,uint256)", &[U256::ZERO, half]));
        all.push(tx(other, "deposit(uint256,uint256)", &[U256::from(5), U256::from(7)]));
        all.push(tx(other, "deposit(uint256,uint256)", &[bits(128) + one, one]));
        all.push(tx(other, "deposit(uint256,uint256)", &[one, bits(128) + one]));
        all.push(tx(other, "fields()", &[]));
        all.push(tx(other, "admin()", &[]));
        all.push(tx(other, "cap()", &[]));
    }
    for t in all.clone() {
        all.push(Tx { value: one, ..t.clone() });
        if t.data.len() > 4 {
            all.push(Tx { data: t.data[..t.data.len() - 1].to_vec(), ..t.clone() });
        }
        all.push(Tx { data: [&t.data[..], &[0xff]].concat(), ..t });
    }
    all.push(Tx { from: admin, value: U256::ZERO, data: vec![] });
    all.push(Tx { from: admin, value: U256::ZERO, data: vec![1, 2, 3, 4] });
    all
}

fn draw(seed: &mut u64) -> u64 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed
}

fn random(seed: &mut u64, admin: Address) -> Tx {
    let kind = draw(seed) % 8;
    let from = if draw(seed) % 5 == 0 { PEOPLE[draw(seed) as usize % 3] } else { admin };
    let mut wide = |n: usize| {
        let v = U256::from_limbs([(); 4].map(|_| draw(seed)));
        // One time in eight, a bit too many.
        if draw(seed) % 8 == 0 { v & bits(n + 1) } else { v & bits(n) }
    };
    match kind {
        0 | 1 => tx(from, "setOwner(address)", &[wide(160)]),
        2 => tx(from, "setPaused(bool)", &[wide(1)]),
        3 => tx(from, "setPaused(bool)", &[U256::ZERO]),
        4 | 5 => tx(from, "setFee(uint256)", &[wide(16)]),
        _ => tx(from, "deposit(uint256,uint256)", &[wide(128), wide(128)]),
    }
}

/// Install three words the setters did not write, the unused byte included.
fn preload(w: &mut World, m: &mut Model, slots: [U256; 3]) {
    for (k, v) in slots.into_iter().enumerate() {
        w.set_storage(m.at, U256::from(k), v);
    }
    m.slots = slots;
}

/// Slot 0 with every bit set but the seven upper ones of the flag's byte.
fn full() -> U256 {
    let mut w = U256::MAX;
    put(&mut w, PAUSED, U256::ONE);
    put(&mut w, NONCE, bits(64) - U256::from(9));
    w
}

fn starts() -> [[U256; 3]; 3] {
    [[U256::ZERO; 3], [full(), U256::from(3), U256::MAX], [full(), U256::MAX - U256::from(3), U256::ZERO]]
}

/// A code with its words installed as it is, over all the directed calls.
fn agrees(code: &[u8], admin: Address, cap: U256) -> Result<(), String> {
    let data = encode("", &[word(admin), cap])[4..].to_vec();
    for slots in starts() {
        let mut m = Model { at: evmrun::TARGET, admin, cap, slots };
        let mut w = world();
        w.deploy(m.at, &[code, &data].concat());
        preload(&mut w, &mut m, slots);
        for t in directed(admin) {
            let expected = m.apply(&t);
            step(&mut w, &m, &t, &expected)?;
        }
    }
    Ok(())
}

/// What the checker refuses in Negative.lean is wrong on the chain as well.
fn mutants(code: &[u8]) {
    let (admin, cap) = (PEOPLE[2], (U256::ONE << 130) + U256::from(0x1234));
    agrees(code, admin, cap).unwrap();
    let keep = |bits_: U256, at: usize| {
        let mut code = vec![0x7f];
        code.extend((!(bits_ << at)).to_be_bytes::<32>());
        code
    };
    let fee = keep(bits(16), 168);
    // A PUSH2 of a place counted from the words after the runtime.
    let at = |place: i32| [&[0x61][..], &((code.len() as i32 + place) as u16).to_be_bytes()].concat();
    let cases: [(&str, Vec<u8>, Vec<u8>); 12] = [
        ("write shift", vec![0x60, 0xa8, 0x1b], vec![0x60, 0xa0, 0x1b]),
        ("nonce clobbered", fee.clone(), keep(bits(24), 168)),
        ("flag clobbered", fee.clone(), keep(bits(24), 160)),
        ("nothing kept", fee.clone(), keep(U256::MAX, 0)),
        ("old field kept", fee, keep(U256::ZERO, 0)),
        ("read shift", vec![0x60, 0xa8, 0x1c], vec![0x60, 0xb0, 0x1c]),
        ("read mask", vec![0x61, 0xff, 0xff, 0x16], vec![0x61, 0x7f, 0xff, 0x16]),
        ("word 0 a byte early", at(0), at(-1)),
        ("word 0 a byte late", at(0), at(1)),
        ("word 1 for word 0", at(0), at(32)),
        ("past the end", at(32), at(64)),
        ("from calldata", [at(32), vec![0x5f, 0x39]].concat(), [at(32), vec![0x5f, 0x37]].concat()),
    ];
    for (name, old, new) in &cases {
        let at = code.windows(old.len()).position(|w| w == old).unwrap_or_else(|| panic!("{name} does not apply"));
        let mut bad = code.to_vec();
        bad[at..at + new.len()].copy_from_slice(new);
        assert!(agrees(&bad, admin, cap).is_err(), "{name} makes no difference");
    }
    println!("{} changed codes differ from the model, the original does not", cases.len());
}

/// The worlds of our code and of any other init code, call by call.
fn differential(inits: &[Vec<u8>], runtime: &[u8]) {
    let caps = [U256::MAX, (U256::ONE << 131) + U256::ONE, U256::ZERO];
    let (mut count, mut ok) = (0, 0);
    // Successful calls of each method, and what they cost on each side.
    let mut costs = BTreeMap::<&str, (u64, Vec<u64>)>::new();
    let mut seed = SEED;
    for (round, (slots, cap)) in starts().into_iter().zip(caps).enumerate() {
        let admin = PEOPLE[[0, 2, 0][round]];
        let paused = U256::from(round % 2);
        let mut sides: Vec<_> =
            inits.iter().map(|init| create(init, admin, word(PEOPLE[round]), cap, paused)).collect();
        // The account's code is the proved runtime and then the two words.
        let words = encode("", &[word(admin), cap])[4..].to_vec();
        assert_eq!(sides[0].2, [runtime, &words].concat());
        let calls = directed(admin);
        let extra = (COUNT / 3 + 1).saturating_sub(2 * calls.len());
        let randoms: Vec<_> = (0..extra).map(|_| random(&mut seed, admin)).collect();
        // First from what the constructor left, then from full words.
        for (i, t) in calls.iter().chain(&calls).chain(&randoms).enumerate() {
            for (side, (w, m, _)) in sides.iter_mut().enumerate() {
                if i == calls.len() {
                    preload(w, m, slots);
                }
                let expected = m.apply(t);
                let gas = step(w, m, t, &expected).unwrap_or_else(|e| panic!("side {side}: {e}"));
                if expected.is_ok() {
                    let name = METHODS.iter().find(|s| t.data.starts_with(&keccak(s.as_bytes())[..4])).unwrap();
                    let row = costs.entry(name).or_insert((0, vec![0; inits.len()]));
                    row.0 += u64::from(side == 0);
                    row.1[side] += gas;
                }
                if side == 0 {
                    count += 1;
                    ok += usize::from(expected.is_ok());
                }
            }
        }
    }
    println!("{count} Osaka calls after 3 creations, {ok} success, {} revert (seed {SEED:#x})", count - ok);
    if inits.len() > 1 {
        println!("Mean receipt gas of the successful calls\n| Method | Calls | Tarn | solc |");
        for (name, (n, gas)) in costs {
            println!("| {name} | {n} | {} | {} |", gas[0] / n, gas[1] / n);
        }
    }
    let (a, one) = (word(PEOPLE[0]), U256::ONE);
    for init in inits {
        refused(init, one, &[a, a, one, one]);
        refused(init, U256::ZERO, &[bits(160) + one, a, one, one]);
        refused(init, U256::ZERO, &[a, bits(160) + one, one, one]);
        refused(init, U256::ZERO, &[a, a, one, U256::from(2)]);
    }
}

fn artifact(name: &str) -> Value {
    let file = format!("out/reference/out/Reference.sol/{name}.json");
    serde_json::from_str(&fs::read_to_string(file).unwrap()).unwrap()
}

/// Every field's slot, offset, width and type against what solc assigns.
fn layout(probe: &Value) {
    let layout = &probe["storageLayout"];
    let number = |v: &Value| v.as_str().unwrap().parse::<usize>().unwrap();
    let fields: Vec<_> = layout["storage"].as_array().unwrap().iter().map(|field| {
        let ty = &layout["types"][field["type"].as_str().unwrap()];
        json!({"slot": number(&field["slot"]), "name": field["label"], "offset": field["offset"],
            "type": ty["label"], "bytes": number(&ty["numberOfBytes"]), "mappingBase": null})
    }).collect();
    let lock: Value = serde_json::from_str(&fs::read_to_string("storage.lock.json").unwrap()).unwrap();
    assert_eq!(lock, json!({"version": 1, "fields": fields}));
    println!("solc layout matches the lock in all {} fields", fields.len());
}

fn main() {
    let runtime = load_code("formal/Witness.hex");
    let init = load_code("out/Creation.hex");
    match std::env::args().nth(1).as_deref() {
        None => {
            differential(&[init], &runtime);
            mutants(&runtime);
        }
        Some("--solc") => {
            let reference = artifact("Reference");
            layout(&reference);
            let other = from_hex(reference["bytecode"]["object"].as_str().unwrap());
            println!("Init code: Tarn {} B, solc {} B", init.len(), other.len());
            differential(&[init, other], &runtime);
        }
        _ => panic!("expected no arguments or --solc"),
    }
}
