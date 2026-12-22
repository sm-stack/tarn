//! Osaka differential runner of tests/batch, tests/erc721 and tests/permit,
//! run from the fixture it is named. The model keeps a storage of its own,
//! and result, logs and every slot are compared after each call.
//! `--solc` adds the contract of Reference.sol in lockstep, and its storage
//! layout against the committed lock. Signatures are made here, by affine
//! secp256k1 that shares no code with the precompile.
use evmrun::{from_hex, keccak, load_code, World};
use revm::context::result::{ExecutionResult, Output};
use revm::primitives::{address, Address, Bytes, Log, TxKind, B256, U256};
use serde_json::{json, Value};
use std::{collections::BTreeMap, fs};

const PEOPLE: [Address; 4] = [
    address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266"),
    address!("70997970c51812dc3a010c7d01b50e0d17dc79c8"),
    address!("ffffffffffffffffffffffffffffffffffffffff"),
    address!("3c44cdddb6a900fa2b585dd299e03d12fa4293bc"),
];
const ZERO: Address = Address::ZERO;
const SEED: u64 = 0x5eed;
const RANDOM: usize = 1500;

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn word(a: Address) -> U256 {
    U256::from_be_bytes(a.into_word().0)
}

fn join(words: &[U256]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_be_bytes::<32>()).collect()
}

fn hash(words: &[U256]) -> U256 {
    U256::from_be_bytes(keccak(&join(words)))
}

fn entry(key: U256, base: U256) -> U256 {
    hash(&[key, base])
}

fn encode(signature: &str, args: &[U256]) -> Vec<u8> {
    [&keccak(signature.as_bytes())[..4], &join(args)].concat()
}

fn panic() -> Vec<u8> {
    encode("Panic(uint256)", &[n(17)])
}

#[derive(Debug, Clone)]
struct Tx {
    /// The row it counts for in the table of gas.
    name: String,
    from: Address,
    value: U256,
    data: Vec<u8>,
    /// An encoding solc's decoder takes and ours refuses, or the reverse.
    ours: bool,
}

fn tx(from: Address, signature: &str, args: &[U256]) -> Tx {
    let name = signature.split('(').next().unwrap().into();
    Tx { name, from, value: U256::ZERO, data: encode(signature, args), ours: false }
}

type Slots = BTreeMap<U256, U256>;
/// Words returned with the logs, or the revert payload.
type Expected = Result<(Vec<U256>, Vec<Log>), Vec<u8>>;

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Batch,
    Nft,
    Permit,
}

#[derive(Clone)]
struct Model {
    kind: Kind,
    at: Address,
    minter: Address,
    slots: Slots,
}

fn get(s: &Slots, k: U256) -> U256 {
    s.get(&k).copied().unwrap_or_default()
}

fn put(s: &mut Slots, k: U256, v: U256) {
    s.insert(k, v);
}

fn add(s: &mut Slots, k: U256, v: U256) -> Result<(), Vec<u8>> {
    let sum = get(s, k).checked_add(v).ok_or_else(panic)?;
    put(s, k, sum);
    Ok(())
}

fn sub(s: &mut Slots, k: U256, v: U256) -> Result<(), Vec<u8>> {
    let left = get(s, k).checked_sub(v).ok_or_else(panic)?;
    put(s, k, left);
    Ok(())
}

fn ask(ok: bool) -> Result<(), Vec<u8>> {
    if ok { Ok(()) } else { Err(vec![]) }
}

/// The array in head slot `i` of `w`, by the rules of the decoder: aligned,
/// past the head and wholly inside the calldata.
fn array(data: &[u8], w: usize, i: usize) -> Result<Vec<U256>, Vec<u8>> {
    let args = &data[4..];
    let at = |k: usize| U256::from_be_slice(&args[k..k + 32]);
    let rel = at(32 * i);
    ask(rel >= n(32 * w as u64) && rel <= n(args.len() as u64) && rel % n(32) == U256::ZERO)?;
    let start = rel.to::<usize>() + 32;
    ask(start <= args.len())?;
    let len = at(start - 32);
    ask(len <= n(((args.len() - start) / 32) as u64))?;
    Ok((0..len.to::<usize>()).map(|k| at(start + 32 * k)).collect())
}

impl Model {
    fn log(&self, signature: &str, topics: &[U256], data: &[U256]) -> Log {
        let topics = [U256::from_be_bytes(keccak(signature.as_bytes()))].iter().chain(topics).map(|&t| B256::from(t)).collect();
        Log::new(self.at, topics, Bytes::from(join(data))).unwrap()
    }

    fn domain(&self) -> U256 {
        let text = |s: &str| U256::from_be_bytes(keccak(s.as_bytes()));
        hash(&[text("EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)"),
            text("Tarn Permit"), text("1"), n(1), word(self.at)])
    }

    /// What the owner signs, for the nonce given.
    fn digest(&self, owner: U256, spender: U256, value: U256, nonce: U256, deadline: U256) -> U256 {
        let kind = keccak(b"Permit(address owner,address spender,uint256 value,uint256 nonce,uint256 deadline)");
        let body = hash(&[U256::from_be_bytes(kind), owner, spender, value, nonce, deadline]);
        U256::from_be_bytes(keccak(&[&[0x19, 1][..], &join(&[self.domain(), body])].concat()))
    }

    fn call(&self, t: &Tx, s: &mut Slots) -> Expected {
        let is = |signature: &str| t.data.starts_with(&keccak(signature.as_bytes())[..4]);
        let arg = |i: usize| U256::from_be_slice(&t.data[4 + 32 * i..36 + 32 * i]);
        let has = |k: usize| ask(t.data.len() >= 4 + 32 * k);
        let who = |i: usize| ask(arg(i) >> 160 == U256::ZERO).map(|_| arg(i));
        let me = word(t.from);
        let done = |logs| Ok((vec![], logs));
        ask(t.value.is_zero())?;
        match self.kind {
            Kind::Batch => {
                let moved = |a, b, v| self.log("Transfer(address,address,uint256)", &[a, b], &[v]);
                if is("totalSupply()") {
                    return Ok((vec![get(s, n(0))], vec![]));
                }
                if is("balanceOf(address)") {
                    has(1)?;
                    return Ok((vec![get(s, entry(who(0)?, n(1)))], vec![]));
                }
                ask(is("batchTransfer(address[],uint256[])"))?;
                has(2)?;
                let (to, amounts) = (array(&t.data, 2, 0)?, array(&t.data, 2, 1)?);
                ask(to.len() == amounts.len())?;
                let (mut total, mut logs) = (U256::ZERO, vec![]);
                for (&dst, &v) in to.iter().zip(&amounts) {
                    ask(dst >> 160 == U256::ZERO)?;
                    total = total.checked_add(v).ok_or_else(panic)?;
                    add(s, entry(dst, n(1)), v)?;
                    logs.push(moved(me, dst, v));
                }
                sub(s, entry(me, n(1)), total)?;
                Ok((vec![total], logs))
            }
            Kind::Nft => {
                let moved = |a, b, id| self.log("Transfer(address,address,uint256)", &[a, b, id], &[]);
                if is("balanceOf(address)") {
                    has(1)?;
                    let a = who(0)?;
                    ask(!a.is_zero())?;
                    return Ok((vec![get(s, entry(a, n(1)))], vec![]));
                }
                let views = is("ownerOf(uint256)") || is("getApproved(uint256)");
                if views {
                    has(1)?;
                    let owner = get(s, entry(arg(0), n(0)));
                    ask(!owner.is_zero())?;
                    let out = if is("ownerOf(uint256)") { owner } else { get(s, entry(arg(0), n(2))) };
                    return Ok((vec![out], vec![]));
                }
                if is("transferFrom(address,address,uint256)") {
                    has(3)?;
                    let (src, dst, id) = (who(0)?, who(1)?, arg(2));
                    let owner = get(s, entry(id, n(0)));
                    let approved = entry(id, n(2));
                    ask(!owner.is_zero() && owner == src && !dst.is_zero() && (me == src || me == get(s, approved)))?;
                    put(s, approved, U256::ZERO);
                    sub(s, entry(src, n(1)), n(1))?;
                    add(s, entry(dst, n(1)), n(1))?;
                    put(s, entry(id, n(0)), dst);
                    return done(vec![moved(src, dst, id)]);
                }
                let (approve, mint) = (is("approve(address,uint256)"), is("mint(address,uint256)"));
                ask(approve || mint)?;
                has(2)?;
                let (a, id) = (who(0)?, arg(1));
                let owner = get(s, entry(id, n(0)));
                if approve {
                    ask(!owner.is_zero() && owner == me)?;
                    put(s, entry(id, n(2)), a);
                    return done(vec![self.log("Approval(address,address,uint256)", &[me, a, id], &[])]);
                }
                ask(t.from == self.minter && !a.is_zero() && owner.is_zero())?;
                add(s, entry(a, n(1)), n(1))?;
                put(s, entry(id, n(0)), a);
                done(vec![moved(n(0), a, id)])
            }
            Kind::Permit => {
                let allowed = |a: U256, b: U256| entry(b, entry(a, n(2)));
                if is("totalSupply()") {
                    return Ok((vec![get(s, n(0))], vec![]));
                }
                if is("DOMAIN_SEPARATOR()") {
                    return Ok((vec![self.domain()], vec![]));
                }
                if is("balanceOf(address)") || is("nonces(address)") {
                    has(1)?;
                    let base = if is("nonces(address)") { n(3) } else { n(1) };
                    return Ok((vec![get(s, entry(who(0)?, base))], vec![]));
                }
                if is("allowance(address,address)") {
                    has(2)?;
                    return Ok((vec![get(s, allowed(who(0)?, who(1)?))], vec![]));
                }
                if is("transferFrom(address,address,uint256)") {
                    has(3)?;
                    let (src, dst, v) = (who(0)?, who(1)?, arg(2));
                    sub(s, allowed(src, me), v)?;
                    sub(s, entry(src, n(1)), v)?;
                    add(s, entry(dst, n(1)), v)?;
                    let log = self.log("Transfer(address,address,uint256)", &[src, dst], &[v]);
                    return Ok((vec![n(1)], vec![log]));
                }
                ask(is("permit(address,address,uint256,uint256,uint8,bytes32,bytes32)"))?;
                has(7)?;
                let (owner, spender, value, deadline) = (who(0)?, who(1)?, arg(2), arg(3));
                ask(arg(4) < n(256) && deadline >= n(1) && arg(6) <= curve::N >> 1)?;
                let nonce = get(s, entry(owner, n(3)));
                let digest = self.digest(owner, spender, value, nonce, deadline);
                ask(curve::recover(digest, arg(4), arg(5), arg(6)) == Some(owner))?;
                put(s, entry(owner, n(3)), nonce.checked_add(n(1)).ok_or_else(panic)?);
                put(s, allowed(owner, spender), value);
                done(vec![self.log("Approval(address,address,uint256)", &[owner, spender], &[value])])
            }
        }
    }

    /// A reverted call leaves the slots as they were.
    fn apply(&mut self, t: &Tx) -> Expected {
        let mut next = self.slots.clone();
        let out = self.call(t, &mut next);
        if out.is_ok() {
            next.retain(|_, v| !v.is_zero());
            self.slots = next;
        }
        out
    }
}

/// Affine secp256k1, for the signatures of the tests and for the model.
mod curve {
    use super::{keccak, U256};
    use revm::primitives::uint;

    uint! {
        const P: U256 = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f_U256;
        pub const N: U256 = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141_U256;
        const G: (U256, U256) = (
            0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798_U256,
            0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8_U256);
    }
    type Point = Option<(U256, U256)>;

    fn minus(a: U256, b: U256, m: U256) -> U256 {
        a.add_mod(m - b % m, m)
    }

    fn plus(a: Point, b: Point) -> Point {
        let (Some((x1, y1)), Some((x2, y2))) = (a, b) else { return a.or(b) };
        let slope = if x1 != x2 {
            minus(y2, y1, P).mul_mod(minus(x2, x1, P).inv_mod(P)?, P)
        } else if y1 == y2 {
            x1.mul_mod(x1, P).mul_mod(U256::from(3), P).mul_mod(y1.add_mod(y1, P).inv_mod(P)?, P)
        } else {
            return None;
        };
        let x = minus(minus(slope.mul_mod(slope, P), x1, P), x2, P);
        Some((x, minus(slope.mul_mod(minus(x1, x, P), P), y1, P)))
    }

    fn times(mut k: U256, mut a: Point) -> Point {
        let mut sum = None;
        while !k.is_zero() {
            if k.bit(0) {
                sum = plus(sum, a);
            }
            a = plus(a, a);
            k >>= 1;
        }
        sum
    }

    fn owner(q: (U256, U256)) -> U256 {
        U256::from_be_bytes(keccak(&super::join(&[q.0, q.1]))) & (U256::MAX >> 96)
    }

    pub fn address(key: U256) -> U256 {
        owner(times(key, Some(G)).unwrap())
    }

    /// The low signature under the nonce `k`: v, r and s.
    pub fn sign(digest: U256, key: U256, k: U256) -> [U256; 3] {
        let (x, y) = times(k, Some(G)).unwrap();
        let s = k.inv_mod(N).unwrap().mul_mod(digest.add_mod(x.mul_mod(key, N), N), N);
        let odd = y.bit(0);
        assert!(x < N && !s.is_zero());
        let (s, odd) = if s > N >> 1 { (N - s, !odd) } else { (s, odd) };
        [U256::from(27 + odd as u8), x, s]
    }

    pub fn recover(digest: U256, v: U256, r: U256, s: U256) -> Option<U256> {
        if v != U256::from(27) && v != U256::from(28) || r.is_zero() || s.is_zero() || r >= N || s >= N {
            return None;
        }
        let square = r.pow_mod(U256::from(3), P).add_mod(U256::from(7), P);
        let mut y = square.pow_mod((P + U256::from(1)) >> 2, P);
        if y.mul_mod(y, P) != square {
            return None;
        }
        if y.bit(0) != (v == U256::from(28)) {
            y = P - y;
        }
        let inv = r.inv_mod(N)?;
        let minus_e = minus(U256::ZERO, digest, N);
        plus(times(s.mul_mod(inv, N), Some((r, y))), times(minus_e.mul_mod(inv, N), Some(G))).map(owner)
    }
}

/// Run one transaction and say what differs from the model after it.
fn step(w: &mut World, m: &Model, t: &Tx, expected: &Expected) -> Result<u64, String> {
    let (result, _) = w.transact_to(TxKind::Call(m.at), t.from, t.value, &t.data);
    let gas = result.tx_gas_used();
    let got = match &result {
        ExecutionResult::Success { output, .. } => {
            Ok((output.data().chunks(32).map(U256::from_be_slice).collect(), result.logs().to_vec()))
        }
        ExecutionResult::Revert { output, .. } => Err(output.to_vec()),
        halt => return Err(format!("{t:x?} halted {halt:?}")),
    };
    if got != *expected {
        return Err(format!("{t:x?} expected {expected:x?}, got {got:x?}"));
    }
    if w.storage(m.at) != m.slots {
        return Err(format!("{t:x?} left {:x?}, expected {:x?}", w.storage(m.at), m.slots));
    }
    Ok(gas)
}

const SUPPLY: u64 = 1 << 40;
/// The key of the account that owns the supply, and of another.
const KEYS: [u64; 2] = [0xa11ce, 0xb0b];

fn holder(kind: Kind) -> Address {
    match kind {
        Kind::Permit => Address::from_word(curve::address(n(KEYS[0])).into()),
        _ => PEOPLE[0],
    }
}

fn arguments(kind: Kind) -> Vec<U256> {
    let mut args = vec![word(holder(kind))];
    if kind != Kind::Nft {
        args.push(n(SUPPLY));
    }
    args
}

fn world(kind: Kind) -> World {
    let mut w = World::new(&[]);
    for a in PEOPLE.into_iter().chain([holder(kind)]) {
        w.fund(a, n(1_000_000));
    }
    w
}

/// Send the creation transaction and check what it stored and logged.
fn create(kind: Kind, init: &[u8]) -> (World, Model) {
    let mut w = world(kind);
    let data = [init, &join(&arguments(kind))].concat();
    let result = w.transact_to(TxKind::Create, PEOPLE[1], U256::ZERO, &data).0;
    let ExecutionResult::Success { output: Output::Create(_, Some(at)), .. } = &result else {
        panic!("creation failed {result:?}")
    };
    let mut m = Model { kind, at: *at, minter: PEOPLE[0], slots: Slots::new() };
    let mut logs = vec![];
    if kind != Kind::Nft {
        let owner = word(holder(kind));
        put(&mut m.slots, n(0), n(SUPPLY));
        put(&mut m.slots, entry(owner, n(1)), n(SUPPLY));
        logs.push(m.log("Transfer(address,address,uint256)", &[n(0), owner], &[n(SUPPLY)]));
    }
    assert_eq!((w.storage(*at), result.logs()), (m.slots.clone(), &logs[..]));
    (w, m)
}

fn batch(from: Address, to: &[U256], amounts: &[U256]) -> Tx {
    let (a, b) = (n(to.len() as u64), n(amounts.len() as u64));
    let args = [&[n(64), n(96) + (a << 5), a][..], to, &[b], amounts].concat();
    let name = format!("batchTransfer, {} items", to.len());
    Tx { name, ..tx(from, "batchTransfer(address[],uint256[])", &args) }
}

fn draw(seed: &mut u64) -> u64 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed
}

fn permit(m: &Model, key: u64, spender: Address, value: U256, nonce: U256, deadline: U256, k: u64) -> Vec<U256> {
    let owner = curve::address(n(key));
    let digest = m.digest(owner, word(spender), value, nonce, deadline);
    let [v, r, s] = curve::sign(digest, n(key), n(k) + n(1));
    vec![owner, word(spender), value, deadline, v, r, s]
}

const PERMIT: &str = "permit(address,address,uint256,uint256,uint8,bytes32,bytes32)";

/// Calls picked by hand. Each is made from the model's state at its turn.
fn directed(m: &Model) -> Vec<Tx> {
    let [a, b, c, d] = PEOPLE;
    let owner = holder(m.kind);
    let one = n(1);
    let dirty = one << 160;
    let mut all = vec![];
    match m.kind {
        Kind::Batch => {
            let people = |k: usize| (0..k).map(|i| word(PEOPLE[1 + i % 3])).collect::<Vec<_>>();
            for k in [0, 1, 2, 5, 20, 100] {
                all.push(batch(a, &people(k), &(0..k as u64).map(|i| n(i + 1)).collect::<Vec<_>>()));
            }
            // To nobody, to the sender, twice the same.
            all.push(batch(a, &[word(ZERO), word(a), word(b), word(b)], &[one, n(7), n(3), n(4)]));
            // The first turns store, then a later one or the debit fails.
            all.push(batch(a, &[word(b), word(c), dirty], &[one, one, one]));
            all.push(batch(a, &[word(b), word(c)], &[one, U256::MAX]));
            all.push(batch(a, &[word(b), word(c), word(b)], &[one, one, U256::MAX - n(3)]));
            all.push(batch(d, &[word(b), word(c)], &[n(SUPPLY), n(SUPPLY)]));
            all.push(batch(a, &[word(b)], &[]));
            all.push(batch(a, &[], &[one]));
            let plain = batch(a, &[word(b), word(c)], &[one, n(2)]);
            for (at, v) in [(0, n(0)), (0, n(32)), (0, n(65)), (0, n(1024)), (0, U256::MAX), (1, n(0)), (1, n(161)),
                (1, U256::MAX - n(31)), (2, n(3)), (2, n(1000)), (2, one << 251), (2, U256::MAX), (5, n(3)), (5, U256::MAX)] {
                let mut t = plain.clone();
                t.data[4 + 32 * at..36 + 32 * at].copy_from_slice(&v.to_be_bytes::<32>());
                // solc reads an array anywhere in the calldata.
                all.push(Tx { ours: at < 2, ..t });
            }
            for who in [a, b, c, ZERO] {
                all.push(tx(b, "balanceOf(address)", &[word(who)]));
            }
            all.push(tx(b, "balanceOf(address)", &[dirty]));
            all.push(tx(b, "totalSupply()", &[]));
        }
        Kind::Nft => {
            let ids = [n(0), n(7), U256::MAX];
            let transfer = "transferFrom(address,address,uint256)";
            for id in ids {
                all.push(tx(b, "ownerOf(uint256)", &[id]));
                all.push(tx(b, "mint(address,uint256)", &[word(b), id]));
                all.push(tx(a, "mint(address,uint256)", &[n(0), id]));
                all.push(tx(a, "mint(address,uint256)", &[word(b), id]));
                all.push(tx(a, "mint(address,uint256)", &[word(c), id]));
                all.push(tx(c, "ownerOf(uint256)", &[id]));
                all.push(tx(c, "getApproved(uint256)", &[id]));
                // By a stranger, then with approval, which is used up.
                all.push(tx(c, transfer, &[word(b), word(c), id]));
                all.push(tx(c, "approve(address,uint256)", &[word(c), id]));
                all.push(tx(b, "approve(address,uint256)", &[word(c), id]));
                all.push(tx(b, "getApproved(uint256)", &[id]));
                all.push(tx(c, transfer, &[word(a), word(c), id]));
                all.push(tx(c, transfer, &[word(b), n(0), id]));
                all.push(tx(c, transfer, &[word(b), word(d), id]));
                all.push(tx(c, transfer, &[word(d), word(c), id]));
                all.push(tx(b, "getApproved(uint256)", &[id]));
                // To its owner, by its owner.
                all.push(tx(d, "approve(address,uint256)", &[word(a), id]));
                all.push(tx(d, transfer, &[word(d), word(d), id]));
                all.push(tx(a, transfer, &[word(d), word(a), id]));
                for who in [a, b, c, d, ZERO] {
                    all.push(tx(a, "balanceOf(address)", &[word(who)]));
                }
            }
            all.push(tx(a, transfer, &[dirty, word(b), one]));
            all.push(tx(a, transfer, &[word(a), dirty, one]));
            all.push(tx(a, "getApproved(uint256)", &[n(99)]));
            all.push(tx(a, "approve(address,uint256)", &[word(b), n(99)]));
            all.push(tx(ZERO, "approve(address,uint256)", &[word(b), n(99)]));
        }
        Kind::Permit => {
            let nonce = |m: &Model| get(&m.slots, entry(word(owner), n(3)));
            let first = nonce(m);
            let good = permit(m, KEYS[0], b, n(500), first, n(1), 11);
            let bad = |i: usize, v: U256| {
                let mut args = good.clone();
                args[i] = v;
                tx(c, PERMIT, &args)
            };
            // Each field of a valid permit wrong by itself.
            all.push(bad(0, word(b)));
            all.push(bad(0, U256::ZERO));
            all.push(bad(0, good[0] | dirty));
            all.push(bad(1, word(c)));
            all.push(bad(1, good[1] | dirty));
            all.push(bad(2, n(501)));
            all.push(bad(3, n(2)));
            all.push(bad(4, n(55) - good[4]));
            for v in [n(0), n(1), n(26), n(29), n(255), n(256), good[4] | n(256), U256::MAX] {
                all.push(bad(4, v));
            }
            all.push(bad(5, good[5] + one));
            all.push(bad(5, U256::ZERO));
            all.push(bad(5, curve::N));
            all.push(bad(6, good[6] - one));
            all.push(bad(6, U256::ZERO));
            // The other root is a signature of the same key, and refused.
            let mut high = good.clone();
            (high[4], high[6]) = (n(55) - good[4], curve::N - good[6]);
            all.push(tx(c, PERMIT, &high));
            // Expired, for another nonce, by another key.
            all.push(tx(c, PERMIT, &permit(m, KEYS[0], b, n(500), first, n(0), 12)));
            all.push(tx(c, PERMIT, &permit(m, KEYS[0], b, n(500), first + one, n(1), 13)));
            let mut forged = permit(m, KEYS[1], b, n(500), first, n(1), 14);
            forged[0] = good[0];
            all.push(tx(c, PERMIT, &forged));
            // Then the good one, once, and what it allows.
            all.push(tx(c, PERMIT, &good));
            all.push(tx(c, PERMIT, &good));
            all.push(tx(c, "nonces(address)", &[good[0]]));
            all.push(tx(c, "allowance(address,address)", &good[..2]));
            let spend = |from, v| tx(from, "transferFrom(address,address,uint256)", &[good[0], word(d), v]);
            all.push(spend(c, one));
            all.push(spend(b, n(200)));
            all.push(spend(b, n(301)));
            all.push(spend(b, n(300)));
            all.push(spend(b, one));
            all.push(tx(c, PERMIT, &permit(m, KEYS[0], b, U256::MAX, first + one, U256::MAX, 15)));
            all.push(spend(b, U256::MAX));
            all.push(tx(c, PERMIT, &permit(m, KEYS[1], b, n(5), get(&m.slots, entry(curve::address(n(KEYS[1])), n(3))), n(9), 16)));
            all.push(tx(c, "DOMAIN_SEPARATOR()", &[]));
            all.push(tx(c, "totalSupply()", &[]));
            all.push(tx(c, "balanceOf(address)", &[word(d)]));
        }
    }
    // With value, a byte short and a byte long.
    for t in all.clone().into_iter().filter(|t| !t.ours).step_by(3) {
        all.push(Tx { value: one, ..t.clone() });
        if t.data.len() > 4 {
            all.push(Tx { data: t.data[..t.data.len() - 1].to_vec(), ..t.clone() });
        }
        all.push(Tx { data: [&t.data[..], &[0xff]].concat(), ..t });
    }
    all.push(Tx { data: vec![], ..tx(a, "none()", &[]) });
    all.push(tx(a, "none()", &[]));
    all
}

fn random(m: &Model, seed: &mut u64) -> Tx {
    let who = PEOPLE[draw(seed) as usize % 4];
    let from = PEOPLE[draw(seed) as usize % 4];
    match m.kind {
        Kind::Batch => {
            let k = draw(seed) % 7;
            let to: Vec<_> = (0..k).map(|_| word(PEOPLE[draw(seed) as usize % 4])).collect();
            let amounts: Vec<_> = (0..k).map(|_| {
                if draw(seed) % 40 == 0 { U256::MAX - n(draw(seed) % 4) } else { n(draw(seed) % (SUPPLY >> 3)) }
            }).collect();
            batch(from, &to, &amounts)
        }
        Kind::Nft => {
            let id = n(draw(seed) % 5);
            let owner = get(&m.slots, entry(id, n(0)));
            let owned = Address::from_word(owner.into());
            let from = if draw(seed) % 3 == 0 || owner.is_zero() { from } else { owned };
            match draw(seed) % 6 {
                0 => tx(PEOPLE[0], "mint(address,uint256)", &[word(who), id]),
                1 | 2 => tx(from, "approve(address,uint256)", &[word(who), id]),
                3 => tx(from, "getApproved(uint256)", &[id]),
                _ => tx(from, "transferFrom(address,address,uint256)", &[owner, word(who), id]),
            }
        }
        Kind::Permit => {
            let key = KEYS[draw(seed) as usize % 2];
            let owner = curve::address(n(key));
            if draw(seed) % 2 == 0 {
                let most = SUPPLY >> 8;
                return tx(from, "transferFrom(address,address,uint256)", &[owner, word(who), n(draw(seed) % most)]);
            }
            let nonce = get(&m.slots, entry(owner, n(3))) + n((draw(seed) % 5 == 0) as u64);
            let deadline = n(draw(seed) % 6);
            tx(from, PERMIT, &permit(m, key, who, n(draw(seed) % (SUPPLY >> 8)), nonce, deadline, draw(seed) >> 1))
        }
    }
}

/// The worlds of our code and of any other init code, call by call.
fn differential(kind: Kind, inits: &[Vec<u8>], runtime: &[u8]) {
    let mut sides: Vec<_> = inits.iter().map(|init| create(kind, init)).collect();
    let data = if kind == Kind::Nft { join(&arguments(kind)) } else { vec![] };
    let at = sides[0].1.at;
    assert_eq!(sides[0].0.code_at(at), [runtime, &data].concat());
    let mut costs = BTreeMap::<String, (u64, Vec<u64>)>::new();
    let (mut count, mut ok, mut seed) = (0, 0, SEED);
    // Both creations are the first of one account: one address, one domain.
    assert!(sides.iter().all(|side| side.1.at == sides[0].1.at));
    let calls = directed(&sides[0].1);
    for i in 0..calls.len() + RANDOM {
        let t = calls.get(i).cloned().unwrap_or_else(|| random(&sides[0].1, &mut seed));
        for (side, (w, m)) in sides.iter_mut().enumerate() {
            if side > 0 && t.ours {
                continue;
            }
            let expected = m.apply(&t);
            let gas = step(w, m, &t, &expected).unwrap_or_else(|e| panic!("side {side}: {e}"));
            if side == 0 {
                count += 1;
                ok += usize::from(expected.is_ok());
            }
            if expected.is_ok() {
                let row = costs.entry(t.name.clone()).or_insert((0, vec![0; inits.len()]));
                row.0 += u64::from(side == 0);
                row.1[side] += gas;
            }
        }
    }
    println!("{count} Osaka calls, {ok} success, {} revert (seed {SEED:#x})", count - ok);
    if inits.len() > 1 {
        println!("Mean receipt gas of the successful calls\n| Call | Calls | Tarn | solc |");
        for (name, (n, gas)) in costs {
            println!("| {name} | {n} | {} | {} |", gas[0] / n, gas[1] / n);
        }
    }
    for init in inits {
        let mut w = world(kind);
        let args = arguments(kind);
        let mut dirty = args.clone();
        dirty[0] |= n(1) << 160;
        for (nonce, value, args) in [(0, n(1), args), (1, n(0), dirty)] {
            let result = w.transact_to(TxKind::Create, PEOPLE[1], value, &[&init[..], &join(&args)].concat()).0;
            assert!(matches!(&result, ExecutionResult::Revert { output, .. } if output.is_empty()), "{result:?}");
            assert!(w.code_at(PEOPLE[1].create(nonce)).is_empty());
        }
    }
}

/// Every gas limit from none to enough. A call that ends before its end
/// leaves nothing, and at some limit it is ecrecover that has too little:
/// the checked REVERT after the call is what stops it then.
fn starved(runtime: &[u8]) {
    let mut m = Model { kind: Kind::Permit, at: evmrun::TARGET, minter: ZERO, slots: Slots::new() };
    let args = permit(&m, KEYS[0], PEOPLE[1], n(5), n(0), n(1), 3);
    let t = tx(PEOPLE[2], PERMIT, &args);
    let call = runtime.windows(4).position(|w| w == [0x5f, 0x19, 0xfa, 0x61]).expect("a call of ecrecover");
    let guard = call + 9;
    assert_eq!(runtime[call + 7..guard + 1], [0x5f, 0x5f, 0xfd]);
    let mut stopped = 0;
    let full = m.clone().apply(&t).unwrap();
    let floor = 21_000 + 10 * t.data.iter().map(|&b| if b == 0 { 1 } else { 4 }).sum::<u64>();
    let mut limit = floor;
    loop {
        let mut w = world(Kind::Permit).limiting(limit);
        w.deploy(m.at, runtime);
        let (result, profile) = w.transact_to(TxKind::Call(m.at), t.from, t.value, &t.data);
        if let ExecutionResult::Success { .. } = &result {
            assert_eq!(result.logs(), &full.1[..]);
            m.apply(&t).unwrap();
            assert_eq!(w.storage(m.at), m.slots);
            break;
        }
        assert!(w.storage(m.at).is_empty() && result.logs().is_empty());
        stopped += usize::from(profile.steps.last().is_some_and(|s| s.0 == guard));
        limit += 23;
    }
    assert!(stopped > 0, "ecrecover never ran out of gas");
    println!("At {stopped} gas limits ecrecover failed and the call reverted there");
}

fn artifact(name: &str) -> Value {
    let file = format!("out/reference/out/Reference.sol/{name}.json");
    serde_json::from_str(&fs::read_to_string(file).unwrap()).unwrap()
}

/// Every field's slot, offset and type against what solc assigns.
fn layout(reference: &Value) {
    let layout = &reference["storageLayout"];
    let fields: Vec<_> = layout["storage"].as_array().unwrap().iter().map(|field| {
        let ty = layout["types"][field["type"].as_str().unwrap()]["label"].as_str().unwrap().replace(" => ", "=>");
        let slot = field["slot"].as_str().unwrap().parse::<u64>().unwrap();
        let bytes = layout["types"][field["type"].as_str().unwrap()]["numberOfBytes"].as_str().unwrap().parse::<u64>().unwrap();
        json!({"slot": slot, "name": field["label"], "offset": field["offset"], "bytes": bytes,
            "mappingBase": if ty.starts_with("mapping") { json!(slot) } else { Value::Null }, "type": ty})
    }).collect();
    let lock: Value = serde_json::from_str(&fs::read_to_string("storage.lock.json").unwrap()).unwrap();
    assert_eq!(lock, json!({"version": 1, "fields": fields}));
    println!("solc layout matches the lock in all {} fields", fields.len());
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let kind = match args.first().map(String::as_str) {
        Some("batch") => Kind::Batch,
        Some("erc721") => Kind::Nft,
        Some("permit") => Kind::Permit,
        _ => panic!("expected batch, erc721 or permit, then --solc or nothing"),
    };
    let runtime = load_code("formal/Witness.hex");
    let mut inits = vec![load_code("out/Creation.hex")];
    if args.get(1).is_some_and(|flag| flag == "--solc") {
        let reference = artifact("Reference");
        layout(&reference);
        inits.push(from_hex(reference["bytecode"]["object"].as_str().unwrap()));
        let other = from_hex(reference["deployedBytecode"]["object"].as_str().unwrap());
        println!("Runtime: Tarn {} B, solc {} B", runtime.len(), other.len());
        println!("Init code: Tarn {} B, solc {} B", inits[0].len(), inits[1].len());
    }
    differential(kind, &inits, &runtime);
    if kind == Kind::Permit {
        starved(&runtime);
    }
}
