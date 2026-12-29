//! The runtime of tests/replies against callees that answer with structs and
//! lists, and with bytes that are no such answer. A reader of its own says what
//! each method gives. Run by `make -C tests/replies check`.
use evmrun::{from_hex, keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const ONE: Address = address!("000000000000000000000000000000000000beef");
/// Returns, or reverts with, what stands behind these eleven bytes.
const RETURNS: &str = "600b380380600b5f395ff3";
const REVERTS: &str = "600b380380600b5f395ffd";
/// Returns the hash of its calldata.
const HASHES: &str = "365f5f37365f205f5260205ff3";
/// Logs its calldata first.
const LOGS: &str = "365f5f37365fa0601238038060125f395ff3";

const SPENT: &str = "(uint8,address,uint256,uint256)";
const RECEIVED: &str = "(uint8,address,uint256,uint256,address)";

/// What a call gives: its bytes, or those of the revert.
type Given = Result<Vec<u8>, Vec<u8>>;

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn flat(words: &[U256]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_be_bytes::<32>()).collect()
}

fn call(signature: &str, words: &[U256]) -> Vec<u8> {
    [&keccak(signature.as_bytes())[..4], &flat(words)].concat()
}

/// A value as the ABI has it: words of its own, or what stands behind an
/// offset.
#[derive(Clone)]
enum Value {
    Words(Vec<U256>),
    Behind(Vec<U256>),
}
use Value::{Behind, Words};

/// The words of a tuple.
fn tuple(parts: &[Value]) -> Vec<U256> {
    let head: usize = parts.iter().map(|p| match p { Words(w) => w.len(), Behind(_) => 1 }).sum();
    let (mut front, mut tail): (Vec<U256>, Vec<U256>) = (vec![], vec![]);
    for part in parts {
        match part {
            Words(words) => front.extend(words),
            Behind(words) => {
                front.push(n(32 * (head + tail.len()) as u64));
                tail.extend(words);
            }
        }
    }
    front.extend(tail);
    front
}

/// `count` elements of `each` words. The first of an element of several is a
/// `uint8`, and each other an address or a number.
fn list(each: u64, count: u64, seed: u64) -> Value {
    let item = |i: u64| (0..each).map(move |k| n(if k == 0 && each > 1 { i % 256 } else { seed + 100 * i + k }));
    Behind(std::iter::once(n(count)).chain((0..count).flat_map(item)).collect())
}

/// `len` bytes, none of them zero.
fn bytes(len: usize) -> Value {
    let mut all = vec![0u8; len.div_ceil(32) * 32];
    all[..len].iter_mut().enumerate().for_each(|(i, b)| *b = i as u8 | 1);
    Behind(std::iter::once(n(len as u64)).chain(all.chunks(32).map(U256::from_be_slice)).collect())
}

fn orders(offer: u64, asked: u64) -> Vec<u8> {
    flat(&tuple(&[list(4, offer, 1000), list(5, asked, 5000)]))
}

/// The tick is -2.
fn quote(items: u64, note: usize) -> Vec<u8> {
    let fee = Words(vec![n(255), n(0x70c), n(8), n(99)]);
    let all = tuple(&[Words(vec![n(0xa11ce)]), list(4, items, 700), bytes(note), fee, Words(vec![U256::ZERO - n(2), n(1)])]);
    flat(&tuple(&[Behind(all)]))
}

/// A reply, read as its type says. What it has no value for is an `Err`.
struct Reply<'a>(&'a [u8]);

fn below(x: U256, bits: usize) -> Result<U256, Vec<u8>> {
    if x.bit_len() <= bits { Ok(x) } else { Err(vec![]) }
}

impl Reply<'_> {
    fn holds(&self, bytes: usize) -> Result<(), Vec<u8>> {
        if bytes <= self.0.len() { Ok(()) } else { Err(vec![]) }
    }
    fn word(&self, at: usize) -> Result<U256, Vec<u8>> {
        self.holds(at + 32)?;
        Ok(U256::from_be_slice(&self.0[at..at + 32]))
    }
    /// Where a word leads to that counts from `base`. Any past the end is one.
    fn behind(&self, base: usize, slot: usize, bytes: usize) -> Result<usize, Vec<u8>> {
        let start = base + usize::try_from(below(self.word(base + 32 * slot)?, 40)?).unwrap();
        self.holds(start + bytes)?;
        Ok(start)
    }
    /// The first element of a list and how many there are.
    fn list(&self, base: usize, slot: usize, each: usize) -> Result<(usize, usize), Vec<u8>> {
        let start = self.behind(base, slot, 32)?;
        let count = usize::try_from(below(self.word(start)?, 40)?).unwrap();
        self.holds(start + 32 + count * each)?;
        Ok((start + 32, count))
    }
    /// A list of items whose words fit in so many bits.
    fn items(&self, slot: usize, bits: &[usize]) -> Result<Vec<U256>, Vec<u8>> {
        let (start, count) = self.list(0, slot, 32 * bits.len())?;
        let mut all = vec![n(count as u64)];
        for i in 0..count * bits.len() {
            all.push(below(self.word(start + 32 * i)?, bits[i % bits.len()])?);
        }
        Ok(all)
    }
}

const SPENT_BITS: [usize; 4] = [8, 160, 256, 256];
const RECEIVED_BITS: [usize; 5] = [8, 160, 256, 256, 160];

/// What `generate` logs and returns.
fn generated(reply: &[u8]) -> Result<(Vec<u8>, Vec<u8>), Vec<u8>> {
    let reply = Reply(reply);
    reply.holds(64)?;
    let (offer, asked) = (reply.items(0, &SPENT_BITS)?, reply.items(1, &RECEIVED_BITS)?);
    let counts = flat(&[offer[0], asked[0]]);
    Ok((flat(&tuple(&[Words(vec![n(77)]), Behind(offer), Behind(asked)])), counts))
}

fn attempted(reply: &[u8]) -> Given {
    let reply = Reply(reply);
    reply.holds(64)?;
    let (offer, asked) = (reply.list(0, 0, 128)?.1, reply.list(0, 1, 160)?.1);
    Ok(flat(&[n(1), n((offer + asked) as u64)]))
}

fn quoted(reply: &[u8]) -> Given {
    let reply = Reply(reply);
    reply.holds(32)?;
    let base = reply.behind(0, 0, 9 * 32)?;
    let (items, count) = reply.list(base, 1, 128)?;
    let mut total = U256::ZERO;
    for i in 0..count {
        let more = total.checked_add(reply.word(items + 128 * i + 96)?);
        total = more.ok_or_else(|| call("Panic(uint256)", &[n(0x11)]))?;
    }
    let (note, len) = reply.list(base, 2, 1)?;
    if len < 32 {
        return Err(vec![]);
    }
    let tick = reply.word(base + 7 * 32)?;
    below(tick.wrapping_add(n(1 << 23)), 24)?;
    Ok(flat(&[
        below(reply.word(base)?, 160)?, total, reply.word(base + 6 * 32)?, reply.word(note + len - 32)?, tick,
        below(reply.word(base + 8 * 32)?, 1)?,
    ]))
}

fn token(reply: &[u8]) -> Given {
    Reply(reply).holds(128)?;
    Ok(flat(&[below(Reply(reply).word(32)?, 160)?]))
}

fn digested(reply: &[u8]) -> Given {
    Reply(reply).holds(32)?;
    Ok(keccak(&flat(&Reply(reply).items(0, &[256])?[1..])).to_vec())
}

fn reserved(reply: &[u8]) -> Given {
    Reply(reply).holds(128)?;
    let words = [112, 160, 1, 256].iter().enumerate().map(|(i, &bits)| below(Reply(reply).word(32 * i)?, bits));
    Ok(flat(&words.collect::<Result<Vec<_>, _>>()?))
}

fn callee() -> Value {
    Words(vec![U256::from_be_slice(ONE.as_slice())])
}

/// The calldata of `generate` and what it sends for that.
fn generate(least: u64, most: u64, context: usize) -> (Vec<u8>, Vec<u8>) {
    let rest = [list(4, least, 20), list(4, most, 30), bytes(context)];
    let types = format!("{SPENT}[],{SPENT}[],bytes)");
    let own = [&[callee(), Words(vec![n(77)])], &rest[..]].concat();
    let sent = [&[Words(vec![U256::from_be_slice(SENDER.as_slice())])], &rest[..]].concat();
    (call(&format!("generate(address,bytes32,{types}"), &tuple(&own)), call(&format!("generateOrder(address,{types}"), &tuple(&sent)))
}

fn attempt(least: u64) -> Vec<u8> {
    call(&format!("attempt(address,{SPENT}[])"), &tuple(&[callee(), list(4, least, 20)]))
}

/// A method that takes the address and a number.
fn of_one(name: &str) -> Vec<u8> {
    call(&format!("{name}(address,uint256)"), &tuple(&[callee(), Words(vec![n(5)])]))
}

fn send(code: &str, reply: &[u8], data: &[u8]) -> (Given, Vec<revm::primitives::Log>) {
    let mut world = World::new(&load_code("../tests/replies/formal/Witness.hex"));
    world.deploy(ONE, &[&from_hex(code), reply].concat());
    world.fund(SENDER, U256::MAX >> 1);
    match world.transact(SENDER, U256::ZERO, data).0 {
        ExecutionResult::Success { output, logs, .. } => (Ok(output.data().to_vec()), logs),
        ExecutionResult::Revert { output, .. } => (Err(output.to_vec()), vec![]),
        other => panic!("{other:?}"),
    }
}

/// Each method gives what the reader above does, whatever the reply is.
fn generates(case: &str, reply: &[u8]) {
    let (given, logs) = send(RETURNS, reply, &generate(1, 0, 3).0);
    match generated(reply) {
        Err(data) => assert_eq!(given, Err(data), "{case}"),
        Ok((logged, counts)) => {
            assert_eq!(given, Ok(counts), "{case}");
            let topic = keccak(format!("Generated(bytes32,{SPENT}[],{RECEIVED}[])").as_bytes());
            assert_eq!((logs.len(), logs[0].address, logs[0].topics()), (1, TARGET, &[topic.into()][..]), "{case}");
            assert_eq!(logs[0].data.data.to_vec(), logged, "{case}");
        }
    }
    assert_eq!(send(RETURNS, reply, &attempt(2)).0, attempted(reply), "{case}");
}

fn quotes(case: &str, reply: &[u8]) {
    assert_eq!(send(RETURNS, reply, &of_one("quote")).0, quoted(reply), "{case}");
}

fn digests(case: &str, reply: &[u8]) {
    let data = call("digest(address,address[])", &tuple(&[callee(), list(1, 2, 3)]));
    assert_eq!(send(RETURNS, reply, &data).0, digested(reply), "{case}");
}

fn reserves(case: &str, reply: &[u8]) {
    let data = call("reserves(address)", &tuple(&[callee()]));
    assert_eq!(send(RETURNS, reply, &data).0, reserved(reply), "{case}");
    assert_eq!(send(RETURNS, reply, &of_one("recipient")).0, token(reply), "{case}");
}

/// The reply with its word at byte `at` replaced.
fn with(reply: &[u8], at: usize, value: U256) -> Vec<u8> {
    let mut reply = reply.to_vec();
    reply[at..at + 32].copy_from_slice(&value.to_be_bytes::<32>());
    reply
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/replies check"]
fn both_lists_of_an_answer_are_read() {
    for (offer, asked) in [(0, 0), (1, 0), (0, 1), (3, 2), (2, 9), (17, 5)] {
        let reply = orders(offer, asked);
        assert!(generated(&reply).is_ok() && attempted(&reply).is_ok());
        generates(&format!("{offer} {asked}"), &reply);
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/replies check"]
fn the_call_has_the_arguments_as_solidity_encodes_them() {
    for (least, most, context) in [(0, 0, 0), (1, 2, 5), (4, 0, 32), (3, 3, 65)] {
        let (data, sent) = generate(least, most, context);
        let (given, logs) = send(LOGS, &orders(1, 1), &data);
        assert!(given.is_ok(), "{least} {most} {context}: {given:?}");
        assert_eq!((logs[0].address, logs[0].data.data.to_vec()), (ONE, sent), "{least} {most} {context}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/replies check"]
fn the_parts_of_a_struct_are_read() {
    for (items, note) in [(0, 32), (1, 33), (5, 64), (2, 100)] {
        let reply = quote(items, note);
        assert!(quoted(&reply).is_ok());
        quotes(&format!("{items} {note}"), &reply);
    }
    // The last word of fewer bytes than a word has.
    for note in [0, 31] {
        assert_eq!(quoted(&quote(1, note)), Err(vec![]));
        quotes(&format!("{note}"), &quote(1, note));
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/replies check"]
fn words_and_a_list_of_words_are_read() {
    for count in [0, 1, 2, 31] {
        let reply = flat(&tuple(&[list(1, count, 40)]));
        assert!(digested(&reply).is_ok());
        digests(&format!("{count}"), &reply);
    }
    let reply = [n(3), n(4), n(1), U256::MAX];
    assert!(reserved(&flat(&reply)).is_ok());
    reserves("in bounds", &flat(&reply));
    for (at, value) in [(0, n(1) << 112), (1, n(1) << 160), (2, n(2))] {
        let mut reply = reply;
        reply[at] = value;
        assert_eq!(reserved(&flat(&reply)), Err(vec![]));
        reserves(&format!("word {at}"), &flat(&reply));
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/replies check"]
fn each_call_of_a_loop_has_an_answer_of_its_own() {
    for count in [0, 1, 2, 9] {
        let ids: Vec<_> = (0..count).map(|i| n(1000 + i)).collect();
        let list = Behind([&[n(count)], &ids[..]].concat());
        let data = call("each(address,bytes32[])", &tuple(&[callee(), list]));
        let answers: Vec<_> = ids.iter().flat_map(|&id| keccak(&call("price(bytes32)", &[id]))).collect();
        assert_eq!(send(HASHES, &[], &data).0, Ok(keccak(&answers).to_vec()), "{count}");
        // An answer that is a byte short is none.
        let short = if count == 0 { Ok(keccak(&[]).to_vec()) } else { Err(vec![]) };
        assert_eq!(send(RETURNS, &[7; 31], &data).0, short, "{count}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/replies check"]
fn a_reply_that_is_no_such_answer_reverts() {
    let reply = orders(2, 1);
    // The offer starts at word 2, its length first, and the other list nine
    // words later.
    let (offer, asked) = (64, 64 + 32 * 9);
    for (what, at, value) in [
        ("an offset past the end", 0, n(reply.len() as u64)), ("a giant offset", 32, U256::MAX), ("an offset that wraps", 32, U256::ZERO - n(32)),
        ("one item more", offer, n(9)), ("a giant length", asked, n(1) << 64), ("a length that wraps", asked, n(1) << 251),
        ("a kind", offer + 32 * 5, n(256)), ("a token", offer + 64, n(1) << 160), ("a recipient", asked + 32 * 5, U256::MAX),
    ] {
        let reply = with(&reply, at, value);
        assert_eq!(generated(&reply), Err(vec![]), "{what}");
        generates(what, &reply);
    }
    for len in 0..reply.len() {
        assert_eq!(generated(&reply[..len]), Err(vec![]));
        if len % 32 < 2 || len % 32 == 31 {
            generates(&format!("{len} bytes"), &reply[..len]);
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/replies check"]
fn an_answer_may_lie_elsewhere_in_the_reply() {
    // Bytes behind the answer, both offsets at one empty list, and a list that
    // starts at no multiple of 32.
    let more = [orders(1, 2), vec![0xff; 45]].concat();
    let shared = flat(&[n(64), n(64), n(0)]);
    let odd = [flat(&[n(65), n(65)]), vec![7], flat(&[n(0)])].concat();
    for (what, reply) in [("more bytes", more), ("one list twice", shared), ("an odd offset", odd)] {
        assert!(generated(&reply).is_ok(), "{what}");
        generates(what, &reply);
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/replies check"]
fn a_revert_of_the_callee_is_handed_on_or_caught() {
    for len in [0usize, 4, 70] {
        let data = vec![0xab; len];
        for call in [generate(1, 1, 1).0, of_one("quote"), of_one("recipient")] {
            assert_eq!(send(REVERTS, &data, &call).0, Err(data.clone()), "{len}");
        }
        assert_eq!(send(REVERTS, &data, &attempt(1)).0, Ok(flat(&[n(0), n(len as u64)])), "{len}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/replies check"]
fn random_replies_are_read_as_their_types_say() {
    // A generator of its own, so that a failure comes again.
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = |below: u64| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state % below
    };
    let mut read = 0;
    for i in 0..1500 {
        let kind = i % 3;
        let mut reply = match kind {
            0 => orders(next(4), next(4)),
            1 => quote(next(4), next(80) as usize),
            _ => flat(&tuple(&[list(1, next(6), 40)])),
        };
        // One word becomes another, near what is allowed or far from it.
        if next(4) > 0 {
            let at = 32 * next(reply.len() as u64 / 32) as usize;
            let value = match next(6) {
                0 => U256::MAX - n(next(64)),
                1 => n(1) << next(256),
                2 => n(next(8)),
                3 => n(reply.len() as u64 - next(70)),
                4 => (n(1) << 160) - n(next(2)),
                _ => n(next(reply.len() as u64 + 40)),
            };
            reply = with(&reply, at, value);
        }
        if next(5) == 0 {
            reply.truncate(next(reply.len() as u64 + 1) as usize);
        }
        let case = format!("reply {i}");
        match kind {
            0 => generates(&case, &reply),
            1 => quotes(&case, &reply),
            _ => digests(&case, &reply),
        }
        read += [generated(&reply).is_ok(), quoted(&reply).is_ok(), digested(&reply).is_ok()][kind] as u64;
    }
    // Many of them are answers and many are not.
    assert!((300..1200).contains(&read), "{read}");
}
