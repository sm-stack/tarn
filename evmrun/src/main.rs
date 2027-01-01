//! Gas profiles and differential runs of contract bytecode (revm, Osaka).
//!
//!   evmrun prof <code> <nwords>                               gas by opcode on one random input
//!   evmrun prof <code> file:<hex file> [<address>=<code> ...]  profile long calldata with other deployed runtimes
//!                                                             slot:<address>:<key>:<value> restores a storage word;
//!                                                             ends with the gas of each frame of each contract
//!                                                             that ran: its own, with what it called, and its
//!                                                             tests by what they guard. plan:<file> cuts <code>
//!                                                             and plan:<address>=<file> another code into the
//!                                                             functions of a `.plan`; pcs:<n> adds the <n>
//!                                                             offsets that cost most, by contract; disasm adds
//!                                                             the instructions with the runs and gas of each
//!   evmrun prof <code> cd:<calldata hex>                      the same on this call; one that reverts
//!                                                             is profiled too, with `err=` after its gas
//!   evmrun diff <codeA> <codeB> <nwords> <count> [<selector hex>] [<address>=<code> ...] [cap:<word>:<n> ...] [bits:<word> ...] [in:<file>] [value:<n>] [each]
//!                                                             same output on <count> inputs, or both
//!                                                             reverting with the same data, and mean gas;
//!                                                             cap:<word>:<n> keeps input <word> below <n>,
//!                                                             a word, decimal or 0x and hex;
//!                                                             bits:<word> shifts input <word> right by
//!                                                             0 to 256 bits in turn, for every size;
//!                                                             in:<file> runs its inputs first, one a line
//!                                                             as hex, each with what both must do if a
//!                                                             second word follows: the output as hex,
//!                                                             `revert` for a revert with no data, or
//!                                                             `revert:<hex>` for one with that data;
//!                                                             value:<n> sends that much with every
//!                                                             call; `each` adds a line that counts
//!                                                             the calls <codeB> costs more on and
//!                                                             less on, with the most of each: two
//!                                                             codes of one function, call by
//!                                                             call. Where a file named as <codeB>
//!                                                             but ending in `.gas` lies beside it,
//!                                                             each call of <codeB> is also held to
//!                                                             that model, as `cost` holds one
//!   evmrun split <code> <nwords> <count> [...]                where the gas goes, a mean over the
//!                                                             inputs `diff` would run with the same
//!                                                             arguments: instructions that compute;
//!                                                             copies no layout avoids (one PUSH for a
//!                                                             number that is read, one DUP for each
//!                                                             read of a value after its first); SWAP,
//!                                                             POP and the copies beyond those; the
//!                                                             jumps of branches and loops with their
//!                                                             targets, a jump to a computed place
//!                                                             among them (what computes the place is
//!                                                             counted as computing); and calls of the
//!                                                             code's own functions there and back
//!   evmrun cost <code> <gas file> <nwords> <count> [...]      the optimizer's cost model beside the
//!                                                             runs `diff` would make with the same
//!                                                             arguments. <gas file> is what `tarn`
//!                                                             wrote beside the code: `gas <n>`, the
//!                                                             costlier path with one turn of each
//!                                                             loop; `memory <n>`, what of it memory
//!                                                             costs; `turn <offset> <n>` for a loop,
//!                                                             the JUMPI that ends a turn and a
//!                                                             turn's gas; `side <offset> <n> <m>` for
//!                                                             a branch, what a call costs less than
//!                                                             the costlier path where its JUMPI is
//!                                                             taken and where it is not; `ways
//!                                                             <offset> <place>:<n> ...` for a JUMP by
//!                                                             a table, the same for each place it
//!                                                             goes; `revert <offset> <n> <m>` for a
//!                                                             requirement, the gas up to its JUMPI
//!                                                             not taken and of the revert after it;
//!                                                             `grows` where the code keeps arrays as
//!                                                             long as a call says, so that memory's
//!                                                             cost is no one figure and is not
//!                                                             compared; `hash <offset>` for a
//!                                                             KECCAK256 over an array, counted at 30
//!                                                             whatever words it takes.
//!                                                             Every call must cost what the model
//!                                                             says of the way it took, memory apart:
//!                                                             one that returns the costlier path
//!                                                             less its sides and ways, one that
//!                                                             reverts the two figures of its
//!                                                             requirement; every turn of a loop must
//!                                                             cost a turn; the most a call pays for
//!                                                             memory must be the model's. Some call
//!                                                             must return on the costlier path, or
//!                                                             `path:any` says none can, and some
//!                                                             call must take each loop a turn.
//!                                                             Anything else fails
//!   evmrun trace <code> <calldata hex>                        every instruction run: offset, name, gas
//!   evmrun stretches <code> <calldata hex> <opcode> <n> ...   the gas of one call in stretches, cut
//!                                                             after the <n>-th run of <opcode> for
//!                                                             each <n> in turn: up to and through
//!                                                             the first cut, between cuts, and after
//!                                                             the last. <n>+<opcode>+... cuts later:
//!                                                             after the first run of each opcode
//!                                                             named, in turn, that follows the n-th.
//!                                                             Fails if a cut is not reached
//!   evmrun gas <code> <calldata hex> [<address>=<code> ...]   gas of one call, and `err=` with why
//!                                                             after it where the call reverts
//!   evmrun call <code> <calldata hex> [<address>=<code> ...]  return data and gas of one call
//!   evmrun deploy <code> [init:<file>] [at:<address>]         the code put at an address as a chain would
//!                                                             have it: an init code sent to the
//!                                                             deterministic deployment proxy with a
//!                                                             salt of zero. The init code is ten bytes
//!                                                             that return <code>, or the file's.
//!                                                             Prints the address, the Keccak-256 of
//!                                                             the code there, its length and the gas.
//!                                                             Fails unless the code at the address is
//!                                                             <code> byte for byte, and the address
//!                                                             the one given, if one is
//!
//! <code> is a forge artifact JSON or a file holding runtime hex. It is placed
//! at 0xc0de; each <address>=<code> adds another contract. Inputs are <nwords>
//! 32-byte words, after the selector if one is given.

use evmrun::frames::{Contracts, Frame};
use evmrun::{from_hex, init_code, keccak, load_code, to_hex, Outcome, Profile, World, TARGET};
use revm::bytecode::opcode::OpCode;
use revm::primitives::{uint, Address, U256};
use std::collections::{BTreeMap, HashMap, HashSet};

/// BN254 scalar field modulus: inputs cluster around it to hit reduction edges.
const PRIME: U256 = uint!(0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001_U256);

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn word(&mut self) -> U256 {
        U256::from_limbs([self.next(), self.next(), self.next(), self.next()])
    }
}

/// Edge words first, then by turns a word below the modulus and any 256-bit word.
fn inputs(rng: &mut Rng, words: usize, round: usize) -> Vec<u8> {
    let edge = [U256::ZERO, U256::from(1), PRIME - U256::from(1), PRIME, PRIME + U256::from(1), U256::MAX];
    let mut out = Vec::with_capacity(32 * words);
    for i in 0..words {
        let word = if round < edge.len() {
            edge[(round + i * (round % 3)) % edge.len()]
        } else if round % 2 == 0 {
            rng.word() % PRIME
        } else {
            rng.word()
        };
        out.extend_from_slice(&word.to_be_bytes::<32>());
    }
    out
}

fn group(name: &str) -> &'static str {
    match name {
        "MULMOD" | "ADDMOD" | "ADD" | "MOD" | "SHL" | "MUL" => "arithmetic",
        "POP" => "stack shuffling",
        "MLOAD" | "MSTORE" | "CODECOPY" | "EXTCODECOPY" | "MCOPY" => "memory",
        "JUMP" | "JUMPI" | "JUMPDEST" => "control",
        _ if name.starts_with("DUP") || name.starts_with("SWAP") => "stack shuffling",
        _ if name.starts_with("PUSH") => "push",
        _ => "other",
    }
}

fn world(code: &str, others: &[String]) -> World {
    with_deployments(&load_code(code), others)
}

fn with_deployments(code: &[u8], others: &[String]) -> World {
    let mut world = World::new(code);
    for other in others {
        let (address, path) = other.split_once('=').expect("expected <address>=<code>");
        world.deploy(address.parse::<Address>().expect("address"), &load_code(path));
    }
    world
}

fn describe(outcome: &Outcome) -> String {
    format!("ret={} gas={} err={}", to_hex(&outcome.output), outcome.gas, outcome.error.as_deref().unwrap_or("none"))
}

fn prof(code: &str, input: &str, others: &[String]) {
    let bytes = load_code(code);
    // The call's data as given, or that many random words.
    let calldata = match input.strip_prefix("cd:") {
        None if input.starts_with("file:") => load_code(&input[5..]),
        Some(hex) => from_hex(hex),
        None => inputs(&mut Rng(0x9e3779b97f4a7c15), input.parse().expect("number of words, or cd:<calldata hex>"), 100),
    };
    let (shown, others): (Vec<_>, Vec<_>) = others.iter().cloned()
        .partition(|s| s == "disasm" || s.starts_with("plan:") || s.starts_with("pcs:"));
    let (slots, deployed): (Vec<_>, Vec<_>) = others.into_iter().partition(|s| s.starts_with("slot:"));
    let mut at = with_deployments(&bytes, &deployed);
    for slot in slots {
        let mut parts = slot[5..].split(':');
        let address = parts.next().unwrap().parse::<Address>().expect("address");
        let key = parts.next().unwrap().parse::<U256>().expect("slot");
        let value = parts.next().unwrap().parse::<U256>().expect("value");
        at.set_storage(address, key, value);
    }
    let (outcome, mut profile) = at.profile(&calldata);
    // A call that reverts is profiled like any other, and said to revert.
    let failed = outcome.error.as_ref().map_or(String::new(), |why| format!(" err={why}"));
    println!("runtime={}B gas={} ret={}B{failed}", bytes.len(), outcome.gas, outcome.output.len());
    println!("returns {}", profile.returns);
    // Consecutive word slots form a range. Keep gaps visible so the
    // stack spill area can be distinguished from the buffer above it.
    print!("fixed memory {}", profile.fixed_memory.values().sum::<u64>());
    let mut slots = profile.fixed_memory.iter().peekable();
    while let Some((&start, &first)) = slots.next() {
        let (mut end, mut count) = (start.saturating_add(32), first);
        while let Some((&slot, n)) = slots.next_if(|&(&slot, _)| slot <= end) {
            end = slot.saturating_add(32);
            count += n;
        }
        print!(" [{start:#x},{end:#x})={count}");
    }
    println!();
    let mut groups: BTreeMap<&str, (u64, u64)> = BTreeMap::new();
    for (name, (gas, count)) in &profile.ops {
        let entry = groups.entry(group(name)).or_default();
        entry.0 += gas;
        entry.1 += count;
    }
    let mut by_gas: Vec<_> = groups.into_iter().collect();
    by_gas.sort_by_key(|&(name, (gas, _))| (std::cmp::Reverse(gas), name));
    for (name, (gas, count)) in by_gas {
        println!("  {name:<16} ops={count:<5} gas={gas}");
    }
    let mut ops: Vec<_> = std::mem::take(&mut profile.ops).into_iter().collect();
    ops.sort_by_key(|&(name, (gas, _))| (std::cmp::Reverse(gas), name));
    for (name, (gas, count)) in ops {
        println!("    {name:<10} n={count:<5} gas={gas}");
    }
    frames(&bytes, &deployed, &shown, &profile);
}

/// The end of `prof`: every contract that ran, by frame and by offset.
fn frames(code: &[u8], deployed: &[String], shown: &[String], profile: &Profile) {
    let mut codes = vec![(TARGET, "main".to_string(), code.to_vec())];
    for (address, path) in deployed.iter().filter_map(|other| other.split_once('=')) {
        codes.push((address.parse().expect("address"), address.to_string(), load_code(path)));
    }
    let mut map = vec![];
    for (at, name, _) in &codes {
        map.push(Frame { code: *at, start: 0, name: "entry".into() });
        let plan = shown.iter().filter_map(|s| s.strip_prefix("plan:")).find_map(|s| match s.split_once('=') {
            Some((address, file)) => (address == name).then_some(file),
            None => (*at == TARGET).then_some(s),
        });
        let Some(plan) = plan else { continue };
        let text = std::fs::read_to_string(plan).unwrap_or_else(|e| panic!("{plan}: {e}"));
        for row in text.lines().filter_map(|line| line.strip_prefix("FN ")) {
            let mut row = row.split_whitespace();
            let (id, start) = (row.next().expect("a function"), row.next().expect("its offset"));
            map.push(Frame { code: *at, start: start.parse().expect("an offset"), name: format!("function {id}") });
        }
    }
    let contracts = Contracts::new(codes.iter().map(|(at, name, code)| (*at, name.clone(), code.as_slice())).collect(), map);
    let ran = profile.by_offset();
    let by_frame = profile.by_frame(&contracts.frames);
    let spent: Vec<_> = by_frame.iter().map(|row| row.1).collect();
    println!("frames:");
    contracts.rows(&spent, &ran).iter().for_each(|row| println!("  {row}"));
    // Code that the run created or that lies at an address nobody gave.
    for (frame, spent) in &by_frame[contracts.frames.len()..] {
        println!("  {} · {} entries · {} exclusive gas · {} inclusive gas", frame.code, spent.entries, spent.exclusive, spent.inclusive);
    }
    if let Some(n) = shown.iter().find_map(|s| s.strip_prefix("pcs:")) {
        let mut rows: Vec<_> = ran.iter().collect();
        rows.sort_by_key(|(at, row)| (std::cmp::Reverse(row.exclusive), **at));
        println!("offsets:");
        for (&(at, pc), row) in rows.into_iter().take(n.parse().expect("pcs:<n>")) {
            let name = codes.iter().find(|c| c.0 == at).map_or(at.to_string(), |c| c.1.clone());
            println!("  ({name}, {pc:#06x}) {:<12} n={:<5} gas={} with calls={}", evmrun::name(row.op), row.runs, row.exclusive, row.inclusive);
        }
    }
    if shown.iter().any(|s| s == "disasm") {
        print!("{}", contracts.listing(None, &spent, &ran).expect("a frame that ran"));
    }
}

/// What `diff` and `split` run on.
struct Cases {
    selector: Vec<u8>,
    /// Each input's body, and what both sides must do when that is stated:
    /// whether they revert, and the bytes they return or revert with.
    cases: Vec<(Vec<u8>, Option<(bool, Vec<u8>)>)>,
    others: Vec<String>,
    sent: U256,
}

fn cases(words: usize, count: usize, rest: &[String]) -> Cases {
    let (caps, rest): (Vec<String>, Vec<String>) = rest.iter().cloned().partition(|arg| arg.starts_with("cap:"));
    let caps: Vec<(usize, U256)> = caps
        .iter()
        .map(|cap| {
            let parts: Vec<&str> = cap.split(':').collect();
            // A word: decimal, or hex after 0x.
            (parts[1].parse().expect("word"), parts[2].parse::<U256>().expect("cap: a word, decimal or 0x and hex"))
        })
        .collect();
    let (sized, rest): (Vec<String>, Vec<String>) = rest.into_iter().partition(|arg| arg.starts_with("bits:"));
    let sized: Vec<usize> = sized.iter().map(|arg| arg[5..].parse().expect("word")).collect();
    let (given, rest): (Vec<String>, Vec<String>) = rest.into_iter().partition(|arg| arg.starts_with("in:"));
    let (sent, rest): (Vec<String>, Vec<String>) = rest.into_iter().partition(|arg| arg.starts_with("value:"));
    let sent = sent.first().map_or(U256::ZERO, |arg| U256::from(arg[6..].parse::<u64>().expect("value")));
    let (others, selector): (Vec<String>, Vec<String>) = rest.into_iter().partition(|arg| arg.contains('='));
    let selector = selector.first().map(|hex| from_hex(hex)).unwrap_or_default();
    let mut cases: Vec<(Vec<u8>, Option<(bool, Vec<u8>)>)> = Vec::new();
    for file in &given {
        let text = std::fs::read_to_string(&file[3..]).expect("input file");
        for line in text.lines().filter(|line| !line.trim().is_empty()) {
            let mut parts = line.split_whitespace();
            let body = from_hex(parts.next().expect("input"));
            cases.push((
                body,
                parts.next().map(|want| match want.strip_prefix("revert") {
                    Some(data) => (true, from_hex(data.trim_start_matches(':'))),
                    None => (false, from_hex(want)),
                }),
            ));
        }
    }
    let mut rng = Rng(0x9e3779b97f4a7c15);
    for round in 0..count {
        let mut body = inputs(&mut rng, words, round);
        for &(word, cap) in &caps {
            let at = 32 * word..32 * word + 32;
            let value = U256::from_be_slice(&body[at.clone()]) % cap;
            body[at].copy_from_slice(&value.to_be_bytes::<32>());
        }
        for &word in &sized {
            let at = 32 * word..32 * word + 32;
            let by = round % 257;
            let value = if by == 256 { U256::ZERO } else { U256::from_be_slice(&body[at.clone()]) >> by };
            body[at].copy_from_slice(&value.to_be_bytes::<32>());
        }
        cases.push((body, None));
    }
    Cases { selector, cases, others, sent }
}

/// Where the gas of one run went: see the top of this file.
#[derive(Default, Clone, Copy)]
struct Split {
    compute: u64,
    copies: u64,
    moves: u64,
    control: u64,
    calls: u64,
}

/// A value on the stack by where it came from: a PUSH, or an instruction
/// that computed it. Its copies are the same value.
#[derive(Default)]
struct Root {
    /// What the PUSH cost; nothing for a computed value.
    made: u64,
    pushed: Option<usize>,
    copied: u64,
    /// Times an instruction that computes took it.
    read: u64,
    /// A jump took it as its target: then what it cost is that jump's.
    target: bool,
}

fn split(steps: &[(usize, u8, u64)]) -> Split {
    let mut out = Split::default();
    let mut roots: Vec<Root> = Vec::new();
    let mut stack: Vec<usize> = Vec::new();
    // (step, the target's root, whether the target was pushed just before)
    let mut jumps: Vec<(usize, usize, bool)> = Vec::new();
    let mut tests: Vec<usize> = Vec::new();
    for (i, &(_, op, gas)) in steps.iter().enumerate() {
        match op {
            0x5f..=0x7f => {
                roots.push(Root { made: gas, pushed: Some(i), ..Root::default() });
                stack.push(roots.len() - 1);
            }
            0x80..=0x8f => {
                let root = stack[stack.len() - (op - 0x7f) as usize];
                roots[root].copied += gas;
                stack.push(root);
            }
            0x90..=0x9f => {
                let (top, other) = (stack.len() - 1, stack.len() - 1 - (op - 0x8f) as usize);
                stack.swap(top, other);
                out.moves += gas;
            }
            0x50 => {
                stack.pop();
                out.moves += gas;
            }
            0x56 => {
                let root = stack.pop().expect("a target");
                roots[root].target = true;
                jumps.push((i, root, i > 0 && roots[root].pushed == Some(i - 1)));
            }
            0x57 => {
                let root = stack.pop().expect("a target");
                roots[root].target = true;
                let test = stack.pop().expect("a condition");
                roots[test].read += 1;
                tests.push(root);
                out.control += gas;
            }
            0x5b => {}
            _ => {
                let info = OpCode::new(op).expect("an opcode");
                for _ in 0..info.inputs() {
                    let root = stack.pop().expect("an operand");
                    roots[root].read += 1;
                }
                for _ in 0..info.outputs() {
                    roots.push(Root::default());
                    stack.push(roots.len() - 1);
                }
                out.compute += gas;
            }
        }
    }
    // A jump to an address that was pushed long before is a return, and the
    // first jump to a literal after that push is the call it returns from.
    // A jump to a place that was computed is a branch: one by a table.
    let mut kind: Vec<u8> = vec![0; steps.len()];
    for &(at, root, direct) in &jumps {
        if direct || roots[root].pushed.is_none() {
            continue;
        }
        kind[at] = 2;
        if let Some(pushed) = roots[root].pushed {
            if let Some(&(call, ..)) = jumps.iter().find(|&&(j, _, direct)| direct && j > pushed && j < at && kind[j] == 0) {
                kind[call] = 1;
            }
        }
    }
    let cost = |root: &Root| root.made + root.copied;
    for &(at, root, _) in &jumps {
        let spent = steps[at].2 + cost(&roots[root]);
        if kind[at] == 0 {
            out.control += spent;
        } else {
            out.calls += spent;
        }
    }
    tests.iter().for_each(|&root| out.control += cost(&roots[root]));
    for (i, &(_, op, gas)) in steps.iter().enumerate() {
        if op == 0x5b {
            if i > 0 && kind[i - 1] != 0 {
                out.calls += gas;
            } else {
                out.control += gas;
            }
        }
    }
    for root in roots.iter().filter(|root| !root.target) {
        let needed = if root.read == 0 { 0 } else { (root.made + 3 * (root.read - 1)).min(cost(root)) };
        out.copies += needed;
        out.moves += cost(root) - needed;
    }
    out
}

fn split_runs(code: &str, words: usize, count: usize, rest: &[String]) {
    let Cases { selector, cases, others, sent } = cases(words, count, rest);
    let mut at = world(code, &others);
    if !sent.is_zero() {
        at = at.sending(sent);
    }
    let (mut sum, mut gas, mut runs) = (Split::default(), 0u64, 0u64);
    for (body, _) in &cases {
        let mut input = selector.clone();
        input.extend(body);
        let (outcome, profile) = at.profile(&input);
        if outcome.error.is_some() {
            continue;
        }
        let one = split(&profile.steps);
        sum.compute += one.compute;
        sum.copies += one.copies;
        sum.moves += one.moves;
        sum.control += one.control;
        sum.calls += one.calls;
        gas += outcome.gas;
        runs += 1;
    }
    let runs = runs.max(1);
    let all = (sum.compute + sum.copies + sum.moves + sum.control + sum.calls).max(1);
    let share = |part: u64| format!("{} ({:.0}%)", part / runs, 100.0 * part as f64 / all as f64);
    println!(
        "{} B, gas {} over {runs} calls that return: computing {}, copies needed {}, SWAP POP and other copies {}, branches and loops {}, calls {}",
        load_code(code).len(),
        gas / runs,
        share(sum.compute),
        share(sum.copies),
        share(sum.moves),
        share(sum.control),
        share(sum.calls)
    );
}

/// What memory of `bytes` bytes has cost in all.
fn memory_gas(bytes: usize) -> i64 {
    let words = bytes.div_ceil(32) as i64;
    3 * words + words * words / 512
}

/// The optimizer's figures for a code (`<name>.gas`): see the top of this
/// file.
struct Model {
    figures: String,
    gas: i64,
    /// What of `gas` is memory's; with no such line `gas` is the whole call's.
    memory: Option<i64>,
    /// The JUMPI that ends a turn of each loop, and a turn's gas.
    loops: Vec<(usize, i64)>,
    /// By the place of a JUMPI on a branch: what a call costs less than
    /// the costlier path where it is taken, and where it is not.
    sides: HashMap<usize, (i64, i64)>,
    /// By the place of a JUMP by a table, and then by where it goes.
    ways: HashMap<usize, HashMap<usize, i64>>,
    /// By the place of a requirement's JUMPI: the gas up to it and with
    /// it, and of the revert that follows.
    reverts: HashMap<usize, (i64, i64, bool)>,
    /// The code keeps arrays as long as a call says (`grows`): what a call
    /// pays for memory is then not held to the model's figure.
    grows: bool,
    /// The place of each KECCAK256 over an array's entries (`hash`): it
    /// is counted at 30, the words it takes being the call's.
    hashes: HashSet<usize>,
    /// The place of each array CALLDATACOPY, CODECOPY or MCOPY. Each is
    /// counted at 3, the words it copies being the call's.
    copies: HashSet<usize>,
}

/// What the calls run so far came to beside a model.
struct Tally {
    returned: usize,
    reverted: usize,
    /// Calls that return on the costlier path.
    dearest: usize,
    /// The most a call that returns paid for memory.
    memory: i64,
    /// For each loop the cheapest and the dearest turn, and how many were compared.
    turns: Vec<(i64, i64, usize)>,
    /// The ways taken: a JUMPI with 1 where it was taken, a JUMP with where it went.
    taken: HashSet<(usize, usize)>,
    wrong: Vec<String>,
}

impl Model {
    fn read(figures: &str) -> Model {
        let text = std::fs::read_to_string(figures).expect("gas file");
        let number = |word: &str| -> i64 { word.parse().unwrap_or_else(|_| panic!("{figures}: {word}")) };
        let (mut gas, mut memory, mut loops) = (None, None, Vec::new());
        let (mut sides, mut ways, mut reverts) = (HashMap::new(), HashMap::new(), HashMap::new());
        let (mut grows, mut hashes, mut copies) = (false, HashSet::new(), HashSet::new());
        for line in text.lines() {
            let parts: Vec<&str> = line.split_whitespace().collect();
            match parts[..] {
                ["gas", said] => gas = Some(number(said)),
                ["memory", said] => memory = Some(number(said)),
                ["turn", at, said] => loops.push((number(at) as usize, number(said))),
                ["grows"] => grows = true,
                ["hash", at] => drop(hashes.insert(number(at) as usize)),
                ["copy", at] => drop(copies.insert(number(at) as usize)),
                ["side", at, taken, other] => drop(sides.insert(number(at) as usize, (number(taken), number(other)))),
                [mode @ ("revert" | "fail"), at, upto, tail] => drop(reverts.insert(number(at) as usize, (number(upto), number(tail), mode == "fail"))),
                ["ways", at, ref places @ ..] => {
                    let places = places.iter().map(|place| place.split_once(':').unwrap_or_else(|| panic!("{figures}: {line}")));
                    ways.insert(number(at) as usize, places.map(|(place, less)| (number(place) as usize, number(less))).collect());
                }
                _ => panic!("{figures}: {line}"),
            }
        }
        Model { figures: figures.to_string(), gas: gas.expect("a gas line"), memory, loops, sides, ways, reverts, grows, hashes, copies }
    }

    fn tally(&self) -> Tally {
        Tally { returned: 0, reverted: 0, dearest: 0, memory: 0, turns: vec![(i64::MAX, 0, 0); self.loops.len()], taken: HashSet::new(), wrong: Vec::new() }
    }

    /// Call `n` beside the model: the gas of its steps, with what each
    /// pays for memory taken out and an EXP counted at an exponent of
    /// one byte, as the model prices it, must be the model's for the
    /// way the call took. Each turn of a loop must cost a turn.
    fn compare(&self, n: usize, outcome: &Outcome, profile: &evmrun::Profile, tally: &mut Tally) {
        let figures = &self.figures;
        if outcome.error.is_some() && !outcome.reverted {
            tally.wrong.push(format!("call {n} ends in {}", outcome.error.as_deref().unwrap_or("an error")));
            return;
        }
        // The gas so far without memory's; what the turns beyond one for
        // each time a loop is entered come to; what the ways taken cost
        // less than the costlier ones; and what memory has cost.
        let (mut spent, mut beyond, mut less, mut paid) = (0i64, 0i64, 0i64, 0i64);
        // Since the loop's JUMPI was last taken: `spent`, `beyond` and `less` then.
        let mut open: Vec<Option<(i64, i64, i64)>> = vec![None; self.loops.len()];
        // The requirement that failed: its place, the gas up to it at the
        // costlier way's price, and the model's two figures.
        let mut failed: Option<(usize, i64, i64, i64)> = None;
        for (i, &(pc, op, gas)) in profile.steps.iter().enumerate() {
            let memory = memory_gas(profile.memory[i]);
            spent += match op {
                // The model excludes variable precompile work.
                // Count the warm access only. Differential gas still uses the
                // full transaction result, including actual precompile work.
                0xfa => 100,
                // A packed ROM read is priced warm. Remove only the
                // EIP-2929 cold surcharge, preserving its word-copy cost.
                0x3c if gas as i64 - (memory - paid) == 2603 => 103,
                0x0a => 60,
                0x20 if self.hashes.contains(&pc) => 30,
                0x37 | 0x39 | 0x5e if self.copies.contains(&pc) => 3,
                _ => gas as i64 - (memory - paid),
            };
            paid = memory;
            let next = profile.steps.get(i + 1).map(|step| step.0);
            let jumped = next.is_some_and(|next| next != pc + 1);
            if let Some(&(taken, other)) = self.sides.get(&pc) {
                assert_eq!(op, 0x57, "{figures}: offset {pc} is no JUMPI");
                less += if jumped { taken } else { other };
                tally.taken.insert((pc, jumped as usize));
            }
            if let Some(places) = self.ways.get(&pc) {
                assert_eq!(op, 0x56, "{figures}: offset {pc} is no JUMP");
                match next.and_then(|next| places.get(&next).map(|&gas| (next, gas))) {
                    Some((next, gas)) => {
                        less += gas;
                        tally.taken.insert((pc, next));
                    }
                    None => tally.wrong.push(format!("call {n}: the jump at {pc} goes to {next:?}, a place the model has not")),
                }
            }
            if let Some(&(upto, tail, on_jump)) = self.reverts.get(&pc) {
                assert_eq!(op, 0x57, "{figures}: offset {pc} is no JUMPI");
                if jumped == on_jump {
                    failed = Some((pc, spent - beyond + less, upto, tail));
                }
            }
            let Some(l) = self.loops.iter().position(|&(at, _)| at == pc) else { continue };
            assert_eq!(op, 0x57, "{figures}: offset {pc} is no JUMPI");
            if let Some((then, was, lower)) = open[l].take() {
                let turn = spent - then - (beyond - was) + (less - lower);
                tally.turns[l] = (tally.turns[l].0.min(turn), tally.turns[l].1.max(turn), tally.turns[l].2 + 1);
            }
            beyond += if jumped { self.loops[l].1 } else { -self.loops[l].1 };
            if jumped {
                open[l] = Some((spent, beyond, less));
            }
        }
        let path = spent - beyond + less;
        if outcome.reverted {
            tally.reverted += 1;
            match failed {
                Some((pc, upto, model, _)) if upto != model => tally.wrong.push(format!("call {n} reverts at {pc}: {upto} up to there at the costlier way's price, the model {model}")),
                Some((pc, upto, _, tail)) if path - upto != tail => tally.wrong.push(format!("call {n} reverts at {pc}: the revert costs {}, the model {tail}", path - upto)),
                Some(_) => {}
                None => tally.wrong.push(format!("call {n} reverts where the model has no requirement")),
            }
            return;
        }
        tally.returned += 1;
        tally.dearest += (less == 0) as usize;
        tally.memory = tally.memory.max(paid);
        // With no line for memory the model's figure is the whole call's.
        let (run, model) = match self.memory {
            Some(memory) => (path, self.gas - memory),
            None => (path + paid, self.gas),
        };
        if run != model {
            tally.wrong.push(format!("call {n} returns: {run} at the costlier way's price, the model {model} ({less} less by the ways it took, {beyond} for its turns)"));
        }
        if !self.grows && self.memory.is_some_and(|memory| paid > memory) {
            tally.wrong.push(format!("call {n} pays {paid} for memory, the model {} at most", self.memory.unwrap_or(0)));
        }
    }

    /// The turns compared; a loop whose turns were not all the model's is wrong.
    fn turns(&self, tally: &mut Tally) -> usize {
        for (&(pc, gas), &(least, most, compared)) in self.loops.iter().zip(&tally.turns) {
            if compared > 0 && (least != gas || most != gas) {
                tally.wrong.push(format!("a turn of the loop at {pc} is {gas} in the model and {least} to {most} in {compared} turns run"));
            }
        }
        tally.turns.iter().map(|turn| turn.2).sum()
    }

    /// The ways the model prices, and how many of them no call took.
    fn ways(&self, tally: &Tally) -> (usize, usize) {
        let all: Vec<(usize, usize)> = self.sides.keys().flat_map(|&pc| [(pc, 0), (pc, 1)]).chain(self.ways.iter().flat_map(|(&pc, places)| places.keys().map(move |&place| (pc, place)))).collect();
        (all.len(), all.iter().filter(|way| !tally.taken.contains(way)).count())
    }
}

/// Say what differs from the model and stop, if anything does.
fn refuse(code: &str, tally: &Tally) {
    if tally.wrong.is_empty() {
        return;
    }
    println!("MODEL: {code}: {} calls or loops differ from the model", tally.wrong.len());
    tally.wrong.iter().take(12).for_each(|line| println!("MODEL:   {line}"));
    std::process::exit(1);
}

/// The model's figures for a code beside its runs: see the top of this file.
fn cost_model(code: &str, figures: &str, words: usize, count: usize, rest: &[String]) {
    let model = Model::read(figures);
    // `path:any` where no call can be made to take the costlier path.
    let (any, rest): (Vec<String>, Vec<String>) = rest.iter().cloned().partition(|arg| arg == "path:any");
    let Cases { selector, cases, others, sent } = cases(words, count, &rest);
    let mut at = world(code, &others);
    if !sent.is_zero() {
        at = at.sending(sent);
    }
    let mut tally = model.tally();
    for (n, (body, _)) in cases.iter().enumerate() {
        let mut input = selector.clone();
        input.extend(body);
        let (outcome, profile) = at.profile(&input);
        model.compare(n, &outcome, &profile, &mut tally);
    }
    let compared = model.turns(&mut tally);
    for (&(pc, _), turn) in model.loops.iter().zip(&tally.turns) {
        if turn.2 == 0 {
            tally.wrong.push(format!("no call takes the loop at {pc} one turn"));
        }
    }
    if tally.returned > 0 && !model.grows && model.memory.is_some_and(|memory| tally.memory != memory) {
        tally.wrong.push(format!("memory is {} in the model and {} in the call that pays most for it", model.memory.unwrap_or(0), tally.memory));
    }
    if tally.dearest == 0 && any.is_empty() {
        tally.wrong.push(format!("no call that returns takes the costlier path, {} in the model: give inputs that take it, or `path:any` where none can", model.gas));
    }
    refuse(code, &tally);
    let (ways, idle) = model.ways(&tally);
    println!(
        "the model agrees: gas {} on the costlier path; {} calls that return, {} of them on it, and {} that revert, each at the price of the way it took ({idle} ways of {ways} no call took); {compared} turns of {} loops",
        model.gas,
        tally.returned,
        tally.dearest,
        tally.reverted,
        model.loops.len()
    );
}

fn diff(code_a: &str, code_b: &str, words: usize, count: usize, rest: &[String]) {
    let (each, rest): (Vec<String>, Vec<String>) = rest.iter().cloned().partition(|arg| arg == "each");
    // The calls B costs more on and less on, with the most of each.
    let (mut more, mut fewer) = ((0usize, 0u64), (0usize, 0u64));
    let Cases { selector, cases, others, sent } = cases(words, count, &rest);
    let (bytes_a, bytes_b) = (load_code(code_a), load_code(code_b));
    let (mut a, mut b) = (world(code_a, &others), world(code_b, &others));
    if !sent.is_zero() {
        (a, b) = (a.sending(sent), b.sending(sent));
    }
    // Where the optimizer's figures lie beside the second code, each of
    // its calls is held to them as `cost` holds one.
    let figures = std::path::Path::new(code_b).with_extension("gas");
    let model = figures.is_file().then(|| Model::read(&figures.to_string_lossy()));
    let mut tally = model.as_ref().map(Model::tally);
    let (mut gas_a, mut gas_b, mut reverts) = (0u64, 0u64, 0usize);
    for (round, (body, expected)) in cases.iter().enumerate() {
        let mut input = selector.clone();
        input.extend(body);
        let out_a = a.call(&input);
        let out_b = match (&model, &mut tally) {
            (Some(model), Some(tally)) => {
                let (out_b, profile) = b.profile(&input);
                model.compare(round, &out_b, &profile, tally);
                out_b
            }
            _ => b.call(&input),
        };
        // A revert on both sides agrees; running out of gas or a bad opcode never does.
        let halted = |out: &Outcome| out.error.is_some() && !out.reverted;
        let unexpected = expected.as_ref().is_some_and(|(reverts, want)| out_a.reverted != *reverts || *want != out_a.output);
        if halted(&out_a) || halted(&out_b) || out_a.reverted != out_b.reverted || out_a.output != out_b.output || unexpected {
            println!("MISMATCH at {round}\n in={}\n A: {}\n B: {}", to_hex(&input), describe(&out_a), describe(&out_b));
            match expected {
                Some((false, want)) => println!(" expected: {}", to_hex(want)),
                Some((true, want)) if want.is_empty() => println!(" expected: a revert with no data"),
                Some((true, want)) => println!(" expected: a revert with {}", to_hex(want)),
                None => {}
            }
            std::process::exit(1);
        }
        reverts += out_a.reverted as usize;
        gas_a += out_a.gas;
        gas_b += out_b.gas;
        if out_b.gas > out_a.gas {
            more = (more.0 + 1, more.1.max(out_b.gas - out_a.gas));
        } else if out_b.gas < out_a.gas {
            fewer = (fewer.0 + 1, fewer.1.max(out_a.gas - out_b.gas));
        }
    }
    let held = match (&model, &mut tally) {
        (Some(model), Some(tally)) => {
            model.turns(tally);
            refuse(code_b, tally);
            "; B at its model's price on each call"
        }
        _ => "",
    };
    let count = cases.len().max(1);
    println!(
        "{} inputs agree, {reverts} of them reverting. sizes A={}B B={}B, mean gas A={} B={} (B/A={:.3}){held}",
        cases.len(),
        bytes_a.len(),
        bytes_b.len(),
        gas_a / count as u64,
        gas_b / count as u64,
        gas_b as f64 / gas_a as f64
    );
    if !each.is_empty() {
        println!("B costs more than A on {} of the calls, by {} at most, and less on {}, by {} at most", more.0, more.1, fewer.0, fewer.1);
    }
}

/// The code through the deployment proxy, and what is at the address after.
fn deploy(code: &str, rest: &[String]) {
    let runtime = load_code(code);
    let mut init = init_code(&runtime);
    let mut expected = None;
    for argument in rest {
        if let Some(file) = argument.strip_prefix("init:") {
            init = from_hex(&std::fs::read_to_string(file).unwrap_or_else(|why| panic!("read {file}: {why}")));
        } else if let Some(address) = argument.strip_prefix("at:") {
            expected = Some(address.parse::<Address>().expect("address"));
        } else {
            panic!("expected init:<file> or at:<address>, not {argument}");
        }
    }
    let deployed = World::new(&[]).create(&[0; 32], &init).unwrap_or_else(|why| {
        eprintln!("{why}");
        std::process::exit(1)
    });
    if deployed.code != runtime {
        eprintln!("the code at {} is not {code}: {} bytes there, {} in the file", deployed.at, deployed.code.len(), runtime.len());
        std::process::exit(1);
    }
    if expected.is_some_and(|address| address != deployed.at) {
        eprintln!("the init code goes to {}, not to the address given", deployed.at);
        std::process::exit(1);
    }
    println!("address {}", deployed.at);
    println!("codehash 0x{}", to_hex(&keccak(&deployed.code)));
    println!("length {}", deployed.code.len());
    println!("gas {}", deployed.gas);
    println!("init {} bytes, hash 0x{}", init.len(), to_hex(&keccak(&init)));
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let number = |i: usize| args[i].parse::<usize>().expect("number");
    match args.get(1).map(String::as_str) {
        Some("prof") => prof(&args[2], &args[3], &args[4..]),
        Some("diff") => diff(&args[2], &args[3], number(4), number(5), &args[6..]),
        Some("split") => split_runs(&args[2], number(3), number(4), &args[5..]),
        Some("cost") => cost_model(&args[2], &args[3], number(4), number(5), &args[6..]),
        Some("trace") => {
            let (_, profile) = World::new(&load_code(&args[2])).profile(&from_hex(&args[3]));
            for (pc, op, gas) in profile.steps {
                println!("{pc} {} {gas}", OpCode::new(op).map_or("INVALID", |op| op.as_str()));
            }
        }
        Some("stretches") => {
            let (_, profile) = World::new(&load_code(&args[2])).profile(&from_hex(&args[3]));
            // A cut: the run of the opcode it counts, and the opcodes to
            // meet after it, in turn.
            let cuts: Vec<(usize, Vec<&str>)> = args[5..]
                .iter()
                .map(|cut| {
                    let mut parts = cut.split('+');
                    (parts.next().and_then(|n| n.parse().ok()).expect("a count"), parts.collect())
                })
                .collect();
            // Of the cut awaited: how many of its opcodes are met, once its run is.
            let (mut seen, mut spent, mut stretches, mut met) = (0, 0u64, Vec::new(), None::<usize>);
            for (_, op, gas) in profile.steps {
                spent += gas;
                let name = OpCode::new(op).map_or("INVALID", |op| op.as_str());
                seen += (name == args[4]) as usize;
                let Some((run, then)) = cuts.get(stretches.len()) else { continue };
                met = match met {
                    None if name == args[4] && seen == *run => Some(0),
                    Some(k) if then.get(k) == Some(&name) => Some(k + 1),
                    other => other,
                };
                if met == Some(then.len()) {
                    stretches.push(std::mem::take(&mut spent));
                    // The next cut may count from the same run.
                    met = cuts.get(stretches.len()).filter(|next| next.0 == seen).map(|_| 0);
                }
            }
            assert!(stretches.len() == cuts.len(), "{seen} of {} run, and the cuts are {:?}", args[4], &args[5..]);
            stretches.push(spent);
            println!("{}", stretches.iter().map(u64::to_string).collect::<Vec<_>>().join(" "));
        }
        Some("gas") => {
            let outcome = world(&args[2], &args[4..]).call(&from_hex(&args[3]));
            // The gas of a call that reverts too, with why after it, as `call` writes it.
            match &outcome.error {
                Some(why) => println!("{} err={why}", outcome.gas),
                None => println!("{}", outcome.gas),
            }
        }
        Some("deploy") => deploy(&args[2], &args[3..]),
        Some("call") => println!("{}", describe(&world(&args[2], &args[4..]).call(&from_hex(&args[3])))),
        _ => {
            eprintln!("usage: evmrun prof <code> <nwords>|cd:<calldata hex>|file:<hex file> [<address>=<code> ...] [plan:[<address>=]<file> ...] [pcs:<n>] [disasm] | diff <codeA> <codeB> <nwords> <count> [<selector>] [<address>=<code> ...] [cap:<word>:<n> ...] [bits:<word> ...] [in:<file>] | gas|call <code> <calldata hex> [<address>=<code> ...] | split <code> <nwords> <count> [...] | cost <code> <gas file> <nwords> <count> [...] | trace <code> <calldata hex> | stretches <code> <calldata hex> <opcode> <n> ... | deploy <code> [init:<file>] [at:<address>]");
            std::process::exit(2);
        }
    }
}
