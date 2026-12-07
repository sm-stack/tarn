//! Gas profiles and differential runs of contract bytecode (revm, Osaka).
//!
//!   evmrun prof <code> <nwords>                               gas by opcode on one random input
//!   evmrun prof <code> cd:<calldata hex>                      the same on this call
//!   evmrun diff <codeA> <codeB> <nwords> <count> [<selector hex>] [<address>=<code> ...] [cap:<word>:<n> ...] [bits:<word> ...] [in:<file>] [value:<n>]
//!                                                             same output on <count> inputs, or both
//!                                                             reverting with the same data, and mean gas;
//!                                                             cap:<word>:<n> keeps input <word> below <n>;
//!                                                             bits:<word> shifts input <word> right by
//!                                                             0 to 256 bits in turn, for every size;
//!                                                             in:<file> runs its inputs first, one a line
//!                                                             as hex, each with what both must do if a
//!                                                             second word follows: the output as hex,
//!                                                             `revert` for a revert with no data, or
//!                                                             `revert:<hex>` for one with that data;
//!                                                             value:<n> sends that much with every call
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
//!                                                             arguments. <gas file> is what `adder`
//!                                                             wrote beside the code: `gas <n>`, the
//!                                                             costlier path with one turn of each
//!                                                             loop, and `turn <offset> <n>` for each
//!                                                             loop, the JUMPI that ends a turn and a
//!                                                             turn's gas. The dearest call that
//!                                                             returns, counted as one turn of each
//!                                                             loop, must cost the first, and every
//!                                                             turn after a call's first the second;
//!                                                             anything else fails
//!   evmrun trace <code> <calldata hex>                        every instruction run: offset, name, gas
//!   evmrun stretches <code> <calldata hex> <opcode> <n> ...   the gas of one call in stretches, cut
//!                                                             after the <n>-th run of <opcode> for
//!                                                             each <n> in turn: up to and through
//!                                                             the first cut, between cuts, and after
//!                                                             the last. Fails if a cut is not reached
//!   evmrun gas <code> <calldata hex> [<address>=<code> ...]   gas of one call
//!   evmrun call <code> <calldata hex> [<address>=<code> ...]  return data and gas of one call
//!
//! <code> is a forge artifact JSON or a file holding runtime hex. It is placed
//! at 0xc0de; each <address>=<code> adds another contract. Inputs are <nwords>
//! 32-byte words, after the selector if one is given.

use evmrun::{from_hex, load_code, to_hex, Outcome, World};
use revm::bytecode::opcode::OpCode;
use revm::primitives::{uint, Address, U256};
use std::collections::BTreeMap;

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
        "MLOAD" | "MSTORE" | "CODECOPY" | "MCOPY" => "memory",
        "JUMP" | "JUMPI" | "JUMPDEST" => "control",
        _ if name.starts_with("DUP") || name.starts_with("SWAP") => "stack shuffling",
        _ if name.starts_with("PUSH") => "push",
        _ => "other",
    }
}

fn world(code: &str, others: &[String]) -> World {
    let mut world = World::new(&load_code(code));
    for other in others {
        let (address, path) = other.split_once('=').expect("expected <address>=<code>");
        world.deploy(address.parse::<Address>().expect("address"), &load_code(path));
    }
    world
}

fn describe(outcome: &Outcome) -> String {
    format!("ret={} gas={} err={}", to_hex(&outcome.output), outcome.gas, outcome.error.as_deref().unwrap_or("none"))
}

fn prof(code: &str, input: &str) {
    let bytes = load_code(code);
    // The call's data as given, or that many random words.
    let calldata = match input.strip_prefix("cd:") {
        Some(hex) => from_hex(hex),
        None => inputs(&mut Rng(0x9e3779b97f4a7c15), input.parse().expect("number of words, or cd:<calldata hex>"), 100),
    };
    let (outcome, profile) = World::new(&bytes).profile(&calldata);
    if let Some(why) = &outcome.error {
        panic!("{why}");
    }
    println!("runtime={}B gas={} ret={}B", bytes.len(), outcome.gas, outcome.output.len());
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
    let mut ops: Vec<_> = profile.ops.into_iter().collect();
    ops.sort_by_key(|&(name, (gas, _))| (std::cmp::Reverse(gas), name));
    for (name, (gas, count)) in ops {
        println!("    {name:<10} n={count:<5} gas={gas}");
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
            (parts[1].parse().expect("word"), U256::from(parts[2].parse::<u64>().expect("cap")))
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

/// The model's figures for a code beside its runs: see the top of this
/// file. A loop's first turn in a call is not compared alone, since it pays
/// for the memory the turns touch; the whole call is.
fn cost_model(code: &str, figures: &str, words: usize, count: usize, rest: &[String]) {
    let text = std::fs::read_to_string(figures).expect("gas file");
    let (mut said, mut loops): (Option<u64>, Vec<(usize, i64)>) = (None, Vec::new());
    for line in text.lines() {
        let parts: Vec<&str> = line.split_whitespace().collect();
        match parts[..] {
            ["gas", gas] => said = Some(gas.parse().expect("gas")),
            ["turn", at, gas] => loops.push((at.parse().expect("offset"), gas.parse().expect("gas"))),
            _ => panic!("{figures}: {line}"),
        }
    }
    let said = said.expect("a gas line");
    let Cases { selector, cases, others, sent } = cases(words, count, rest);
    let mut at = world(code, &others);
    if !sent.is_zero() {
        at = at.sending(sent);
    }
    // The dearest call, and for each loop the cheapest and the dearest
    // turn with how many were compared.
    let (mut dearest, mut runs) = (0i64, 0usize);
    let mut turns: Vec<(i64, i64, usize)> = vec![(i64::MAX, 0, 0); loops.len()];
    for (body, _) in &cases {
        let mut input = selector.clone();
        input.extend(body);
        let (outcome, profile) = at.profile(&input);
        if outcome.error.is_some() {
            continue;
        }
        runs += 1;
        // Turns beyond one for each time a loop is entered, in gas.
        let mut beyond = 0i64;
        let mut spent = 0i64;
        // Since the loop's JUMPI was last taken: the gas then and `beyond`.
        let mut open: Vec<Option<(i64, i64)>> = vec![None; loops.len()];
        let mut first = vec![true; loops.len()];
        for (i, &(pc, op, gas)) in profile.steps.iter().enumerate() {
            spent += gas as i64;
            let Some(l) = loops.iter().position(|&(at, _)| at == pc) else { continue };
            assert_eq!(op, 0x57, "{figures}: offset {pc} is no JUMPI");
            let taken = profile.steps.get(i + 1).is_some_and(|next| next.0 != pc + 1);
            if let Some((then, was)) = open[l].take() {
                if !std::mem::take(&mut first[l]) {
                    let turn = spent - then - (beyond - was);
                    turns[l] = (turns[l].0.min(turn), turns[l].1.max(turn), turns[l].2 + 1);
                }
            }
            beyond += if taken { loops[l].1 } else { -loops[l].1 };
            if taken {
                open[l] = Some((spent, beyond));
            }
        }
        assert_eq!(spent, outcome.gas as i64, "the steps' gas is the call's");
        dearest = dearest.max(spent - beyond);
    }
    let mut wrong = false;
    if runs == 0 || dearest != said as i64 {
        println!("MODEL: {code}: the costlier path is {said} in the model and {dearest} in the dearest of {runs} calls that return");
        wrong = true;
    }
    for (&(pc, gas), &(least, most, compared)) in loops.iter().zip(&turns) {
        if compared == 0 {
            println!("MODEL: {code}: no call takes the loop at {pc} two turns");
            wrong = true;
        } else if least != gas || most != gas {
            println!("MODEL: {code}: a turn of the loop at {pc} is {gas} in the model and {least} to {most} in {compared} turns run");
            wrong = true;
        }
    }
    if wrong {
        std::process::exit(1);
    }
    let compared: usize = turns.iter().map(|turn| turn.2).sum();
    println!("the model agrees: gas {said} on the costlier path of {runs} calls that return, {compared} turns of {} loops", loops.len());
}

fn diff(code_a: &str, code_b: &str, words: usize, count: usize, rest: &[String]) {
    let Cases { selector, cases, others, sent } = cases(words, count, rest);
    let (bytes_a, bytes_b) = (load_code(code_a), load_code(code_b));
    let (mut a, mut b) = (world(code_a, &others), world(code_b, &others));
    if !sent.is_zero() {
        (a, b) = (a.sending(sent), b.sending(sent));
    }
    let (mut gas_a, mut gas_b, mut reverts) = (0u64, 0u64, 0usize);
    for (round, (body, expected)) in cases.iter().enumerate() {
        let mut input = selector.clone();
        input.extend(body);
        let (out_a, out_b) = (a.call(&input), b.call(&input));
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
    }
    let count = cases.len().max(1);
    println!(
        "{} inputs agree, {reverts} of them reverting. sizes A={}B B={}B, mean gas A={} B={} (B/A={:.3})",
        cases.len(),
        bytes_a.len(),
        bytes_b.len(),
        gas_a / count as u64,
        gas_b / count as u64,
        gas_b as f64 / gas_a as f64
    );
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let number = |i: usize| args[i].parse::<usize>().expect("number");
    match args.get(1).map(String::as_str) {
        Some("prof") => prof(&args[2], &args[3]),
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
            let cuts: Vec<usize> = args[5..].iter().map(|n| n.parse().expect("a count")).collect();
            let (mut seen, mut spent, mut stretches) = (0, 0u64, Vec::new());
            for (_, op, gas) in profile.steps {
                spent += gas;
                if OpCode::new(op).is_some_and(|op| op.as_str() == args[4]) {
                    seen += 1;
                    if cuts.get(stretches.len()) == Some(&seen) {
                        stretches.push(std::mem::take(&mut spent));
                    }
                }
            }
            assert!(stretches.len() == cuts.len(), "{seen} of {} run, and the cuts are {cuts:?}", args[4]);
            stretches.push(spent);
            println!("{}", stretches.iter().map(u64::to_string).collect::<Vec<_>>().join(" "));
        }
        Some("gas") => {
            let outcome = world(&args[2], &args[4..]).call(&from_hex(&args[3]));
            if let Some(why) = &outcome.error {
                panic!("{why}");
            }
            println!("{}", outcome.gas);
        }
        Some("call") => println!("{}", describe(&world(&args[2], &args[4..]).call(&from_hex(&args[3])))),
        _ => eprintln!("usage: evmrun prof <code> <nwords>|cd:<calldata hex> | diff <codeA> <codeB> <nwords> <count> [<selector>] [<address>=<code> ...] [cap:<word>:<n> ...] [bits:<word> ...] [in:<file>] | gas|call <code> <calldata hex> [<address>=<code> ...] | split <code> <nwords> <count> [...] | cost <code> <gas file> <nwords> <count> [...] | trace <code> <calldata hex> | stretches <code> <calldata hex> <opcode> <n> ..."),
    }
}
