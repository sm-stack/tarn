//! adder: compile a kernel graph to EVM bytecode and check the bytes against it.
//!
//! A graph is the text `formal/Adder/Export.lean` prints.
//!
//!   adder lean <graph> <outdir> <name> [search]       bytecode inside the subset Lean models, straight-line
//!                                                     and looped, each with its witness; for a kernel
//!                                                     that branches or loops on an input, one build with
//!                                                     a plan of its pieces
//!   adder evm <graph> <outdir> <name> [search]        cheapest bytecode, straight-line and looped; no Lean proof
//!   adder fragment <graph> <outdir> <name> [search]   body of a Yul `verbatim` and a wrapper object; no Lean proof
//!   adder mutants <graph> <hexfile> <count> <outdir>  flip bytes; keep what the checker accepts
//!   adder inject <graph> <count> <outdir>             break the compiler; keep what the checker accepts
//!
//!   adder inline <ir.yul> <function prefix> <fragment.hex> <out.yul>
//!                                                     replace one function body in solc's IR by a `verbatim`
//!   adder yul <in.yul> <out.hex>                        compile a Yul object with $SOLC to runtime hex
//!
//! search: --beam N --moves N --swap N --lookahead N --slack N
//! and --runs N, the calls the contract is expected to get (500 unless
//! given): the more, the less a byte of code counts against a unit of gas.

use adder::codegen;
use adder::graph::{parse, parse_contract, FGraph, FNode, Parsed};
use adder::lift;
use adder::lower::{self, LOp};
use adder::period;
use adder::yul;
use std::time::Instant;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

fn to_hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn from_hex(text: &str) -> Vec<u8> {
    let text = text.trim().trim_start_matches("0x");
    (0..text.len() / 2).map(|i| u8::from_str_radix(&text[2 * i..2 * i + 2], 16).expect("hex")).collect()
}

fn read_graph(path: &str) -> Parsed {
    let text = std::fs::read_to_string(path).expect("read graph");
    assert!(!text.starts_with("X "), "this is a contract of several functions, which only `adder lean` compiles");
    parse(&text)
}

/// A graph for a build that cannot revert: dropping a requirement would be
/// compiling another function.
fn read_total(path: &str) -> Parsed {
    let parsed = read_graph(path);
    assert!(parsed.requires.is_empty(), "this kernel has requirements, which only `adder lean` compiles");
    parsed
}

fn op_counts(ops: &[LOp]) -> String {
    let count = |f: fn(&LOp) -> bool| ops.iter().filter(|op| f(op)).count();
    format!(
        "MULMOD {} ADDMOD {} ADD {} SHL {} MOD {}",
        count(|op| matches!(op, LOp::MulMod(..))),
        count(|op| matches!(op, LOp::AddMod(..))),
        count(|op| matches!(op, LOp::Add(..))),
        count(|op| matches!(op, LOp::Shl(..))),
        count(|op| matches!(op, LOp::Mod(_))),
    )
}

/// Straight-line build, then one with the largest repetition emitted as a loop.
fn evm(path: &str, outdir: &str, name: &str, opt: &codegen::Options) {
    let Parsed { graph: g, outputs, .. } = read_total(path);
    std::fs::create_dir_all(outdir).expect("create outdir");
    let greedy = lower::lower_greedy(&g, &outputs);
    println!("{name}: {} nodes", g.nodes.len());
    println!("  overflow-only reductions: {} (model {})", op_counts(&greedy.ops), greedy.cost);

    let found = period::find(&lower::graph_shapes(&g));
    let mut builds = vec![("flat", None, format!("{outdir}/{name}.hex"))];
    if let Some(p) = found.as_ref() {
        builds.push(("loop", Some(p), format!("{outdir}/{name}-loop.hex")));
    }
    for (tag, looped, file) in builds {
        let low = lower::lower(&g, &outputs, looped, true);
        let period = looped.and_then(|p| low.period(p));
        if looped.is_some() && period.is_none() {
            println!("  [loop] iterations lowered differently; skipped");
            continue;
        }
        if let Some(p) = &period {
            println!("  [loop] {} iterations of {} operations, {} carried values", p.reps, p.len, p.carried.len());
        }
        let started = Instant::now();
        let emitted = match codegen::emit(&low, period.as_ref(), opt) {
            Ok(emitted) => emitted,
            Err(why) => {
                println!("  [{tag}] not emitted: {why}");
                continue;
            }
        };
        println!("  [{tag}] {} (model {})", op_counts(&low.ops), low.cost);
        println!("  [{tag}] bytecode {} B, modelled gas {}, scheduled in {:.1?}", emitted.code.len(), emitted.gas, started.elapsed());
        let lifted = lift::lift(&emitted.code).expect("lift");
        lift::check(&lifted, &g, &outputs).expect("check");
        println!("  [{tag}] check PASS ({} steps, {} lifted nodes)", lifted.steps, lifted.nodes.len());
        std::fs::write(file, to_hex(&emitted.code)).expect("write");
    }
}

/// A lowered kernel as a kernel of words, for the upper check.
struct Words {
    /// Its graph text, and the fact each node stands for: fact `k` is about
    /// node `k`. Each loop body comes first, with the bounds of its state.
    graph: String,
    facts: String,
    /// The node of each lowered operation. An operation that is another's
    /// word under a new name has that one's node.
    node: Vec<u32>,
    /// The same for each loop's body.
    bodies: Vec<Vec<u32>>,
}

/// One list of lowered operations as nodes and facts. `at` gives the place in
/// the graph text of the source node an operation computes. A loop body has
/// `head`, the bounds of its state: its nodes start with the state as words,
/// then p; a kernel's start with p. `loop_at` gives the place of the source's
/// node for a component of a loop's result.
fn listing(
    low: &lower::Lowered,
    at: &dyn Fn(usize) -> u32,
    head: &[ruint::aliases::U256],
    loop_at: &dyn Fn(u32, u32) -> Option<u32>,
) -> Option<(String, String, Vec<u32>)> {
    let p = adder::field::P;
    let size = head.len() as u32;
    let (mut graph, mut facts) = (String::new(), String::new());
    for (j, bound) in head.iter().enumerate() {
        // A component nothing reads is still a parameter of the source's body.
        let var = low.ops.iter().position(|op| *op == LOp::Var(j as u32)).map_or(j as u32, at);
        graph += &format!("WV {j}\n");
        facts += &format!("{j} val {var} {bound:x} |\n");
    }
    graph += &format!("U {p:x}\n");
    facts += &format!("{size} lit {p:x} |\n");
    let mut node: Vec<u32> = Vec::with_capacity(low.ops.len());
    let mut next = size + 1;
    // The first node of each loop's result, once it is written.
    let mut results: std::collections::HashMap<u32, u32> = std::collections::HashMap::new();
    for (i, op) in low.ops.iter().enumerate() {
        let (at, bound) = (at(i), low.bound[i]);
        let n = |x: u32| node[x as usize];
        // An exact instruction: the same one in the source, on the same nodes.
        let exact = |name: &str, args: &[u32]| {
            let args: Vec<String> = args.iter().map(|&x| n(x).to_string()).collect();
            (format!("{name} {}", args.join(" ")), format!("is {at} | {}", args.join(" ")))
        };
        let (text, fact) = match *op {
            LOp::OfWord(a) => {
                node.push(n(a));
                continue;
            }
            LOp::Var(j) => {
                node.push(j);
                continue;
            }
            // Every component of the result, read or not: the state after
            // the loop holds them all.
            LOp::LoopOut(l, j) => {
                if !results.contains_key(&l) {
                    let lp = &low.loops[l as usize];
                    let init: Vec<String> = lp.init.iter().map(|&x| n(x).to_string()).collect();
                    results.insert(l, next);
                    for (component, bound) in lp.head.iter().enumerate() {
                        let source = loop_at(l, component as u32)?;
                        graph += &format!("WL {} {} {component} {}\n", lp.number, lp.count, init.join(" "));
                        facts += &format!("{next} val {source} {bound:x} | {}\n", init.join(" "));
                        next += 1;
                    }
                }
                node.push(results[&l] + j);
                continue;
            }
            // The table is read by the turns left, the parameter after the state.
            LOp::Pick(t, mask) => {
                let table: Vec<String> = low.tables[t as usize].iter().map(|entry| format!("{entry:x}")).collect();
                (format!("K {mask} {size} {}", table.join(" ")), format!("val {at} {:x} |", p - ruint::aliases::U256::from(1)))
            }
            LOp::Input(o) | LOp::Word(o) => (format!("W {o}"), format!("word {o} |")),
            LOp::Const(c) | LOp::Num(c) => (format!("U {c:x}"), format!("lit {c:x} |")),
            LOp::Add(a, b) => (format!("wadd {} {}", n(a), n(b)), format!("val {at} {bound:x} | {} {}", n(a), n(b))),
            LOp::Shl(1, a) => (format!("wadd {} {}", n(a), n(a)), format!("val {at} {bound:x} | {} {}", n(a), n(a))),
            LOp::AddMod(a, b) => {
                (format!("waddmod {} {} {size}", n(a), n(b)), format!("val {at} {bound:x} | {} {} {size}", n(a), n(b)))
            }
            LOp::MulMod(a, b) => {
                (format!("wmulmod {} {} {size}", n(a), n(b)), format!("val {at} {bound:x} | {} {} {size}", n(a), n(b)))
            }
            LOp::Mod(a) => (format!("wmod {} {size}", n(a)), format!("val {at} {bound:x} | {} {size}", n(a))),
            LOp::Neg(a) => (format!("wsub {size} {}", n(a)), format!("val {at} {bound:x} | {size} {}", n(a))),
            LOp::Ite(c, x, y) => {
                let reads = format!("{} {} {}", n(c), n(x), n(y));
                let tag = if low.word[i] { format!("is {at}") } else { format!("val {at} {bound:x}") };
                (format!("T {reads}"), format!("{tag} | {reads}"))
            }
            LOp::Eq(a, b) => exact("E", &[a, b]),
            LOp::Lt(a, b) => exact("S", &[a, b]),
            LOp::IsZero(a) => exact("Z", &[a]),
            LOp::And(a, b) => exact("D", &[a, b]),
            LOp::WAdd(a, b) => exact("wadd", &[a, b]),
            LOp::WSub(a, b) => exact("wsub", &[a, b]),
            LOp::WMul(a, b) => exact("wmul", &[a, b]),
            LOp::WDiv(a, b) => exact("wdiv", &[a, b]),
            LOp::WMod(a, b) => exact("wmod", &[a, b]),
            LOp::Or(a, b) => exact("or", &[a, b]),
            LOp::Xor(a, b) => exact("xor", &[a, b]),
            LOp::Not(a) => exact("not", &[a]),
            LOp::ShlBy(s, a) => exact("shlby", &[s, a]),
            LOp::ShrBy(s, a) => exact("shrby", &[s, a]),
            LOp::Sar(s, a) => exact("sar", &[s, a]),
            LOp::SDiv(a, b) => exact("sdiv", &[a, b]),
            LOp::SMod(a, b) => exact("smod", &[a, b]),
            LOp::SLt(a, b) => exact("slt", &[a, b]),
            LOp::WExp(a, b) => exact("wexp", &[a, b]),
            LOp::WAddMod(a, b, m) => exact("waddmod", &[a, b, m]),
            LOp::WMulMod(a, b, m) => exact("wmulmod", &[a, b, m]),
            ref other => panic!("no word form for {other:?}"),
        };
        graph += &format!("{text}\n");
        facts += &format!("{next} {fact}\n");
        node.push(next);
        next += 1;
    }
    Some((graph, facts, node))
}

/// `position` gives a source node's place in the graph text, and `g` is the
/// source. Nothing where the loops are not the source's bodies, each once and
/// in their order: the upper check pairs body with body.
fn words(low: &lower::Lowered, position: &std::collections::HashMap<u32, u32>, g: &FGraph, bodies: usize) -> Option<Words> {
    if low.loops.len() != bodies || low.loops.iter().enumerate().any(|(l, lp)| lp.number as usize != l) {
        return None;
    }
    let join = |nodes: &mut dyn Iterator<Item = String>| nodes.collect::<Vec<_>>().join(" ");
    let (mut graph, mut facts, mut inside) = (String::new(), String::new(), Vec::new());
    for lp in &low.loops {
        let (nodes, known, node) = listing(&lp.body, &|i| lp.body.origin[i], &lp.head, &|_, _| None)?;
        let next = join(&mut lp.body.outputs.iter().map(|&o| node[o as usize].to_string()));
        graph += &format!("B\n{nodes}N {next}\n");
        facts += &format!("B\nI {}\n{known}N {next}\n", join(&mut lp.head.iter().map(|bound| format!("{bound:x}"))));
        inside.push(node);
    }
    let result = |l: u32, j: u32| g.nodes.iter().position(|node| *node == FNode::Loop(l, j)).map(|id| position[&(id as u32)]);
    let (nodes, known, node) = listing(low, &|i| position[&low.origin[i]], &[], &result)?;
    graph += &nodes;
    facts += &known;
    graph += &format!("O {}\n", join(&mut low.outputs.iter().map(|&o| node[o as usize].to_string())));
    if !low.requires.is_empty() {
        let hex = |data: &[u8]| data.iter().map(|byte| format!("{byte:02x}")).collect::<String>();
        let reqs: Vec<String> = low
            .requires
            .iter()
            .map(|(r, data)| if data.is_empty() { node[*r as usize].to_string() } else { format!("{}:{}", node[*r as usize], hex(data)) })
            .collect();
        graph += &format!("Q {}\n", reqs.join(" "));
    }
    Some(Words { graph, facts, node, bodies: inside })
}

/// A contract of several functions: a dispatcher on the selector, then each
/// function's code, entered with an empty stack. The plan gives the
/// dispatcher's steps and each function's own plan.
fn lean_contract(functions: Vec<(u32, Parsed)>, outdir: &str, name: &str, opt: &codegen::Options) {
    // PUSH0 CALLDATALOAD PUSH1 224 SHR; a test of 11 bytes for each function; PUSH0 PUSH0 REVERT.
    let mut code = vec![0x5f, 0x35, 0x60, 0xe0, 0x1c];
    let mut at = code.len() + 11 * functions.len() + 3;
    let mut bodies: Vec<u8> = Vec::new();
    let mut parts: Vec<(usize, codegen::Structured)> = Vec::new();
    let mut plan = vec!["DISPATCH 4".to_string()];
    // The same against each function's kernel of words, while every one has it.
    let mut words_plan = Some(plan.clone());
    let (mut graphs, mut facts) = (String::new(), String::new());
    println!("{name}: {} functions", functions.len());
    for (selector, Parsed { graph: g, outputs, position, bodies: loops, requires, .. }) in functions {
        let low = lower::lower_structured(&g, &outputs, &loops, &requires);
        let positions: Vec<u32> = low.origin.iter().map(|id| position[id]).collect();
        // The function starts after a JUMPDEST and the POP of the selector.
        let built = codegen::emit_structured(&low, &positions, opt, at + 2, None).expect("codegen");
        println!("  [{selector:08x}] {} (model {})", op_counts(&low.ops), low.cost);
        println!("  [{selector:08x}] {} B at offset {at}, modelled gas {} on the costlier path", built.code.len() + 2, built.gas);
        // DUP1 PUSH4 selector EQ PUSH2 target JUMPI
        code.push(0x80);
        code.push(0x63);
        code.extend(selector.to_be_bytes());
        code.extend([0x14, 0x61, (at >> 8) as u8, at as u8, 0x57]);
        plan.push(format!("FUNCTION {selector} 4 2"));
        plan.extend(built.plan.iter().cloned());
        match (words(&low, &position, &g, loops.len()), words_plan.as_mut()) {
            (Some(lowered), Some(lines)) => {
                let exact = codegen::emit_structured(&low, &lowered.node, opt, at + 2, Some(&lowered.bodies)).expect("codegen");
                assert!(exact.code == built.code && exact.data == built.data, "the plan for the kernel of words is of other code");
                lines.push(format!("FUNCTION {selector} 4 2"));
                lines.extend(exact.plan);
                graphs += &format!("X {selector:08x}\n{}", lowered.graph);
                facts += &format!("X {selector:08x}\n{}", lowered.facts);
            }
            _ => words_plan = None,
        }
        bodies.extend([0x5b, 0x50]);
        bodies.extend(&built.code);
        let start = at + 2;
        at += 2 + built.code.len();
        parts.push((start, built));
    }
    code.extend([0x5f, 0x5f, 0xfd]);
    plan.push("NONE 2".into());
    if let Some(lines) = words_plan.as_mut() {
        lines.push("NONE 2".into());
    }
    code.extend(bodies);
    let parts: Vec<(usize, &codegen::Structured)> = parts.iter().map(|(start, built)| (*start, built)).collect();
    let code = codegen::link(code, &parts);
    println!("  bytecode {} B", code.len());
    std::fs::write(format!("{outdir}/{name}.hex"), to_hex(&code)).expect("write");
    std::fs::write(format!("{outdir}/{name}.plan"), plan.join("\n") + "\n").expect("write");
    if let Some(lines) = words_plan {
        std::fs::write(format!("{outdir}/{name}.ir"), graphs).expect("write");
        std::fs::write(format!("{outdir}/{name}.facts"), facts).expect("write");
        std::fs::write(format!("{outdir}/{name}.irplan"), lines.join("\n") + "\n").expect("write");
    }
}

/// Bytecode for the Lean checker, straight-line and looped, each with the
/// witness the checker needs: per arithmetic instruction, in execution order,
/// the position in the graph text of the node it makes.
fn lean(path: &str, outdir: &str, name: &str, opt: &codegen::Options) {
    let functions = parse_contract(&std::fs::read_to_string(path).expect("read graph"));
    if !functions.is_empty() {
        std::fs::create_dir_all(outdir).expect("create outdir");
        return lean_contract(functions, outdir, name, opt);
    }
    let Parsed { graph: g, outputs, position, bodies, requires, .. } = read_graph(path);
    println!("{name}: {} distinct nodes", g.nodes.len());
    std::fs::create_dir_all(outdir).expect("create outdir");

    // A kernel with more than field arithmetic in a straight line: the code
    // comes with a plan of its pieces, which carries the witness. The Rust
    // check knows field arithmetic only and follows no branch on an input.
    if !g.plain() || !requires.is_empty() {
        let low = lower::lower_structured(&g, &outputs, &bodies, &requires);
        let at: Vec<u32> = low.origin.iter().map(|id| position[id]).collect();
        let built = codegen::emit_structured(&low, &at, opt, 0, None).expect("codegen");
        println!("  [structured] {} (model {})", op_counts(&low.ops), low.cost);
        let code = built.linked();
        println!("  [structured] bytecode {} B, modelled gas {} on the costlier path, one turn of each loop", code.len(), built.gas);
        std::fs::write(format!("{outdir}/{name}.hex"), to_hex(&code)).expect("write");
        std::fs::write(format!("{outdir}/{name}.plan"), built.plan.join("\n") + "\n").expect("write");
        // The same code against the kernel of words it was laid out from:
        // its plan names that kernel's nodes.
        if let Some(lowered) = words(&low, &position, &g, bodies.len()) {
            let exact = codegen::emit_structured(&low, &lowered.node, opt, 0, Some(&lowered.bodies)).expect("codegen");
            assert_eq!(exact.linked(), code, "the plan for the kernel of words is of other code");
            std::fs::write(format!("{outdir}/{name}.ir"), lowered.graph).expect("write");
            std::fs::write(format!("{outdir}/{name}.facts"), lowered.facts).expect("write");
            std::fs::write(format!("{outdir}/{name}.irplan"), exact.plan.join("\n") + "\n").expect("write");
        } else {
            println!("  [structured] no kernel of words: a loop body is not the body of exactly one loop");
        }
        return;
    }

    let found = period::find(&lower::graph_shapes(&g));
    let mut builds = vec![("flat", None, name.to_string())];
    if let Some(p) = found.as_ref() {
        builds.push(("loop", Some(p), format!("{name}-loop")));
    }
    for (tag, looped, file) in builds {
        // Additions only: the Lean semantics has no SHL.
        let low = lower::lower(&g, &outputs, looped, false);
        let period = looped.and_then(|p| low.period(p));
        if looped.is_some() && period.is_none() {
            println!("  [loop] iterations lowered differently; skipped");
            continue;
        }
        let emitted = match codegen::emit(&low, period.as_ref(), opt) {
            Ok(emitted) => emitted,
            Err(why) => {
                println!("  [{tag}] not emitted: {why}");
                continue;
            }
        };
        println!("  [{tag}] {} (model {})", op_counts(&low.ops), low.cost);
        println!("  [{tag}] bytecode {} B, modelled gas {}", emitted.code.len(), emitted.gas);
        let lifted = lift::lift(&emitted.code).expect("lift");
        lift::check(&lifted, &g, &outputs).expect("check");
        let made = lift::witness(&lifted, &g).expect("witness");
        let witness: Vec<String> = made.iter().map(|id| position[id].to_string()).collect();
        println!("  [{tag}] check PASS, {} steps, witness of {} nodes", lifted.steps, witness.len());
        std::fs::write(format!("{outdir}/{file}.hex"), to_hex(&emitted.code)).expect("write");
        std::fs::write(format!("{outdir}/{file}.wit"), witness.join(" ")).expect("write");
        // The same code against the kernel of words it was laid out from. An
        // instruction that ran makes the operation of its source node: the
        // reduced copy if it is a MOD, the operation itself if not.
        if let Some(lowered) = words(&low, &position, &g, 0) {
            let mut of: std::collections::HashMap<(u32, bool), u32> = std::collections::HashMap::new();
            for (i, op) in low.ops.iter().enumerate() {
                of.entry((low.origin[i], matches!(op, LOp::Mod(_)))).or_insert(lowered.node[i]);
            }
            let wit: Vec<String> = lifted
                .trace
                .iter()
                .zip(&made)
                .map(|(&ran, &source)| of[&(source, matches!(lifted.nodes[ran as usize], lift::WNode::Mod(_)))].to_string())
                .collect();
            std::fs::write(format!("{outdir}/{file}.ir"), lowered.graph).expect("write");
            std::fs::write(format!("{outdir}/{file}.facts"), lowered.facts).expect("write");
            std::fs::write(format!("{outdir}/{file}.irwit"), wit.join(" ") + "\n").expect("write");
        }
    }
}

/// The kernel as a stack fragment, with a Yul object around it.
fn fragment(path: &str, outdir: &str, name: &str, opt: &codegen::Options) {
    let Parsed { graph: g, outputs, inputs, .. } = read_total(path);
    let low = lower::lower(&g, &outputs, None, true);
    let emitted = match codegen::emit_fragment(&low, &inputs, opt) {
        Ok(emitted) => emitted,
        Err(why) => {
            println!("{name}: not emitted: {why}");
            return;
        }
    };
    let lifted = lift::lift_fragment(&emitted.code, &inputs).expect("lift");
    lift::check(&lifted, &g, &outputs).expect("check");
    println!("{name}: fragment {} B, modelled gas {}, check PASS ({} steps)", emitted.code.len(), emitted.gas, lifted.steps);
    std::fs::create_dir_all(outdir).expect("create outdir");
    std::fs::write(format!("{outdir}/{name}.frag.hex"), to_hex(&emitted.code)).expect("write");
    std::fs::write(format!("{outdir}/{name}.yul"), yul::wrapper(name, &inputs, outputs.len(), &to_hex(&emitted.code))).expect("write");
}

fn mutants(path: &str, hexfile: &str, count: usize, outdir: &str) {
    let Parsed { graph: g, outputs, .. } = read_total(path);
    let code = from_hex(&std::fs::read_to_string(hexfile).expect("read hex"));
    std::fs::create_dir_all(outdir).expect("create outdir");
    let mut rng = Rng(0x2545f4914f6cdd1d);
    let (mut unliftable, mut rejected, mut accepted) = (0, 0, 0);
    for i in 0..count {
        let mut mutant = code.clone();
        let at = rng.next() as usize % mutant.len();
        match rng.next() % 3 {
            0 => mutant[at] ^= 1 << (rng.next() % 8),
            1 => mutant[at] = rng.next() as u8,
            _ => {
                let other = rng.next() as usize % mutant.len();
                mutant.swap(at, other);
            }
        }
        if mutant == code {
            continue;
        }
        match lift::lift(&mutant) {
            Err(_) => unliftable += 1,
            Ok(lifted) => match lift::check(&lifted, &g, &outputs) {
                Err(_) => rejected += 1,
                Ok(()) => {
                    accepted += 1;
                    std::fs::write(format!("{outdir}/mutant-{i}.hex"), to_hex(&mutant)).expect("write");
                }
            },
        }
    }
    println!("{unliftable} outside the subset, {rejected} rejected by the check, {accepted} accepted (written to {outdir})");
}

/// Inject compiler bugs after lowering and see what the checker says: an
/// ADDMOD weakened to ADD (possible overflow), or a product with the wrong operand.
fn inject(path: &str, count: usize, outdir: &str) {
    let Parsed { graph: g, outputs, .. } = read_total(path);
    std::fs::create_dir_all(outdir).expect("create outdir");
    let opt = codegen::Options { beam: 8, ..Default::default() };
    let mut rng = Rng(0x3c6ef372fe94f82b);
    let (mut rejected, mut accepted) = (0, 0);
    for i in 0..count {
        let mut low = lower::lower(&g, &outputs, None, true);
        let wrong_operand = i % 2 == 1;
        let sites: Vec<usize> = (0..low.ops.len())
            .filter(|&id| match low.ops[id] {
                LOp::AddMod(..) => !wrong_operand,
                LOp::MulMod(a, b) => wrong_operand && a != b,
                _ => false,
            })
            .collect();
        let at = sites[rng.next() as usize % sites.len()];
        low.ops[at] = match low.ops[at] {
            LOp::AddMod(a, b) => LOp::Add(a, b),
            LOp::MulMod(a, _) => LOp::MulMod(a, a),
            other => other,
        };
        let Ok(emitted) = codegen::emit(&low, None, &opt) else { continue };
        let verdict = lift::lift(&emitted.code).and_then(|lifted| lift::check(&lifted, &g, &outputs));
        match verdict {
            Err(_) => rejected += 1,
            Ok(()) => {
                accepted += 1;
                std::fs::write(format!("{outdir}/injected-{i}.hex"), to_hex(&emitted.code)).expect("write");
            }
        }
    }
    println!("{count} injected bugs, {rejected} rejected, {accepted} accepted (written to {outdir})");
}

fn read(path: &str) -> String {
    std::fs::read_to_string(path).unwrap_or_else(|why| panic!("read {path}: {why}"))
}

fn inline(ir: &str, prefix: &str, fragment: &str, out: &str) {
    let inlined = yul::inline(&read(ir), prefix, read(fragment).trim()).unwrap_or_else(|why| panic!("{why}"));
    std::fs::write(out, &inlined.source).expect("write");
    println!("{}: {} in, {} out, body replaced", inlined.function, inlined.inputs, inlined.outputs);
}

fn compile_yul(input: &str, out: &str) {
    let solc = std::env::var("SOLC").expect("set SOLC to the solc binary");
    let code = yul::compile(&solc, &read(input)).unwrap_or_else(|why| panic!("{why}"));
    std::fs::write(out, &code).expect("write");
    println!("{out}: {} B", code.len() / 2);
}

fn options(args: &[String]) -> codegen::Options {
    let mut opt = codegen::Options::default();
    for pair in args.chunks(2) {
        let value: usize = pair[1].parse().expect("option value");
        match pair[0].as_str() {
            "--beam" => opt.beam = value,
            "--moves" => opt.max_moves = value,
            "--swap" => opt.max_swap = value,
            "--lookahead" => opt.lookahead = value,
            "--slack" => opt.slack = value,
            "--runs" => opt.runs = value as u64,
            other => panic!("unknown option {other}"),
        }
    }
    opt
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let count = |i: usize| args[i].parse::<usize>().expect("count");
    match args.get(1).map(String::as_str) {
        Some("lean") => lean(&args[2], &args[3], &args[4], &options(&args[5..])),
        Some("evm") => evm(&args[2], &args[3], &args[4], &options(&args[5..])),
        Some("fragment") => fragment(&args[2], &args[3], &args[4], &options(&args[5..])),
        Some("mutants") => mutants(&args[2], &args[3], count(4), &args[5]),
        Some("inject") => inject(&args[2], count(3), &args[4]),
        Some("inline") => inline(&args[2], &args[3], &args[4], &args[5]),
        Some("yul") => compile_yul(&args[2], &args[3]),
        _ => eprintln!("usage: adder lean|evm|fragment|mutants|inject|inline|yul ...; see the top of src/main.rs"),
    }
}
