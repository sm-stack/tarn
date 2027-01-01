//! `tarn test` and `tarn deploy` of a stateful project, which Foundry runs.
//! Deployment requires proof. Tests may use an unproved export. The
//! Forge trace locates a revert. The layout plan has
//! the guard of each jump, and `backtrace.rs` finds its line. Nothing here is
//! proved, and no proof depends on it.
use super::backtrace::{self, Kind, Place, Text};
use super::*;
use serde_json::Value;
use ruint::aliases::U256;
use std::collections::HashMap;
use tarn::graph::{Effect, FGraph, FNode, Parsed};
use tarn::pack::{Signature, Type};

/// Run Forge in the project's directory. The caller is in `src/`.
fn forge(args: &[String]) -> Command {
    let mut cmd = Command::new("forge");
    cmd.current_dir("..").args(args);
    cmd
}

fn missing(e: std::io::Error) -> Box<dyn std::error::Error> {
    if e.kind() == std::io::ErrorKind::NotFound {
        return "forge is not installed. Get Foundry from https://getfoundry.sh and see tarn doctor".into();
    }
    e.into()
}

/// Refuse before a build what cannot run after it.
pub(super) fn ready() -> Result<()> {
    if !Path::new("../foundry.toml").exists() {
        return Err("no foundry.toml beside Tarn.toml. tarn init writes one, with a first test".into());
    }
    forge(&["--version".into()]).output().map(drop).map_err(missing)
}

/// The tests of the project, then where the runtime reverted in those that
/// failed. `own` are the arguments for Forge.
pub(super) fn test(project: &str, entry: &str, own: &[String]) -> Result<()> {
    let args: Vec<_> = ["test".to_owned()].into_iter().chain(own.iter().cloned()).collect();
    if forge(&args).status().map_err(missing)?.success() {
        return Ok(());
    }
    match explain(project, entry, own) {
        Ok(text) => print!("{text}"),
        Err(why) => println!("No Lean backtrace: {why}"),
    }
    Err(diag::Failure::new(diag::Class::Workload, "forge test failed").into())
}

/// The failed tests once more, with the steps of each call.
fn explain(project: &str, entry: &str, own: &[String]) -> Result<String> {
    // What asks for another output has no place beside `--json`.
    let quiet = |a: &&String| !(a.starts_with("-v") || matches!(a.as_str(), "--json" | "--gas-report" | "--rerun" | "--summary"));
    // `--rerun` is of every test that Forge recorded, whatever a filter says.
    let filter = ["--match", "--no-match", "--mt", "--mc", "--mp", "--nmt", "--nmc", "--nmp"];
    let filtered = own.iter().any(|a| filter.iter().any(|f| a.starts_with(f)));
    let args: Vec<_> = ["test", "--json", "-vvvvv"].into_iter().chain((!filtered).then_some("--rerun")).map(String::from)
        .chain(own.iter().filter(quiet).cloned()).collect();
    let out = forge(&args).stderr(std::process::Stdio::null()).output()?;
    let report: Value = serde_json::from_slice(&out.stdout).map_err(|_| "forge gave no trace. A test that does not compile has none")?;
    let runtime = audit::input("../out/Witness.hex")?;
    let facets: Vec<_> = facets::read()?.unwrap_or_default().into_iter().map(|(address, _)| address).collect();
    let mut lines = vec![];
    let mut source = None;
    for (suite, results) in report.as_object().into_iter().flatten() {
        for (test, result) in results["test_results"].as_object().into_iter().flatten() {
            if result["status"] != "Failure" {
                continue;
            }
            let calls = failed(result, &runtime, &facets);
            if calls.is_empty() {
                continue;
            }
            if source.is_none() {
                source = Some(Source::load(project, entry)?);
            }
            let source = source.as_mut().unwrap();
            lines.push(format!("  {test} of {suite}"));
            for call in calls {
                source.turn(call.facet)?;
                lines.extend(source.says(&call).into_iter().map(|line| format!("    {line}")));
            }
        }
    }
    if lines.is_empty() {
        return Ok(format!("No call of {project} reverted in the failed tests.\n"));
    }
    Ok(format!("The last call of {project} that failed, in each failed test:\n{}\n", lines.join("\n")))
}

/// A call of the runtime that failed, from Forge's trace.
#[derive(Debug, PartialEq)]
struct Failed {
    data: Vec<u8>,
    value: U256,
    output: Vec<u8>,
    status: String,
    /// The pc and the opcode of each step.
    steps: Vec<(usize, u64)>,
    /// The account whose revert it passes on.
    passes: Option<String>,
    /// The facet that the router sent the call to. The steps are its own then.
    facet: Option<usize>,
}

/// The last call of `runtime` that failed in a test, and before it those of
/// the runtime below whose revert it passes on. `facets` are the accounts whose
/// code it runs as its own.
fn failed(result: &Value, runtime: &[u8], facets: &[String]) -> Vec<Failed> {
    let mut own = vec![];
    let mut last = vec![];
    for trace in result["traces"].as_array().into_iter().flatten() {
        let empty = vec![];
        let arena = trace[1]["arena"].as_array().unwrap_or(&empty);
        let bytes = |v: &Value| v.as_str().and_then(|s| bytes(s.trim_start_matches("0x")).ok()).unwrap_or_default();
        let address = |node: &Value| node["trace"]["address"].as_str().unwrap_or_default().to_owned();
        // The words of immutables follow the runtime.
        own.extend(arena.iter().filter(|n| n["trace"]["kind"].as_str().is_some_and(|k| k.starts_with("CREATE")) && n["trace"]["success"] == true)
            .filter(|n| bytes(&n["trace"]["output"]).starts_with(runtime)).map(address));
        let failed = |i: usize| {
            let t = &arena[i]["trace"];
            t["success"] == false && !t["kind"].as_str().is_some_and(|k| k.starts_with("CREATE")) && own.contains(&address(&arena[i]))
        };
        // What ran for call `i`: itself or, last of all, a facet.
        let ran = |i: usize| {
            let last = arena[i]["children"].as_array().and_then(|c| c.last()?.as_u64()).map(|c| c as usize).filter(|&c| c < arena.len());
            let facet = last.filter(|&c| arena[c]["trace"]["kind"] == "DELEGATECALL")
                .and_then(|c| Some((c, facets.iter().position(|f| f.eq_ignore_ascii_case(&address(&arena[c])))?)));
            facet.map_or((i, None), |(c, facet)| (c, Some(facet)))
        };
        // Children come after what calls them.
        let below = |i: usize| {
            let i = ran(i).0;
            let t = &arena[i]["trace"];
            arena[i]["children"].as_array().and_then(|c| c.last()?.as_u64()).map(|c| c as usize)
                .filter(|&c| c < arena.len() && arena[c]["trace"]["success"] == false && bytes(&arena[c]["trace"]["output"]) == bytes(&t["output"]) && !bytes(&t["output"]).is_empty())
        };
        let all: Vec<_> = (0..arena.len()).filter(|&i| failed(i)).collect();
        let nested = |i: usize| all.iter().any(|&j| below(j) == Some(i));
        let Some(mut at) = all.iter().copied().filter(|&i| !nested(i)).next_back() else { continue };
        last.clear();
        loop {
            let t = &arena[at]["trace"];
            let next = below(at);
            let (ran, facet) = ran(at);
            last.insert(0, Failed {
                data: bytes(&t["data"]),
                value: t["value"].as_str().and_then(|v| v.parse().ok()).unwrap_or_default(),
                output: bytes(&t["output"]),
                status: t["status"].as_str().unwrap_or_default().into(),
                steps: arena[ran]["trace"]["steps"].as_array().into_iter().flatten().filter_map(|s| Some((s["pc"].as_u64()? as usize, s["op"].as_u64()?))).collect(),
                passes: next.map(|c| address(&arena[c])),
                facet,
            });
            match next.filter(|&c| failed(c)) {
                Some(c) => at = c,
                None => break,
            }
        }
    }
    last
}

/// The source of the entry and the jumps of its runtime.
struct Source {
    text: Text,
    graph: Parsed,
    /// The node of the guard whose jump is at each pc, and whether it is the
    /// one that fails which jumps.
    guards: HashMap<usize, (u32, bool)>,
    /// The condition of each other jump that chooses a way.
    forks: HashMap<usize, u32>,
    abi: Vec<Value>,
    /// The functions behind `receive` and `fallback`.
    doors: HashMap<String, String>,
}

/// A place of the graph that can revert.
struct Test {
    check: backtrace::Check,
    /// The conditions of the choices around it where both ways go on, and
    /// which way it is on.
    path: Vec<(u32, bool)>,
    /// Whether it can be the one that the table puts after a method, for a
    /// U256 that the signature narrows.
    answer: bool,
}

/// Where the test that failed is written.
enum Failing<'a> {
    At(backtrace::Found<'a>),
    /// In the table: the answer does not fit the type of the signature.
    Answer,
    /// Either there or here.
    Either(backtrace::Found<'a>),
}

/// The jumps of one kind by pc. The rows of the plan and those of the cost
/// model are of the same jumps, in the order in which they were laid out.
/// Shared code has none in the model.
fn jumps(gas: &str, mark: &str, plan: &str, step: &str) -> HashMap<usize, u32> {
    let first = |text: &str, head: &str| -> Vec<usize> {
        text.lines().filter_map(|l| l.strip_prefix(head)?.strip_prefix(' ')?.split(' ').next()?.parse().ok()).collect()
    };
    let (jumps, nodes) = (first(gas, mark), first(plan, step));
    if jumps.len() != nodes.len() {
        return HashMap::new();
    }
    jumps.into_iter().zip(nodes.into_iter().map(|n| n as u32)).collect()
}

/// The text of a graph as `graph::parse` takes it. A dump has the number of
/// its join or loop in `Next(0)` and `Pass(0)`, which the reader finds itself.
fn unnumbered(ir: &str) -> String {
    let line = |line: &str| {
        let (op, rest) = line.strip_prefix("effect ").filter(|l| l.starts_with("Next(") || l.starts_with("Pass("))?.split_once(')')?;
        Some(format!("effect {}{rest}\n", op.split_once('(')?.0))
    };
    ir.lines().map(|l| line(l).unwrap_or_else(|| format!("{l}\n"))).collect()
}

impl Source {
    fn load(project: &str, entry: &str) -> Result<Self> {
        progress::lake_build(&["+Main", "+Tarn.Tx.Dispatch", "+Tarn.Surface.PreludeSpans"])?;
        let script = include_str!("TxSpans.lean").replace("@ENTRY@", entry);
        write_changed(".lake/TxSpans.lean", &script)?;
        run_command(lake_command().args(["env", "lean", ".lake/TxSpans.lean"]))?;
        let read = |file: &str| fs::read_to_string(Path::new("../out").join(file)).map_err(|e| format!("out/{file}: {e}"));
        let rows = fs::read_to_string(".lake/Witness.source")?;
        let mut text = Text::read(&rows, entry)?;
        // A raw entry has no ABI.
        let abi: Vec<Value> = read(&foundry::tx_files(project)[0]).ok().and_then(|text| serde_json::from_str(&text).ok()).unwrap_or_default();
        // Its errors have the names of their arguments.
        let mut named: Vec<_> = abi.iter().filter(|e| e["type"] == "error").filter_map(signature).collect();
        for error in &mut text.errors {
            if let Some(at) = named.iter().position(|sig| backtrace::plain(sig) == backtrace::plain(error)) {
                *error = named.swap_remove(at);
            }
        }
        let doors = rows.lines().filter_map(|line| line.strip_prefix("door ")?.split_once(' ')).map(|(door, f)| (door.into(), f.into())).collect();
        let mut source = Self { text, graph: tarn::graph::parse(""), guards: HashMap::new(), forks: HashMap::new(), abi, doors };
        source.turn(None)?;
        Ok(source)
    }

    /// Read the jumps of the runtime or, where that is a router, of a facet.
    fn turn(&mut self, facet: Option<usize>) -> Result<()> {
        let name = facet.map_or("Witness".into(), |i| format!("Facet{i}"));
        let read = |end: &str| fs::read_to_string(format!("../out/{name}.{end}")).map_err(|e| format!("out/{name}.{end}: {e}"));
        let (gas, plan) = (read("gas")?, read("plan")?);
        let refused = jumps(&gas, "fail", &plan, "REFUSE").into_iter().map(|(pc, node)| (pc, (node, true)));
        let kept = jumps(&gas, "revert", &plan, "REQUIRE").into_iter().map(|(pc, node)| (pc, (node, false)));
        self.graph = tarn::graph::parse(&unnumbered(&read("ir")?));
        self.guards = refused.chain(kept).collect();
        self.forks = jumps(&gas, "side", &plan, "FORK");
        Ok(())
    }

    /// What can revert in the method `selector`, in the order of the source.
    fn tests(&self, selector: Option<u32>) -> Vec<Test> {
        let mut found = vec![];
        if let Some(end) = self.graph.graph.nodes.len().checked_sub(1) {
            self.visit(end as u32, None, 0, (None, selector), &mut vec![], &mut found);
        }
        found
    }

    /// The bits of the one unsigned word that a method returns, below 256.
    fn narrow(&self, selector: Option<u32>) -> Option<usize> {
        let [out] = &self.text.routes.get(&selector?)?.1.outputs[..] else { return None };
        let Type::Word(name) = &out.ty else { return None };
        name.strip_prefix("uint")?.parse().ok().filter(|&bits| bits < 256)
    }

    /// Whether `sig` is of a payable method.
    fn payable(&self, sig: &Signature) -> bool {
        self.abi.iter().any(|f| f["stateMutability"] == "payable" && signature(f).is_some_and(|s| backtrace::plain(&s) == backtrace::plain(sig)))
    }

    /// How many tests the ABI decoder has for a call of this method: one of
    /// the value, the size and the arguments together, if any can fail.
    fn decoder(&self, selector: Option<u32>) -> usize {
        let sig = selector.and_then(|id| self.text.routes.get(&id)).map(|r| &r.1);
        sig.map_or(0, |sig| usize::from(!sig.inputs.is_empty() || !self.payable(sig)))
    }

    /// The tests from the effect after `start` to `end`, the last of a way.
    /// `cond` chose the way and `path` has the choices that both go on.
    /// Of `methods` the first is the one that the way is of.
    fn visit(&self, end: u32, start: Option<u32>, cond: u32, methods: (Option<u32>, Option<u32>), path: &mut Vec<(u32, bool)>, found: &mut Vec<Test>) {
        let g = &self.graph.graph;
        let mut chain = vec![];
        let mut at = Some(end).filter(|_| Some(end) != start);
        while let Some(FNode::Effect(op, parts, before)) = at.map(|id| g.nodes[id as usize]) {
            chain.push((at.unwrap(), op, parts.words(), before));
            at = before.filter(|_| before != start);
        }
        // The way ends by returning a word right after a test that it fits.
        let answer = match chain[..] {
            [(_, Effect::Return, ref out, _), (id, Effect::Check, ref cond, _), ..] if out.len() == 1 =>
                self.narrow(methods.1).filter(|&bits| fits(g, cond[0], out[0], bits)).map(|_| id),
            _ => None,
        };
        for (id, op, words, before) in chain.into_iter().rev() {
            let mut test = |kind, cond| if methods.0 == methods.1 {
                found.push(Test { check: (id as usize, kind, cond), path: path.clone(), answer: answer == Some(id) });
            };
            match op {
                Effect::Check => test(Kind::Empty, words[0]),
                Effect::Panic(0x11) => test(backtrace::arithmetic(g, words[0]).map_or(Kind::Sub, |a| a.0), words[0]),
                Effect::Panic(0x12) => test(Kind::Divisor, words[0]),
                Effect::Panic(0x32) => test(Kind::Bounds, words[0]),
                Effect::Panic(_) => test(Kind::Other, words[0]),
                Effect::Revert => test(self.kind(&words), cond),
                Effect::Select | Effect::Join => {
                    let refuses = |id: u32| matches!(g.nodes[id as usize], FNode::Effect(Effect::Revert, ..));
                    let chosen = backtrace::selector_test(g, words[0], &self.text.routes);
                    let mut ways = [(words[1], true, chosen.or(methods.0)), (words[2], false, methods.0)];
                    // What refuses stands before what goes on.
                    let one = refuses(words[1]) || refuses(words[2]);
                    if refuses(words[2]) {
                        ways.reverse();
                    }
                    for (end, side, method) in ways {
                        if !one { path.push((words[0], side)); }
                        self.visit(end, before, words[0], (method, methods.1), path, found);
                        if !one { path.pop(); }
                    }
                }
                _ => {}
            }
        }
    }

    /// The kind of the revert with these words, a selector first.
    fn kind(&self, words: &[u32]) -> Kind {
        let number = |i: usize| words.get(i).and_then(|&n| match self.graph.graph.nodes[n as usize] {
            FNode::Num(n) => u32::try_from(n).ok(),
            _ => None,
        });
        match (number(0), number(1)) {
            (Some(0x4e487b71), Some(0x32)) => Kind::Bounds,
            (Some(0x4e487b71), Some(0x12)) => Kind::Divisor,
            (Some(0x4e487b71), Some(0x11)) => Kind::Sub,
            (Some(id), _) if self.text.thrown.contains(&id) => Kind::Error(id),
            _ => Kind::Other,
        }
    }

    /// The rows that the revert of `call` can be of: by the last jump that
    /// the plan has, and else by its bytes.
    fn row<'a>(&self, call: &Failed, selector: Option<u32>, rows: &'a [backtrace::Row]) -> Failing<'a> {
        let g = &self.graph.graph;
        let kind = backtrace::kind_of(&call.output, &self.text.thrown);
        let known = |step: &(usize, &(usize, u64))| self.guards.contains_key(&step.1.0) || self.forks.contains_key(&step.1.0);
        let last = call.steps.iter().enumerate().rev().find(|step| step.1.1 == 0x57 && known(step));
        let tests = self.tests(selector);
        if let Some((i, &(pc, _))) = last {
            let jumped = call.steps.get(i + 1).is_some_and(|next| next.0 != pc + 1);
            // One that held is not what failed.
            let guard = self.guards.get(&pc).filter(|guard| guard.1 == jumped && (matches!(kind, Kind::Empty | Kind::Divisor | Kind::Bounds) || kind.overflows())).map(|guard| &guard.0);
            let fork = self.forks.get(&pc);
            let here: Vec<_> = tests.iter().filter(|t| Some(&(t.check.0 as u32)) == guard || Some(&t.check.2) == fork && t.check.1 == kind).collect();
            if let [test] = here[..] {
                return placed(g, &tests, test, rows, guard.is_some(), self.decoder(selector));
            }
        }
        let found = backtrace::guess(kind, rows);
        match tests.iter().find(|t| t.answer && kind == Kind::Empty) {
            // A test that always fails has no jump.
            Some(t) if never(g, t.check.2) && found == backtrace::Found::Nowhere => Failing::Answer,
            Some(_) => Failing::Either(found),
            None => Failing::At(found),
        }
    }

    fn says(&self, call: &Failed) -> Vec<String> {
        let route = call.data.first_chunk::<4>().and_then(|id| self.text.routes.get_key_value(&u32::from_be_bytes(*id)));
        let door = if call.data.is_empty() && self.doors.contains_key("receive") { "receive" } else { "fallback" };
        let door = self.doors.get(door).map(|f| (f.as_str(), format!("{door}()")));
        // The function that ran, and how it is called.
        let ran = match route {
            Some((_, (method, sig))) => Some((method.as_str(), backtrace::plain(sig))),
            None if self.text.routes.is_empty() && door.is_none() => Some((self.text.entry.as_str(), self.text.entry.clone())),
            None => door,
        };
        let name = ran.as_ref().map_or("a call of no method", |r| r.1.as_str());
        if call.status != "Revert" {
            return vec![format!("{name} halted: {}", call.status)];
        }
        let mut lines = vec![format!("{name} → revert with {}", self.text.says(&call.output))];
        let end = call.steps.last().map_or(String::new(), |s| match call.facet {
            // One with no data ends elsewhere: `EVM.mark`.
            Some(i) => format!(", Facet{i} pc={:#x}", s.0),
            None => format!(", REVERT pc={:#x}", s.0),
        });
        let runtime = format!("runtime: {}{end}", if call.output.is_empty() { "no data".into() } else { format!("0x{}", evmrun::to_hex(&call.output)) });
        let sig = route.map(|(_, (_, sig))| sig);
        let refused = if call.output.is_empty() && (sig.is_some() || ran.is_none()) {
            let payable = sig.is_some_and(|sig| self.payable(sig));
            backtrace::undecoded(&call.data, if payable { U256::ZERO } else { call.value }, sig)
        } else if name == "fallback()" && call.output.is_empty() && !call.value.is_zero() && self.abi.iter().any(|f| f["type"] == "fallback" && f["stateMutability"] != "payable") {
            Some(format!("{name} takes no ether, and the call sends {} wei.", call.value))
        } else {
            None
        };
        if let Some(account) = &call.passes {
            lines.push(format!("It passes on what its call of {account} reverted with."));
            lines.extend(ran.map(|(function, _)| format!("at {function} ({})", self.text.declared(function))));
        } else if let Some(why) = refused {
            lines.push(why);
        } else if let Some((function, _)) = ran {
            let rows = self.text.rows.inline(function);
            let selector = route.map(|r| *r.0);
            let at = |found: &backtrace::Found| -> Vec<_> {
                backtrace::places(found, function, |name| self.text.declared(name)).iter().rev().map(Place::text).collect()
            };
            let answer = || {
                let (method, sig) = route.expect("only a method has an answer");
                format!("the answer of {} does not fit uint{} ({})", sig.1.name, self.narrow(Some(*method)).unwrap_or(256), self.text.signed(*method))
            };
            match self.row(call, selector, &rows) {
                Failing::At(found) => lines.extend(at(&found)),
                Failing::Answer => lines.push(answer()),
                Failing::Either(found) => {
                    lines.extend(at(&found));
                    lines.push(format!("or {}", answer()));
                }
            }
        }
        lines.push(runtime);
        lines
    }
}

fn never(g: &FGraph, cond: u32) -> bool {
    g.nodes[cond as usize] == FNode::Num(U256::ZERO)
}

/// Whether `cond` says that the word `x` has at most `bits` bits, as the table
/// of `contract` does. Of a number it says 0 where that is too large.
fn fits(g: &FGraph, cond: u32, x: u32, bits: usize) -> bool {
    if let FNode::Num(n) = g.nodes[x as usize] {
        return never(g, cond) && n.bit_len() > bits;
    }
    let FNode::IsZero(over) = g.nodes[cond as usize] else { return false };
    let FNode::Lt(most, word) = g.nodes[over as usize] else { return false };
    word == x && g.nodes[most as usize] == FNode::Num((U256::from(1) << bits) - U256::from(1))
}

/// The place of `test` among `tests`, all those of its method. `decoder` is
/// how many of them the ABI has.
fn placed<'a>(g: &FGraph, tests: &[Test], test: &Test, rows: &'a [backtrace::Row], decoded: bool, decoder: usize) -> Failing<'a> {
    let empty = |t: &&&Test| t.check.1 == Kind::Empty;
    let (answers, others): (Vec<_>, Vec<_>) = tests.iter().partition(|t| t.answer);
    // A test that the source or the decoder has already is not made twice,
    // and the first of the two is what fails.
    let written = rows.iter().filter(|r| r.kind() == Some(Kind::Empty)).count();
    let folded = others.iter().filter(empty).count() < decoder + written;
    if answers.is_empty() || folded {
        Failing::At(ordered(g, &tests.iter().collect::<Vec<_>>(), test, rows, decoded))
    } else if test.answer {
        Failing::Answer
    } else {
        Failing::At(ordered(g, &others, test, rows, decoded))
    }
}

/// The row of `test` by the order of `tests`.
fn ordered<'a>(g: &FGraph, tests: &[&Test], test: &Test, rows: &'a [backtrace::Row], decoded: bool) -> backtrace::Found<'a> {
    let apart = |a: &Test, b: &Test| a.path.iter().any(|(c, side)| b.path.contains(&(*c, !side)));
    let twice = |a: &Test, b: &Test| a.check.1 == b.check.1 && apart(a, b) && backtrace::same(g, a.check.2, b.check.2, 6);
    // What follows an `if` is written out for each side. The last of the
    // copies stands past both sides, as in the source.
    let last = |t: &Test| tests.iter().rev().find(|u| u.check.0 == t.check.0 || twice(t, u)).map_or(t.check.0, |u| u.check.0);
    let checks: Vec<_> = tests.iter().filter(|t| last(t) == t.check.0).map(|t| t.check).collect();
    let found = backtrace::row(g, &checks, last(test), rows, decoded, false);
    // A side that returns early has no copy of what follows, which then
    // stands before the other side.
    let mut returns = HashMap::new();
    rows.iter().filter(|r| r.op == "return").for_each(|r| *returns.entry(&r.within).or_insert(0) += 1);
    let early = returns.values().any(|&n| n > 1);
    let alike = |t: &&&Test| t.check.1 == test.check.1;
    match found {
        backtrace::Found::Here(row) if early && tests.iter().filter(alike).any(|t| apart(t, test)) => {
            let all: Vec<_> = rows.iter().filter(|r| r.kind() == row.kind()).collect();
            if all.len() > 1 { backtrace::Found::OneOf(all) } else { backtrace::Found::Here(row) }
        }
        found => found,
    }
}

/// The signature of a function or an error of the ABI, where no argument is a
/// struct.
fn signature(of: &Value) -> Option<Signature> {
    let inputs = of["inputs"].as_array()?.iter().map(|p| Some(format!("{} {}", p["type"].as_str()?, p["name"].as_str()?).trim().to_owned())).collect::<Option<Vec<_>>>()?;
    Signature::parse(&format!("{}({})", of["name"].as_str()?, inputs.join(","))).ok()
}

/// What `tarn deploy` was asked for.
#[derive(Debug, PartialEq)]
pub(super) struct Deployment {
    /// The constructor's arguments, as Forge reads them.
    words: Vec<String>,
    /// The chain to send to. Without one the deployment is simulated.
    rpc: Option<String>,
}

impl Deployment {
    pub(super) fn parse(args: &[String]) -> Result<Self> {
        let wrong = |what: &str| cli::misuse("deploy", what);
        let (mut words, mut rpc, mut broadcast) = (vec![], None, false);
        let mut args = args.iter();
        while let Some(arg) = args.next() {
            match arg.as_str() {
                "--rpc-url" if rpc.is_none() => rpc = Some(args.next().ok_or_else(|| wrong("--rpc-url expects a URL"))?.clone()),
                "--broadcast" if !broadcast => broadcast = true,
                // A signed number is an argument, not an option.
                word if word.starts_with('-') && !word[1..].starts_with(|c: char| c.is_ascii_digit()) => {
                    return Err(wrong(&format!("tarn deploy does not take {word} here. Options of Forge follow --")));
                }
                word => words.push(word.to_owned()),
            }
        }
        if rpc.is_some() != broadcast {
            return Err(wrong("--rpc-url and --broadcast go together. To simulate against a chain and send nothing: tarn deploy <arguments> -- --rpc-url URL"));
        }
        Ok(Self { words, rpc })
    }
}

/// Write the script that deploys the export of the contract `name` and run
/// it, as a simulation or to a chain.
pub(super) fn deploy(name: &str, Deployment { words, rpc }: &Deployment, own: &[String]) -> Result<()> {
    let library = fs::read_to_string(format!("../out/{name}Deploy.sol")).map_err(|_| "there is no deployment library, so nothing can be deployed. See the output of tarn build")?;
    let (text, types) = script(name, &library)?;
    if types.len() != words.len() {
        let wanted = if types.is_empty() { "no argument".into() } else { types.join(", ") };
        return Err(usage(format!("the constructor of {name} takes {wanted}, and {} were given: tarn deploy <arguments> [--rpc-url URL --broadcast]", words.len())));
    }
    write_changed("../out/Deploy.s.sol", &text)?;
    println!("Wrote out/Deploy.s.sol");
    let mut args: Vec<_> = ["script", "out/Deploy.s.sol:Deploy", "--root", ".", "--sig"].map(String::from).to_vec();
    args.push(format!("run({})", types.join(",")));
    if let Some(url) = rpc {
        args.extend(["--rpc-url", url, "--broadcast"].map(String::from));
    }
    args.extend(own.iter().cloned());
    // An argument may start with a sign.
    if !words.is_empty() {
        args.push("--".into());
        args.extend(words.iter().cloned());
    }
    if !forge(&args).status().map_err(missing)?.success() {
        return Err("Forge deployment failed".into());
    }
    Ok(())
}

/// The script for what `function deploy(..)` of the library takes, and the
/// types of that.
fn script(name: &str, library: &str) -> Result<(String, Vec<String>)> {
    let declared = library.split_once("function deploy(").and_then(|(_, rest)| Some(rest.split_once(") internal")?.0))
        .ok_or("the deployment library is not one of tarn build")?;
    let params: Vec<Vec<_>> = declared.split(", ").filter(|p| !p.is_empty()).map(|p| p.split(' ').collect()).collect();
    let types = params.iter().map(|p| p[0].to_owned()).collect();
    let names: Vec<_> = params.iter().map(|p| p[p.len() - 1]).collect();
    let text = format!(r#"// SPDX-License-Identifier: UNLICENSED
// Generated by tarn deploy. Do not edit.
pragma solidity ^0.8.20;

import {{I{name}, {name}Deploy}} from "./{name}Deploy.sol";

interface TarnVm {{
    function startBroadcast() external;
    function stopBroadcast() external;
}}

contract Deploy {{
    function run({declared}) external returns (address) {{
        TarnVm tarnVm = TarnVm(address(uint160(uint256(keccak256("hevm cheat code")))));
        tarnVm.startBroadcast();
        I{name} tarnMade = {name}Deploy.deploy({});
        tarnVm.stopBroadcast();
        return address(tarnMade);
    }}
}}
"#, names.join(", "));
    Ok((text, types))
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn words(line: &str) -> Vec<String> {
        line.split_whitespace().map(str::to_owned).collect()
    }

    #[test]
    fn a_deployment_takes_arguments_and_a_chain() {
        let parse = |line: &str| Deployment::parse(&words(line));
        let of = |line: &str, rpc: Option<&str>| Deployment { words: words(line), rpc: rpc.map(str::to_owned) };

        assert_eq!(parse("").unwrap(), of("", None));
        assert_eq!(parse("41 -5 0xab").unwrap(), of("41 -5 0xab", None));
        assert_eq!(parse("41 --broadcast --rpc-url http://x").unwrap(), of("41", Some("http://x")));
        for (line, why) in [
            ("--rpc-url http://x", "go together"), ("--broadcast", "go together"), ("--rpc-url", "expects a URL"),
            ("--private-key 1", "Options of Forge follow --"), ("--broadcast --broadcast", "does not take --broadcast"),
        ] {
            let e = parse(line).unwrap_err().to_string();
            assert!(e.contains(why), "{line}: {e}");
        }
    }

    #[test]
    fn the_script_takes_what_the_library_does() {
        let library = |params: &str| format!("library ADeploy {{\n    function deploy({params}) internal returns (IA) {{\n");

        let (text, types) = script("A", &library("uint256 start, address owner")).unwrap();
        let (bare, none) = script("A", &library("")).unwrap();

        assert_eq!(types, ["uint256", "address"]);
        assert!(text.contains("function run(uint256 start, address owner) external") && text.contains("ADeploy.deploy(start, owner);"), "{text}");
        assert!(none.is_empty() && bare.contains("function run() external") && bare.contains("ADeploy.deploy();"), "{bare}");
        assert!(script("A", "library ADeploy {}").is_err());
    }

    #[test]
    fn a_jump_is_of_a_guard_only_where_both_files_list_the_same() {
        let gas = "gas 9\nfail 40 3 1\nside 50 0 1\nfail 77 5 1\n";

        let both = jumps(gas, "fail", "REFUSE 12 a\nFORK 1\nREFUSE 30 b\n", "REFUSE");

        assert_eq!(both, HashMap::from([(40, 12), (77, 30)]));
        assert!(jumps(gas, "side", "FORK 12 a\nFORK 30 b\n", "FORK").is_empty());
    }

    #[test]
    fn the_dump_of_a_loop_reads_as_a_graph() {
        let ir = "W 4\neffect Next(12) 3 0\neffect Pass(0) 3 0\neffect CodeArg(1) 3 \n";

        assert_eq!(unnumbered(ir), "W 4\neffect Next 3 0\neffect Pass 3 0\neffect CodeArg(1) 3 \n");
    }

    #[test]
    fn the_test_of_a_narrow_answer_is_known_by_its_bound_and_its_word() {
        // Arrange: 3 is that word 0 is at most 255, 7 that word 4 is. The
        // number 300 is not, and 8 says so.
        let p = tarn::graph::parse("W 0\nU ff\nS 1 0\nZ 2\nW 4\nU 12c\nS 1 4\nZ 6\nU 0\nO 0\n");
        let fits = |cond, x, bits| fits(&p.graph, cond, x, bits);

        assert!(fits(3, 0, 8) && fits(7, 4, 8) && fits(8, 5, 8));
        assert!(!fits(3, 4, 8) && !fits(3, 0, 16) && !fits(2, 0, 8));
        assert!(!fits(8, 0, 8) && !fits(8, 5, 16) && !fits(3, 5, 8));
    }

    /// One frame of Forge's trace. `at` is the account and `to` what it calls.
    fn frame(at: &str, kind: &str, ok: bool, output: &str, to: &[usize]) -> Value {
        json!({"children": to, "trace": {
            "address": at, "kind": kind, "success": ok, "status": if ok { "Return" } else { "Revert" },
            "data": "0x01020304", "output": output, "steps": [{"pc": 7, "op": 0x57}, {"pc": 9, "op": 0xfd}],
        }})
    }

    fn calls(arena: Vec<Value>) -> Vec<(Vec<u8>, Option<String>)> {
        let result = json!({"traces": [["Execution", {"arena": arena}]]});
        failed(&result, &[0x60, 0x01], &["f0".into(), "F1".into()]).into_iter().map(|call| (call.output, call.passes)).collect()
    }

    #[test]
    fn the_last_failed_call_of_the_runtime_is_found_with_what_it_passes_on() {
        let made = |at| frame(at, "CREATE", true, "0x6001ff", &[]);
        let test = |to: &[usize]| frame("test", "CALL", false, "0x", to);

        // Another account's revert is none of ours, and neither is a success.
        assert!(calls(vec![test(&[1, 2, 3]), made("a"), frame("b", "CALL", false, "0xbb", &[]), frame("a", "CALL", true, "0x", &[])]).is_empty());
        // The later of two, whose output has no source below.
        assert_eq!(calls(vec![test(&[1, 2, 3]), made("a"), frame("a", "CALL", false, "0x11", &[]), frame("a", "CALL", false, "0x22", &[])]),
            [(vec![0x22], None)]);
        // It passes on what a token reverted with.
        assert_eq!(calls(vec![test(&[1, 2]), made("a"), frame("a", "CALL", false, "0xbb", &[3]), frame("b", "CALL", false, "0xbb", &[])]),
            [(vec![0xbb], Some("b".into()))]);
        // Or what the same runtime did in another account, the inner one first.
        assert_eq!(calls(vec![test(&[1, 2, 3]), made("a"), made("c"), frame("a", "CALL", false, "0xcc", &[4]), frame("c", "CALL", false, "0xcc", &[])]),
            [(vec![0xcc], None), (vec![0xcc], Some("c".into()))]);
    }

    /// The router fails after its facet: where it does is in the facet, and
    /// what a facet passes on is of the account below that.
    #[test]
    fn a_call_that_the_router_sent_on_failed_in_its_facet() {
        let sent = |ok, output, to: &[usize]| {
            let mut facet = frame("f1", "DELEGATECALL", ok, output, to);
            facet["trace"]["steps"] = json!([{"pc": 3, "op": 0x57}]);
            facet
        };
        let found = |output, facet: Value, more: Vec<Value>| {
            let arena = [vec![frame("test", "CALL", false, "0x", &[1, 2]), frame("a", "CREATE", true, "0x6001ff", &[]), frame("a", "CALL", false, output, &[3]), facet], more].concat();
            let calls = failed(&json!({"traces": [["Execution", {"arena": arena}]]}), &[0x60, 0x01], &["f0".into(), "F1".into()]);
            calls.into_iter().map(|c| (c.output, c.facet, c.steps[0].0, c.passes)).collect::<Vec<_>>()
        };

        assert_eq!(found("0xaa", sent(false, "0xaa", &[]), vec![]), [(vec![0xaa], Some(1), 3, None)]);
        // A facet returns a byte where the contract reverts with no data.
        assert_eq!(found("0x", sent(true, "0x00", &[]), vec![]), [(vec![], Some(1), 3, None)]);
        assert_eq!(found("0xbb", sent(false, "0xbb", &[4]), vec![frame("b", "CALL", false, "0xbb", &[])]), [(vec![0xbb], Some(1), 3, Some("b".into()))]);
    }
}
