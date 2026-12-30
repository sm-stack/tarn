//! tarn: compile a kernel graph to EVM bytecode and check the bytes against it.
//!
//! For structured kernels, --hot 1 prices runtime gas over --runs calls
//! (default 500) and --turns trips per loop (default 8), plus 200 gas per
//! deployed byte. It permits individual paths to get more expensive.
//!
//! A graph is the text `formal/Tarn/Surface/Export.lean` prints.
//!
//! The commands of a project are in `project`, and `tarn --help` lists them.
//! It leaves out the ones below, which are for compiler development: `lean`,
//! `evm`, `fragment`, `frame-plan`, `mutants`, `inject`, `inline`, `yul`,
//! `pack` and `opcodes`.
//!
//!   tarn lean <graph> <outdir> <name> [search]       bytecode inside the subset Lean models, straight-line
//!                                                     and looped, each with its witness; for a kernel
//!                                                     that branches or loops on an input, one build with
//!                                                     a plan of its pieces
//!   tarn evm <graph> <outdir> <name> [search]        cheapest bytecode, straight-line and looped; no Lean proof
//!   tarn fragment <graph> <outdir> <name> [search]   body of a Yul `verbatim` and a wrapper object; no Lean proof
//!   tarn mutants <graph> <hexfile> <count> <outdir>  flip bytes; keep what the checker accepts
//!   tarn inject <graph> <count> <outdir>             break the compiler; keep what the checker accepts
//!
//!   tarn inline <ir.yul> <function prefix> <fragment.hex> <out.yul>
//!                                                     replace one function body in solc's IR by a `verbatim`
//!   tarn yul <in.yul> <out.hex>                        compile a Yul object with $SOLC to runtime hex
//!   tarn pack <code.hex> <signatures> <Name> <outdir> <codehash> <address> [--theorem <name>] [--statements <file>]
//!                                                     a code made ready for a Solidity project, as
//!                                                     a tree to copy into one: src/I<Name>.sol (an
//!                                                     interface, the address, the hash and a check of
//!                                                     it), test/<Name>.t.sol and
//!                                                     script/Deploy<Name>.s.sol for forge, and under
//!                                                     tarn/ the code and its init code. A signature is
//!                                                     `name(type [name], ...)(type, ...)`: one, or for a
//!                                                     contract behind a dispatcher one for each
//!                                                     function, `;` between, in the order of the
//!                                                     selectors in the kernel of words beside the code
//!                                                     (`.ir`). The hash and the address are what
//!                                                     `evmrun deploy` printed. Refuses a code of more
//!                                                     than 24,576 bytes, and a signature whose head is
//!                                                     not the words its function takes from a call
//!   tarn opcodes                                     the opcodes `tarn pack` reads a code by, for
//!                                                     `make rules` to hold to the model's
//!
//! `tarn lean ... --form <label>=<graph>`, as many times as there are forms,
//! takes other graphs of the same kernel, each read from a function that is
//! the same function (its loops taken several turns at a time, say), lays
//! each out and keeps the cheapest by gas at `--turns` turns of each loop
//! over `--runs` calls plus 200 a byte; `<name>.form` then says which, the
//! first graph's label being what `--as` gives.
//! `tarn lean ... --placed <graph>` takes a second graph, the same kernel
//! with its functions written in place where they are called, lays out both
//! and keeps the cheaper; `<name>.form` then says `called` or `placed`.
//! `tarn lean ... --hint <graph>` takes a second graph of a kernel that is
//! field arithmetic in a straight line: the same function computed another
//! way, written by anyone. It is trusted for nothing. Its build is kept in
//! the place of the kernel's own only where a certificate is found that its
//! words are the source's (`hint.rs`) and it is cheaper over `--runs` calls
//! plus 200 a byte; the report says which, and why not. For a kernel that
//! calls functions the graph is of one of them, of as many calldata words
//! as it has arguments, in their order: each function that is field
//! arithmetic in a straight line of that many is laid out as the graph
//! computes it too, the kernel around it as it is, and kept likewise.
//!
//! search: --beam N --moves N --swap N --lookahead N --slack N
//! and --again N: a build is made once more with no copy of a value read
//! for the last time where its search looked at no more than N million
//! layouts (20 unless given, 0 for never).
//! and --simplify 0: disable word rewrites, fixed copies and affine
//! index bounds. Rewrites are for a single graph without hints.
//! and --stop-only 0: keep the counter even where the first stop test
//! and a bound on the turns suffice.
//! and --shapes 0: one layout of each loop, its state in the source's
//! order, and no other tried: a build of bounded time.
//! and --runs N, the calls the contract is expected to get (500 unless
//! given): the more, the less a byte of code counts against a unit of gas.

//!
//! --word-bounds 1 propagates bounds through AND and DIV. --static-entries 1
//! folds fixed region addresses. --read-schedule 1 schedules read-only runs,
//! --entry-cost 1 prices entry shuffles in --align-turns, and --keep-spills 1
//! retains dominating spill slots across local edges.
//! With --hot 1, --literal-turns 1 rematerializes pooled constants in
//! inner turns. --immediate-offsets 1 emits a literal offset at each
//! array address ADD. --hot-body N selects a source loop body for a
//! bounded strict beam (up to three). Project builds choose these
//! automatically. --stride-bounds 1 tries scaled induction certificates.
//! --products 1 isolates checked power-of-two shifts from array rewrites.
//! --products 2 also tries advancing a private loop base by a fixed stride.
//! --lanes 1 allows unpacking even under high register pressure and
//! removes masks implied by numeric bounds. --lazy-mod 1 delays in-range
//! modular operations. --pin 1 tries stack reuse of wide literals.
//! --cascade 1 shares compatible hash prefixes and switch tails.
//! With --hot 1 it also explores larger fixed array loops. To expand
//! shared frames, feed the IDs from cascade-plan <plan> <hex> <limit>
//! to the Lean reader (reify_plan%) before the final layout.
//! --align-turns 1 tries local leaf-loop permutations even with --shapes 0.
//! --fuse-count 1 shares a descending index with the backedge counter.
//! --deep-operands 1 retries failed operand placement with spill headroom
//! when --places is nonzero. All three are opt-in.
//! --bounded-joins 1 skips the permutation search for structured joins
//! above seven slots, using direct swaps or the existing spill fallback.
//! For shared scalar frames, run `tarn frame-plan graph names budget
//! --hot 1` on the initial export with names from Lean's frame_names%.
//! Re-export with tarn.inlineFrames set to the resulting placement list.
//! Budget is the estimated number of additional bytes for expansion.
mod frame_plan;
mod project;
mod schedules;
mod scout;

use schedules::{Kept, Schedule};

use tarn::codegen::{self, Fitted, Objective, Unify};
use tarn::effort::{self, Effort};
use tarn::graph::{parse, parse_contract, Parsed};
use tarn::hint;
use tarn::lift;
use tarn::lower::{self, LOp};
use tarn::pack;
use tarn::period;
use tarn::site;
use tarn::words::{words, AtOnce, Shared};
use tarn::yul;
use std::fmt::Display;
use std::path::Path;
use std::time::Instant;

/// Measure a build phase only when requested. Keep the timing out of the
/// optimizer's trial protocol and the files consumed by the checker.
struct Phase(String, Instant, Option<(u64, u64)>);

impl Phase {
    fn start(name: impl Into<String>) -> Option<Self> {
        (std::env::var("TARN_TIME").as_deref() == Ok("1")).then(|| Self(name.into(), Instant::now(), codegen::counted()))
    }
}

impl Drop for Phase {
    fn drop(&mut self) {
        let done = self.2.zip(codegen::counted()).map(|(old, new)| format!(", {} frames, {} searches", new.0 - old.0, new.1 - old.1));
        println!("  [time] {}: {:.3} s{}", self.0, self.1.elapsed().as_secs_f64(), done.unwrap_or_default());
    }
}

// Keep standalone CLI messages readable. Only the optimizer's child
// process speaks the trial diagnostic protocol.
fn refuse_layout(rule: &str, detail: String) -> ! {
    if is_candidate() {
        eprintln!("{}", if rule == EFFORT { project::exhausted(rule, detail) } else { project::refusal("layout", rule, detail) });
    } else {
        eprintln!("{}", site::plain(&detail));
    }
    std::process::exit(1)
}

/// The rule of a trial that ran past its limit, how its message starts, and
/// the file with its work.
const EFFORT: &str = "effort";
const PAST_LIMIT: &str = "past its limit after";
const WORK_FILE: &str = "work";

fn is_candidate() -> bool {
    std::env::args().nth(1).as_deref() == Some("__candidate")
}

/// Where a build says which buffers have to start higher for a layout.
static ROOM: std::sync::OnceLock<String> = std::sync::OnceLock::new();

fn ask_room(outdir: &str, name: &str) {
    let file = ROOM.get_or_init(|| format!("{outdir}/{name}.under"));
    remove(file);
}

/// An error of a layout. The project driver resolves the places in it, and
/// a graph named on the command line has no sources to resolve them in.
fn said(why: impl Display) -> String {
    let why = why.to_string();
    if is_candidate() { why } else { site::plain(&why) }
}

/// Why the kernel is not laid out, with nodes of the graph that was read
/// and not of what `rewrite`, if it was applied, made of it.
fn not_laid(why: &str, rewrite: &str) -> String {
    let map = site::moves(&std::fs::read_to_string(rewrite).unwrap_or_default(), "MAP");
    let known = |unit| map.keys().any(|&(u, _)| u == unit);
    let why = site::renumber(why, |unit, node| if known(unit) { site::origin(&map, unit, node) } else { Some(node) });
    format!("not laid out: {why}")
}

/// Have a trial say on its own line which panic no other trial may hide.
fn report_broken() {
    let shown = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        shown(info);
        let why = info.payload().downcast_ref::<String>();
        if let Some(why) = why.filter(|why| why.starts_with(tarn::verify_ir::BROKEN)) {
            eprintln!("{}", project::broken(why));
        }
    }));
}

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

/// End with what is wrong with the command line, or with a file it names.
fn refuse(why: impl Display) -> ! {
    eprintln!("tarn: {why}\nRun 'tarn --help' for usage.");
    std::process::exit(2)
}

fn or_refuse<T, E: Display>(result: Result<T, E>) -> T {
    result.unwrap_or_else(|why| refuse(why))
}

/// End a trial that a file stopped, which tells nothing of the layout.
fn stop(why: String) -> ! {
    eprintln!("{}", project::unfinished(why));
    std::process::exit(1)
}

fn on_disk<T>(result: std::io::Result<T>, doing: &str, path: &Path) -> T {
    result.unwrap_or_else(|why| {
        let why = format!("cannot {doing} {}: {why}", path.display());
        if is_candidate() { stop(why) } else { refuse(why) }
    })
}

fn remove(path: &str) {
    if Path::new(path).exists() {
        on_disk(std::fs::remove_file(path), "remove", path.as_ref());
    }
}

fn try_read(path: &str) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|why| format!("cannot read {path}: {why}"))
}

fn read(path: &str) -> String {
    on_disk(std::fs::read_to_string(path), "read", path.as_ref())
}

fn make_dir(path: &str) {
    on_disk(std::fs::create_dir_all(path), "create", path.as_ref())
}

/// Write an output, in a directory that may not exist yet.
fn write(path: impl AsRef<Path>, data: impl AsRef<[u8]>) {
    let path = path.as_ref();
    let made = path.parent().map_or(Ok(()), std::fs::create_dir_all);
    on_disk(made.and_then(|()| std::fs::write(path, data)), "write", path)
}

fn read_hex(path: &str) -> Vec<u8> {
    let text = read(path);
    let digits = text.trim().trim_start_matches("0x");
    if digits.len() % 2 != 0 || !digits.bytes().all(|c| c.is_ascii_hexdigit()) {
        refuse(format!("{path} does not hold an even number of hexadecimal digits"));
    }
    evmrun::from_hex(digits)
}

fn try_graph(path: &str) -> Result<Parsed, String> {
    graph_in(path, &try_read(path)?)
}

fn graph_in(path: &str, text: &str) -> Result<Parsed, String> {
    if text.starts_with("X ") {
        return Err(format!("{path} is a contract of several functions, which only `tarn lean` compiles"));
    }
    Ok(parse(text))
}

/// End with what is wrong in Tarn's own work, with the exit code of a panic.
/// A trial does panic. A driver reads either as a bug, and exit code 1 as one
/// layout less.
fn fail(why: impl Display) -> ! {
    if is_candidate() {
        panic!("{why}");
    }
    eprintln!("tarn: {why}");
    std::process::exit(101)
}

/// What the Rust check says of code that was just made.
fn checked<T>(step: &str, result: Result<T, String>) -> T {
    result.unwrap_or_else(|why| fail(format!("a bug in tarn: its own check refuses the code at {step}: {why}")))
}

/// A graph that Tarn wrote itself.
fn read_graph(path: &str) -> Parsed {
    let text = try_read(path).unwrap_or_else(|why| if is_candidate() { stop(why) } else { fail(why) });
    graph_in(path, &text).unwrap_or_else(|why| fail(why))
}

/// A graph named on the command line.
fn given_graph(path: &str) -> Parsed {
    or_refuse(try_graph(path))
}

/// A graph for a build that cannot revert: dropping a requirement would be
/// compiling another function.
fn read_total(path: &str) -> Parsed {
    let parsed = given_graph(path);
    if !parsed.requires.is_empty() {
        refuse(format!("{path} has requirements, which only `tarn lean` compiles"));
    }
    parsed
}

fn op_counts(ops: &[LOp]) -> String {
    let count = |f: fn(&LOp) -> bool| ops.iter().filter(|op| f(op)).count();
    format!(
        "MUL {} MULMOD {} ADDMOD {} ADD {} SHL {} MOD {}",
        count(|op| matches!(op, LOp::Mul(..))),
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
    make_dir(outdir);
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
            Ok(emitted) => codegen::compete(emitted, &low, period.as_ref(), opt),
            Err(why) => {
                println!("  [{tag}] not emitted: {why}");
                continue;
            }
        };
        println!("  [{tag}] {} (model {})", op_counts(&low.ops), low.cost);
        println!("  [{tag}] bytecode {} B, modelled gas {}, scheduled in {:.1?}", emitted.code.len(), emitted.gas, started.elapsed());
        let lifted = checked("lift", lift::lift(&emitted.code, g.modulus));
        checked("check", lift::check(&lifted, &g, &outputs));
        println!("  [{tag}] check PASS ({} steps, {} lifted nodes)", lifted.steps, lifted.nodes.len());
        write(file, to_hex(&emitted.code));
    }
}

/// One build of a kernel for the Lean checker: its code, the kernel of words
/// it was laid out from with its facts, and the witness or the plan.
struct Build {
    tag: &'static str,
    file: String,
    code: Vec<u8>,
    gas: u64,
    words: String,
    facts: String,
    /// The copy with its arrays (`Words::low`), for `<name>.low`.
    low: String,
    /// The extension of the last file, `wit` or `plan`, and its text.
    guide: (&'static str, String),
    /// What the model says it costs (`Structured::model`), for `<name>.gas`.
    model: String,
}

/// The work the search may do for a form of a kernel other than the first
/// (`codegen::worked`): about five minutes.
const FORM_WORK: u64 = 400_000_000;

/// What a build costs over the calls expected: its gas each time, and what
/// its bytes cost to deploy once.
fn cost(gas: u64, bytes: usize, opt: &codegen::Options) -> u128 {
    Objective::gas(opt).total(bytes, 1, gas.into())
}

/// `<name>.low` beside a build of a kernel that keeps arrays: the copy
/// the lower check runs against.
fn write_low(outdir: &str, name: &str, low: &str) {
    if !low.is_empty() {
        write(format!("{outdir}/{name}.low"), low);
    }
}

/// What each method pays at most in a frame that shares code to fit, or within
/// what it may pay: none of it for a build that shares all it can. `gas` has
/// the methods of the build for gas where this one starts from the layouts for
/// size. What those cost, the masks that they compute included, is counted too.
fn fit_note(built: &codegen::Structured, done: &codegen::Outlined, before: usize, limit: usize, gas: Option<&[codegen::Method]>, small: bool) -> Vec<String> {
    if done.paid.is_empty() { return Vec::new(); }
    let over = if limit > 0 && before > limit { format!(", over the limit of {limit} B") } else { String::new() };
    let layout = if small && gas.is_none() { ", beside the layout for size" } else { "" };
    let mut lines = vec![format!("{} B for {before} B{over}. What a call that returns pays at most{layout}:", built.linked().len())];
    let mut free = 0;
    for (k, (m, paid)) in built.methods.iter().zip(&done.paid).enumerate() {
        // The ways are others where the two builds are of different graphs.
        let laid = gas.map(|gas| gas.get(k).and_then(|old| m.dearer(old)));
        let (way, turn) = laid.flatten().unwrap_or_default();
        let unknown = laid == Some(None);
        if paid.calls == 0 && way == 0 && turn == 0 && !unknown { free += 1; continue; }
        let name = m.selector.map_or("without a selector".into(), |id| format!("0x{id:08x}"));
        let turns = if paid.turn + turn > 0 { format!(", and {} in each turn", paid.turn + turn) } else { String::new() };
        let shared = if paid.calls > 0 { format!(", in {} places", paid.calls) } else { String::new() };
        let of_it = match (way, paid.calls) {
            (0, _) => String::new(),
            (_, 0) => " for the layout".into(),
            _ => format!(", {way} of it for the layout"),
        };
        let not = if unknown { ", beside a layout with other ways" } else { "" };
        lines.push(format!("  {name}: {} gas{of_it}{turns}{shared}{not}", paid.gas + way));
    }
    lines.push(format!("  {free} other methods: nothing"));
    lines
}

/// What a turn of each loop costs, for a build's report.
fn turn_note(turns: &[u32]) -> String {
    let costs: Vec<String> = turns.iter().filter(|&&turn| turn > 0).map(|turn| turn.to_string()).collect();
    if costs.is_empty() { String::new() } else { format!(" (a turn: {})", costs.join(", ")) }
}

/// A kernel as read, and the copies of it to lower: with equal nodes shared
/// and constants folded and, where that changed anything, as it is written.
/// The cheaper build is kept, so sharing never costs: a value shared across
/// the sides of a branch must be kept on the stack, which may cost more than
/// computing it again, or not fit. Then the copy that was kept with
/// numbers added to a word one after another added at once, where there
/// are any: in its bodies, and in its own nodes too. One of those is kept
/// only where it is cheaper and no way through the code is dearer: in a
/// turn of a loop a walk through calldata is then offsets from one
/// pointer, and before the loop the same costs a swap as often as not.
struct Kernel {
    source: Parsed,
    copies: Vec<Copy>,
    split: Option<Shared>,
    /// What a search with `Options::scout` needs to end early.
    scout: Option<scout::Scout>,
}

/// Where the words of a copy stand: as in the graph, or where they are first read
/// (`Shared::first_use`). There what no turn of a loop changes stands before the
/// loop, or in its turns where the stack has no room for it.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Order {
    Graph,
    FirstUse,
    InTurns,
}

/// A copy of a kernel to lower: what it is called in a build's report,
/// whether its nodes are shared, whether its sums are at once, whether a
/// function of it is computed as a hint does, where its words stand, and the
/// copy.
struct Copy {
    how: &'static str,
    share: bool,
    at_once: bool,
    hinted: bool,
    order: Order,
    shared: Shared,
}

fn layout_price(built: &codegen::Structured, opt: &codegen::Options) -> u128 {
    if opt.objects {
        u128::from(built.gas)
    } else {
        cost(built.typical(&Objective::gas(opt)), built.linked().len(), opt)
    }
}

/// Whether the layout of a rewritten graph is taken in place of `kept`.
fn better(new: &codegen::Structured, kept: &codegen::Structured, opt: &codegen::Options, ordered: bool) -> bool {
    let (new, kept) = (new.early(), kept.early());
    if ordered && opt.small { new.improves_ways(kept, &kept.whole, &Objective::size(opt)) }
        else if opt.hot { new.prefer(kept, opt) } else { nowhere_dearer(new, kept, opt) }
}

/// Cheaper over the expected calls and no return path dearer. An ordered
/// frame has its own in `whole`, and `paths` has none of them.
fn nowhere_dearer(new: &codegen::Structured, kept: &codegen::Structured, opt: &codegen::Options) -> bool {
    let price = |b: &codegen::Structured| layout_price(b, opt);
    let no_dearer = |a: &[u32], b: &[u32]| a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x <= y);
    price(new) < price(kept) && new.gas <= kept.gas && no_dearer(&new.paths, &kept.paths) && no_dearer(&new.turns, &kept.turns)
        && new.whole.nowhere_dearer(&kept.whole)
}

impl Kernel {
    /// A kernel that keeps arrays has the one copy, shared: the check
    /// of its memory reads no node twice, and the check of the copy
    /// against the source knows no sum at once.
    fn of(source: Parsed, copies: Copies) -> Kernel {
        Self::try_of(source, copies).unwrap_or_else(|why| {
            refuse_layout("regions", format!("not laid out: {why}"))
        })
    }

    fn try_of(source: Parsed, Copies { share, fold, stops, simplify, satellites, specialize, hot, word_bounds, stride_bounds, forward, .. }: Copies) -> Result<Kernel, String> {
        if cfg!(test) || tarn::verify_ir::enabled() {
            tarn::verify_ir::hold("sharing", tarn::verify_ir::parsed(&source));
        }
        let arrays = tarn::graph::has_payloads(&source.requires, &source.bodies) || source.graph.needs_regions(&source.bodies);
        let (share, fold) = (share || arrays, fold && !arrays);
        let local_words = share && hot && !arrays;
        let options = |share: bool, split_reads: bool| tarn::arrays::Options { stops, simplify, satellites, specialize, split_reads, hot: hot && (share || local_words), word_bounds, stride_bounds, forward };
        let copy_with = |share: bool, fold: AtOnce, split_reads: bool| {
            Shared::with_required(&source.graph, &source.outputs, &source.bodies, &source.requires, share, fold, options(share, split_reads), &source.ran)
        };
        let copy = |share, fold| copy_with(share, fold, false);
        let mut copies = vec![Copy { how: if share { "shared" } else { "as written" }, share, at_once: false, hinted: false, order: Order::Graph, shared: copy(share, AtOnce::Nowhere)? }];
        let differs = |copy: &Shared, nodes: &[tarn::graph::FNode], bodies: &[tarn::graph::Body]| {
            copy.graph.nodes != nodes || copy.bodies.iter().zip(bodies).any(|(copied, other)| copied.graph.nodes != other.graph.nodes)
        };
        let changed = differs(&copies[0].shared, &source.graph.nodes, &source.bodies);
        if share && changed && !arrays {
            copies.push(Copy { how: if local_words { "local words" } else { "as written" }, share: false, at_once: false, hinted: false, order: Order::Graph, shared: copy(false, AtOnce::Nowhere)? });
        }
        // One array anywhere has all of the kernel shared, and a method with
        // none pays for it where its arguments then stay on the stack.
        if arrays {
            let shared = Shared::words_apart(&source.graph, &source.outputs, &source.bodies, &source.requires, options(true, false), &source.ran).ok();
            // One more read frees one place on the stack, which paid for no
            // kernel here and has each layout searched twice.
            if let Some(shared) = shared.filter(|s| s.more_reads(&copies[0].shared) > 1) {
                copies.push(Copy { how: "shared but for calldata words", share: true, at_once: false, hinted: false, order: Order::Graph, shared });
            }
        }
        let plain = copies.len();
        // An ordered frame once more with each word where it is first read,
        // which the names of its source have no part in (`or_first_use`).
        let ordered = [(Order::FirstUse, false), (Order::FirstUse, true), (Order::InTurns, false), (Order::InTurns, true)];
        for (order, share) in ordered.into_iter().filter(|_| !arrays) {
            if let Some(shared) = Shared::first_use(&source.graph, &source.outputs, &source.requires, share, order == Order::FirstUse) {
                if copies.iter().all(|copy| copy.shared.graph.nodes != shared.graph.nodes) {
                    copies.push(Copy { how: if share { "by first use, shared" } else { "by first use" }, share, at_once: false, hinted: false, order, shared });
                }
            }
        }
        for at in 0..if fold { plain } else { 0 } {
            let share = copies[at].share;
            let (inside, all) = (copy(share, AtOnce::Bodies)?, copy(share, AtOnce::Everywhere)?);
            let within = differs(&inside, &copies[at].shared.graph.nodes, &copies[at].shared.bodies);
            let beyond = differs(&all, &inside.graph.nodes, &inside.bodies);
            if within {
                let how = if share { "shared, sums at once in its bodies" } else { "as written, sums at once in its bodies" };
                copies.push(Copy { how, share, at_once: true, hinted: false, order: Order::Graph, shared: inside });
            }
            if beyond {
                let how = if share { "shared, sums at once" } else { "as written, sums at once" };
                copies.push(Copy { how, share, at_once: true, hinted: false, order: Order::Graph, shared: all });
            }
        }
        // Independently bounded reads need no cut for safety. Keep the
        // eager graph as a competitor: a load may fail to sink or the
        // extra jump may cost more than the work saved.
        let split = if arrays && !hot {
            let plain = &copies[0].shared;
            copy_with(true, AtOnce::Nowhere, true)
                .ok().filter(|s| differs(s, &plain.graph.nodes, &plain.bodies))
        } else { None };
        Ok(Kernel { source, copies, split, scout: None })
    }

    fn words(&self, shared: &Shared, low: &lower::Lowered) -> Result<tarn::words::Words, String> {
        words(&self.source.graph, &self.source.outputs, &self.source.bodies, &self.source.requires, &self.source.ran, shared, low)
    }

    /// More copies: each that is not of sums at once, with a function's
    /// body computed as the graph at `path` does, a second graph of that
    /// function. The graph is field arithmetic in a straight line of the
    /// function's arguments, read as calldata words in their order. It is a
    /// hint and no more: whether it computes the function is for the
    /// certificate (`hint.rs`), found when such a copy is laid out, and
    /// the copy is kept as one of sums at once is, where it is cheaper and
    /// no way through the code is dearer.
    fn hint(&mut self, path: &str) {
        let other = given_graph(path);
        let source = &self.source;
        if !other.graph.plain() || !other.requires.is_empty() || other.graph.modulus != source.graph.modulus {
            println!("  [hint] not used: it is not field arithmetic in a straight line over the kernel's modulus");
            return;
        }
        // The functions: the bodies called, by the kernel or by a body.
        let graphs = std::iter::once(&source.graph).chain(source.bodies.iter().map(|body| &body.graph));
        let mut functions: Vec<usize> = graphs.flat_map(|g| g.loops.iter().filter(|l| l.count.is_none()).map(|l| l.body as usize)).collect();
        functions.sort();
        functions.dedup();
        let fits = |body: &tarn::graph::Body| {
            use tarn::graph::FNode::*;
            let arithmetic = body.graph.nodes.iter().all(|node| matches!(node, WVar(_) | Var(_) | OfWord(_) | Const(_) | Add(..) | Mul(..) | Neg(_)));
            let arguments = body.graph.nodes.iter().filter_map(|node| match node {
                WVar(j) | Var(j) => Some(*j as usize + 1),
                _ => None,
            });
            arithmetic && arguments.max() == Some(other.inputs.len()) && body.next.len() == other.outputs.len()
        };
        // The graph as a body: each calldata word is the argument of its
        // place, a word read as a field element where the function takes
        // it as a word.
        let body_of = |share: bool, body: &tarn::graph::Body| {
            use tarn::graph::FNode;
            let copy = Shared::of(&other.graph, &other.outputs, &[], &[], share, AtOnce::Nowhere).expect("a graph without arrays");
            let words = body.params(other.inputs.len());
            let mut graph = tarn::graph::FGraph::over(source.graph.modulus);
            let arguments: Vec<u32> = (0..other.inputs.len())
                .map(|j| match words[j] {
                    true => {
                        let word = graph.node(FNode::WVar(j as u32));
                        graph.node(FNode::OfWord(word))
                    }
                    false => graph.node(FNode::Var(j as u32)),
                })
                .collect();
            let mut to: Vec<u32> = Vec::with_capacity(copy.graph.nodes.len());
            for node in &copy.graph.nodes {
                let at = match *node {
                    FNode::Input(offset) => arguments[other.inputs.iter().position(|&read| read == offset).expect("a word the hint reads")],
                    ref node => graph.node(node.reading(|x| to[x as usize])),
                };
                to.push(at);
            }
            tarn::graph::Body::plain(graph, copy.outputs.iter().map(|&o| to[o as usize]).collect())
        };
        let mut more = Vec::new();
        for number in functions.into_iter().filter(|&number| fits(&source.bodies[number])) {
            for copy in self.copies.iter().filter(|copy| !copy.at_once) {
                let how = if copy.share { "hint, shared" } else { "hint, as written" };
                more.push(Copy { how, share: copy.share, at_once: false, hinted: true, order: Order::Graph, shared: copy.shared.with_hint(number, body_of(copy.share, &source.bodies[number])) });
            }
        }
        if more.is_empty() {
            println!("  [hint] not used: no function of the kernel is field arithmetic in a straight line of {} arguments and {} results", other.inputs.len(), other.outputs.len());
        }
        self.copies.extend(more);
    }

    /// The cheapest layout among the copies of a kernel that branches, loops
    /// or requires, placed at code offset `base`: first with the search as
    /// given, over the calls expected. Then each copy with swaps to any
    /// depth, which is taken only where it is cheaper than that one and no
    /// way through the code is dearer: not the costlier path, a turn of a
    /// loop, the way to a revert or a side of a branch. Cheaper on the
    /// costlier path alone, it made a revert of the key check 9 gas dearer.
    /// Where no copy is laid out, all once more by need (`by_need`): only
    /// then, so that a kernel that was laid out is laid out as it was, and
    /// only where a stretch failed that it would try in another order.
    fn structured(&self, opt: &codegen::Options, base: usize, label: &str) -> (codegen::Structured, tarn::words::Words) {
        self.try_structured(opt, base, label).unwrap_or_else(|| {
            refuse_layout("schedule", format!("{label}: no copy of the kernel could be laid out"))
        })
    }

    /// What each buffer of the graph has to start at for `built`, in the file
    /// that says so (`ROOM`): the graph is made again with it if there is no
    /// other layout.
    fn asks_room(&self, built: &codegen::Structured, opens: usize, label: &str) {
        let mut under = vec![0; self.source.graph.opens()];
        if opens != under.len() { return; }
        for raise in &built.under { under[raise.buffer] = raise.base; }
        let under = under.iter().map(usize::to_string).collect::<Vec<_>>().join(" ");
        println!("  [{label}] room for the words kept below the buffers: {under}");
        if let Some(file) = ROOM.get() { write(file, under + "\n"); }
    }

    fn try_structured(&self, opt: &codegen::Options, base: usize, label: &str) -> Option<(codegen::Structured, tarn::words::Words)> {
        let _phase = Phase::start(format!("{label}, layouts for {}{}", if opt.small { "size" } else { "gas" }, if opt.region.is_some() { " with a region" } else { "" }));
        // The scout is asked once, and not again by need.
        let (scouting, opt) = (opt, &codegen::Options { scout: 0, ..*opt });
        let again = || {
            println!("  [{label}] no copy laid out: again, with each operation where it is first needed");
            self.laid_out_of(Order::Graph, &by_need(opt), base, label)
        };
        codegen::order_untried();
        let first = self.laid_out_of(Order::Graph, scouting, base, label).or_else(|| codegen::order_untried().then(again).flatten());
        self.or_first_use(first, opt, base, label)
    }

    /// The same, or nothing where no copy can be laid out.
    fn laid_out(&self, opt: &codegen::Options, base: usize, label: &str) -> Option<(codegen::Structured, tarn::words::Words)> {
        self.or_first_use(self.laid_out_of(Order::Graph, opt, base, label), opt, base, label)
    }

    /// The layout of the copies by first use, or `first`, that of the graph's
    /// own order, where that one is better (`stays`). The frame by first use is
    /// the one its source has without names, and a name may not cost gas. The
    /// two searches do not see each other: a copy that leads halfway can end
    /// behind. A frame that is the same in both orders is searched once. Where
    /// the words before its loops leave the stack no room, they stay in the turns.
    fn or_first_use(&self, first: Option<(codegen::Structured, tarn::words::Words)>, opt: &codegen::Options, base: usize, label: &str) -> Option<(codegen::Structured, tarn::words::Words)> {
        let has = |order: Order| self.copies.iter().any(|copy| copy.order == order);
        if first.is_some() && (opt.fast || !has(Order::FirstUse)) { return first; }
        let laid = [Order::FirstUse, Order::InTurns].into_iter().filter(|&order| has(order)).find_map(|order| self.laid_out_of(order, opt, base, label));
        let Some((new, words)) = laid else { return first };
        let Some((named, _)) = &first else { return Some((new, words)) };
        let keep = named.stays(&new, opt);
        println!("  [{label}, by first use] {} B, modelled gas {}, and {} B and {} in the graph's order{}", new.linked().len(), new.gas, named.linked().len(), named.gas, if keep { ": kept" } else { "" });
        if keep { first } else { Some((new, words)) }
    }

    /// The operations of a copy, where a turn's choices are branches if `jumps`.
    fn lowered(&self, shared: &Shared, jumps: bool) -> lower::Lowered {
        let choices = lower::Choices { jumps, regions: shared.low.is_some() };
        let mut asks = shared.requires.clone();
        let mut low = lower::lower_structured_with(&shared.graph, &shared.outputs, &shared.bodies, &asks, choices);
        shared.gather(&mut low);
        let mut sites = Vec::new();
        for &(place, r, under) in &self.source.ran {
            let p = shared.to[r as usize];
            // Even a live, single loop is a barrier if a later test can
            // fail. Keep the zero-turn path in requirement order too.
            if under.is_none() && (low.at(p).is_none() || self.source.ran.len() > 1 || place < shared.requires.len()) {
                sites.push(place);
                asks.push((p, Vec::new(), Vec::new()));
            }
        }
        if !sites.is_empty() {
            low = lower::lower_structured_with(&shared.graph, &shared.outputs, &shared.bodies, &asks, choices);
            for (place, (op, _, _)) in sites.into_iter().zip(low.requires.drain(shared.requires.len()..)) {
                if let lower::LOp::LoopOut(l, _) = low.ops[op as usize] {
                    low.ran.push((place, l));
                }
            }
        }
        low
    }

    /// The best layout among the copies by first use, or among the others.
    fn laid_out_of(&self, order: Order, opt: &codegen::Options, base: usize, label: &str) -> Option<(codegen::Structured, tarn::words::Words)> {
        // What a byte costs does not buy gas. An ordered frame is laid out
        // at Osaka's price first, and at a higher one it is laid out in
        // another way only where no way that returns gets dearer.
        let asked = opt;
        let ordered = self.copies.iter().any(|copy| copy.shared.graph.nodes.iter().any(|node| matches!(node, tarn::graph::FNode::Effect(..))));
        let opt = &codegen::Options { deployment_byte_gas: Some(opt.byte_gas), byte_gas: if ordered { opt.byte_gas.min(codegen::OSAKA_BYTE) } else { opt.byte_gas }, max_regress: 0, ..*opt };
        let price = |built: &codegen::Structured| layout_price(built, opt);
        let mut probes = Vec::new();
        let mut probe = |built: &codegen::Structured| {
            if ordered && codegen::counting() && probes.len() < 2 && built.under.is_empty() {
                let mut copy = built.clone();
                let fit = codegen::Options { fit: pack::CODE_LIMIT, ..*asked };
                probes.push(match share_code(&mut copy, &fit, None) {
                    Ok(Fitted::TooLarge(least)) => Some(least.bytes),
                    Ok(_) => Some(copy.linked().len()),
                    Err(_) => None,
                });
            }
        };
        let mut lowered = Vec::new();
        // The first layout that there is says of most codes that they are not
        // far over the limit. Nothing more is done for those.
        let mut scout = self.scout.as_ref().filter(|_| ordered && asked.scout > 0);
        let mut enough = |built: Option<&codegen::Structured>| {
            if built.is_some_and(|built| !built.under.is_empty()) { return; }
            if let Some(scout) = scout.take() { scout.after(self, built.map(|built| built.linked().len()), asked); }
        };
        let mut best: Option<(codegen::Structured, usize)> = None;
        let nowhere_dearer = |new: &codegen::Structured, kept: &_| {
            if opt.hot { new.prefer(kept, opt) } else { nowhere_dearer(new, kept, opt) }
        };
        // Each copy, and where a turn of a loop has a choice between words
        // the copy again with the choice a branch of the turn and not a
        // mask: one more way to lay the copy out, taken where no way
        // through is dearer. The dearest way through a turn is its price.
        let chooses = |shared: &Shared| shared.bodies.iter().any(|body| body.graph.nodes.iter().any(|node| matches!(node, tarn::graph::FNode::Ite(..))));
        let forms: Vec<(usize, bool)> = self.copies.iter().enumerate().filter(|(_, copy)| copy.order == order).flat_map(|(at, copy)| [(at, false), (at, true)].into_iter().filter(move |&(_, jumps)| if jumps { chooses(&copy.shared) } else { !opt.turn_jumps || !chooses(&copy.shared) })).collect();
        for &(at, jumps) in &forms {
            let Copy { how, share, at_once, hinted, shared, .. } = &self.copies[at];
            // Sums at once are tried of the copy that was kept alone.
            if *at_once && best.as_ref().is_some_and(|(_, kept)| self.copies[forms[*kept].0].share != *share) {
                lowered.push(None);
                continue;
            }
            let low = self.lowered(shared, jumps);
            let how = &if jumps { format!("{how}, a turn's choices as branches") } else { how.to_string() };
            let at = lowered.len();
            let mut words = match self.words(shared, &low) {
                Ok(words) => words,
                Err(why) => {
                    println!("  [{label}, {how}] not used: {}", said(why));
                    lowered.push(None);
                    continue;
                }
            };
            // Region masks and branches both serialize as T. Keep both
            // schedules in the price comparison when any body uses a mask.
            fn has_select(low: &lower::Lowered) -> bool {
                low.ops.iter().any(|op| matches!(op, lower::LOp::Select(..)))
                    || low.loops.iter().any(|lp| has_select(&lp.body))
            }
            let same = |mask: &Option<(codegen::Analysis, tarn::words::Words, u64)>| {
                mask.as_ref().is_some_and(|(prior, w, _)| w.graph == words.graph && !has_select(prior.low()))
            };
            if jumps && lowered.last().is_some_and(same) {
                lowered.push(None);
                continue;
            }
            let analysis = codegen::Analysis::new(low);
            let low = analysis.low();
            let (built, spent) = codegen::worked(|| analysis.emit(&words.places, opt, base));
            match built {
                Ok(built) => {
                    enough(Some(&built));
                    if ordered && opt.fast && built.under.is_empty() {
                        println!("  [{label}, {how}] first layout: {} B", built.linked().len());
                        if !built.foot_tests { words.omit_foot_tests(); }
                        return Some((built, words));
                    }
                    probe(&built);
                    words.notes.iter().for_each(|note| println!("  [{label}, {how}] {note}"));
                    // With its tables, as it would be alone.
                    println!("  [{label}, {how}] {} (model {})", op_counts(&low.ops), low.cost);
                    println!("  [{label}, {how}] {} B, modelled gas {} on the costlier path, one turn of each loop{}", built.linked().len(), built.gas, turn_note(&built.turns));
                    built.notes.iter().for_each(|note| println!("  [{label}, {how}] {note}"));
                    // Where two copies cost the same, the one whose other
                    // ways through cost less: its reverts, its branches.
                    let ways = |built: &codegen::Structured| built.paths.iter().chain(&built.turns).sum::<u32>();
                    // A copy with its sums at once, or with a function as a
                    // hint computes it, is one more way to lay out a copy
                    // that came before it: taken like swaps to any depth,
                    // where no way through is dearer.
                    let another = *at_once || *hinted || jumps;
                    let better = |kept: &codegen::Structured| match another || opt.hot || built.hoisted() {
                        true => nowhere_dearer(&built, kept),
                        // A call may take any number of turns: nothing
                        // before the loop pays for a dearer one. Where each
                        // is dearer in some turn, all turns together decide.
                        false if built.turns_dearer(kept) && kept.turns_dearer(&built) => built.turns_less_together(kept) && price(&built) < price(kept),
                        false => !built.turns_dearer(kept) && (kept.turns_dearer(&built) && built.whole.nowhere_dearer(&kept.whole)
                            || (price(&built), ways(&built)) < (price(kept), ways(kept))),
                    };
                    // A cheaper copy that is not taken: say where it is dearer.
                    let dearer = |what: &str, new: &[u32], old: &[u32]| -> Vec<String> {
                        new.iter().zip(old).enumerate().filter(|(_, (new, old))| new > old).map(|(k, (new, old))| format!("{what} {k} {new} for {old}")).collect()
                    };
                    match &best {
                        Some((kept, _)) if !better(kept) => {
                            if !opt.hot && another && price(&built) < price(kept) {
                                let ways = [dearer("way", &built.paths, &kept.paths), dearer("turn", &built.turns, &kept.turns)].concat();
                                println!("  [{label}, {how}] cheaper by {} over {} calls, not taken: dearer on {}", price(kept) - price(&built), opt.runs, ways.join(", "));
                            }
                        }
                        _ => best = Some((built, at)),
                    }
                }
                Err(why) => println!("  [{label}, {how}] not emitted: {}", said(why)),
            }
            lowered.push(Some((analysis, words, spent)));
        }
        // A frame that none of these lays out has more words than the stack has
        // room for. By the schedule that keeps the fewest words at a time it may
        // have a layout. Else they are kept below the buffers, some of which then
        // start higher.
        for (under, fewest) in [(false, true), (true, false), (true, true)] {
            if !ordered || best.as_ref().is_some_and(|(built, _)| built.under.is_empty()) { break; }
            // The scout has no layout with words below the buffers either.
            if under { enough(None); }
            let raised = |built: &codegen::Structured| price(built) + built.under.iter().map(|raise| 3 * raise.words as u128 * opt.runs as u128).sum::<u128>();
            let trial = codegen::Options { under, pressure: fewest || opt.pressure, remat: fewest || opt.remat, shapes: opt.shapes && !fewest, ..*opt };
            let what = match (under, fewest) {
                (false, _) => "with the fewest words at a time",
                (true, false) => "with words below the buffers",
                (true, true) => "with the fewest words at a time, some below the buffers",
            };
            for (at, &(copy, _)) in forms.iter().enumerate() {
                let Some((analysis, words, _)) = &lowered[at] else { continue };
                let how = self.copies[copy].how;
                match codegen::worked(|| analysis.emit(&words.places, &trial, base)).0 {
                    Ok(built) => {
                        enough(Some(&built));
                        // In fast mode the first feasible schedule also
                        // decides the room needed for spills. Redraw the
                        // graph before searching further schedules.
                        if opt.fast && !built.under.is_empty() && ROOM.get().is_some()
                            && self.copies[copy].shared.graph.opens() == self.source.graph.opens() {
                            self.asks_room(&built, self.source.graph.opens(), label);
                            return None;
                        }
                        if opt.fast && built.under.is_empty() {
                            let mut words = lowered[at].take()?.1;
                            if !built.foot_tests { words.omit_foot_tests(); }
                            return Some((built, words));
                        }
                        probe(&built);
                        println!("  [{label}, {how}] {what}: {} B, modelled gas {}{}", built.linked().len(), built.gas, if built.under.is_empty() { String::new() } else { format!(", {} of them higher", built.under.len()) });
                        if best.as_ref().is_none_or(|(kept, _)| raised(&built) < raised(kept)) { best = Some((built, at)); }
                    }
                    Err(why) => println!("  [{label}, {how}] {what}: {}", said(why)),
                }
            }
        }
        if ordered && codegen::counting() {
            let size = |n: usize| probes.get(n).copied().flatten().map_or_else(|| "na".to_string(), |bytes| bytes.to_string());
            println!("  [probe] L1={} L2={} {label} first_use={}", size(0), size(1), order != Order::Graph);
        }
        if best.as_ref().is_some_and(|(built, _)| !built.under.is_empty()) {
            let (built, at) = best?;
            self.asks_room(&built, self.copies[forms[at].0].shared.graph.opens(), label);
            return None;
        }
        for (at, &(copy, jumps)) in forms.iter().enumerate() {
            let how = &if jumps { format!("{}, a turn's choices as branches", self.copies[copy].how) } else { self.copies[copy].how.to_string() };
            let Some((analysis, words, spent)) = &lowered[at] else { continue };
            let wide = match codegen::deeper(opt, *spent) {
                Ok(wide) => wide,
                Err(why) => {
                    why.into_iter().for_each(|why| println!("  [{label}, {how}] {why}"));
                    continue;
                }
            };
            let better = |new: &codegen::Structured| best.as_ref().is_none_or(|(kept, _)| nowhere_dearer(new, kept));
            match codegen::worked(|| analysis.emit(&words.places, &wide, base)).0 {
                Ok(built) if better(&built) => {
                    println!("  [{label}, {how}] swaps to any depth: {} B, modelled gas {}, cheaper and no return path dearer: kept", built.linked().len(), built.gas);
                    best = Some((built, at));
                }
                Ok(built) => println!("  [{label}, {how}] swaps to any depth: {} B, modelled gas {}, not cheaper or dearer some way through", built.linked().len(), built.gas),
                Err(why) => println!("  [{label}, {how}] swaps to any depth: {}", said(why)),
            }
        }
        // The copy that is kept, once more with no copy of a last read:
        // of that copy alone, the search being three times the first's.
        if let Some((analysis, words, spent)) = best.as_ref().and_then(|(_, at)| lowered[*at].as_ref()) {
            let how = &self.copies[forms[best.as_ref().expect("a copy").1].0].how;
            match codegen::stricter(opt, *spent) {
                Ok(strict) => match codegen::worked(|| analysis.emit(&words.places, &strict, base)).0 {
                    Ok(built) if best.as_ref().is_some_and(|(kept, _)| nowhere_dearer(&built, kept)) => {
                        println!("  [{label}, {how}] no copy of a last read: {} B, modelled gas {}, cheaper and no return path dearer: kept", built.linked().len(), built.gas);
                        best.as_mut().expect("a copy").0 = built;
                    }
                    Ok(built) => println!("  [{label}, {how}] no copy of a last read: {} B, modelled gas {}, not cheaper or dearer some way through", built.linked().len(), built.gas),
                    Err(why) => println!("  [{label}, {how}] no copy of a last read: {}", said(why)),
                },
                Err(why) => why.into_iter().for_each(|why| println!("  [{label}, {how}] {why}")),
            }
        }
        if let Some(s) = &self.split {
            let choices = lower::Choices { jumps: true, regions: s.low.is_some() };
            let low = lower::lower_structured_with(&s.graph, &s.outputs, &s.bodies, &s.requires, choices);
            if let Ok(words) = self.words(s, &low) {
                if let Ok(new) = codegen::worked(|| codegen::emit_structured(&low, &words.places, opt, base)).0 {
                    if best.as_ref().is_none_or(|(old, _)| new.improves(old)) {
                        println!("  [{label}] kept short-circuit guards on private reads");
                        return Some((new, words));
                    }
                }
            }
        }
        let (mut built, at) = best?;
        let (analysis, mut words, _) = lowered[at].take()?;
        let low = analysis.low();
        let mut laid = Laid { byte_gas: asked.byte_gas.into(), whole: built.whole.clone(), methods: built.methods.clone(), ..Laid::default() };
        // Hot objects already compete under pressure per frame. Repeating
        // the whole search for each global pressure setting also rebuilds
        // all cold frames and can discard the selected hot schedules.
        if opt.objects && opt.hot_frames[0].is_some() { return Some((built, words)); }
        // A split can change the constants in a frame. Reuse only the
        // choice of schedules and calculate every cost on the new graph.
        let key = format!("{label}:{order:?}:{}:{}:{}:{at}:{}:{}:{}", opt.small, opt.by_need, low.ops.len(),
            built.methods.len(), asked.byte_gas, asked.max_regress);
        let replay = schedules::get(&key).filter(|_| ordered);
        let replaying = replay.is_some();
        // Compare complete layouts after choosing the original copy.
        // Local savings can make a join or a later loop more expensive.
        if low.ops.len() >= 24 || low.loops.iter().any(|l| l.body.ops.len() >= 12 || l.body.ops.iter().any(|op| matches!(op, LOp::Hash(..)))) {
            for remat in [false, true] {
                let places = if opt.places == 0 && opt.by_need && low.loops.is_empty() { 17 } else { opt.places };
                let trial = codegen::Options { pressure: true, remat, shapes: false, places, ..*opt };
                let Ok(new) = codegen::worked(|| analysis.emit(&words.places, &trial, base)).0 else { continue };
                let how = if remat { "pressure and rematerialization" } else { "pressure" };
                let fixed = match low.loops.as_slice() {
                    [lp] if lp.body.loops.is_empty() => lp.count.and_then(|i| match low.ops[i as usize] {
                        LOp::Num(n) => u32::try_from(n).ok(),
                        _ => None,
                    }),
                    _ => None,
                };
                let (size, old_size) = (new.linked().len(), built.linked().len());
                // A deployable runtime takes precedence over an oversized
                // one even when their per-path costs are incomparable.
                let take = if opt.hot {
                    new.prefer(&built, opt)
                } else {
                    size <= old_size && ((size <= tarn::pack::CODE_LIMIT && old_size > tarn::pack::CODE_LIMIT)
                        || new.improves(&built)
                        || new.improves_ways(&built, &laid.whole, &Objective::gas(opt))
                        || fixed.is_some_and(|n| new.improves_fixed(&built, n)))
                };
                println!("  [{label}, {how}] {} B, modelled gas {}{}", new.linked().len(), new.gas, if take { ", kept" } else { "" });
                if take { built = new; }
            }
            // A router that missed its gas target is retried for size.
            // Once it fits, keep that schedule for the address rounds.
            if !replaying && asked.router && asked.small && built.linked().len() <= fit_limit(asked) {
                schedules::keep(key, Kept::default());
                if !built.foot_tests { words.omit_foot_tests(); }
                return Some((built, words));
            }
            if ordered && !replaying { each_method(&analysis, &words, &mut built, opt, base, label, Round::Own, &mut laid); }
        }
        if let Some(kept) = replay {
            let emit = |schedule: &Schedule| match schedule {
                Schedule::Original => Some(built.clone()),
                _ => schedule.options(opt, asked).and_then(|trial| codegen::worked(|| analysis.emit(&words.places, &trial, base)).0.ok()),
            }.filter(|new| new.under.is_empty());
            let mut new = emit(&kept.winner)?;
            // A call's allowance is relative to the winner for gas. A
            // change of constants can alter both layouts and the difference.
            if let Some(first) = &kept.gas {
                let first = emit(first)?;
                let objective = if opt.small { Objective::size(opt) } else { Objective::gas(asked) };
                if !new.improves_ways(&first, &first.whole, &objective) { return None; }
                charge(&mut new, first.methods);
            }
            // Two copies are compared as they were before the last round.
            if let Some(early) = &kept.early { new.early = Some(Box::new(emit(early)?)); }
            println!("  [{label}] replayed method schedules");
            schedules::keep(key, kept);
            if !new.foot_tests { words.omit_foot_tests(); }
            return Some((new, words));
        }
        // Then with the operands of a sum or an equality in either order.
        let dear = codegen::Options { max_regress: 0, ..*asked };
        let mut early = None;
        for round in [Round::Either, Round::Late].into_iter().filter(|_| ordered) {
            if round == Round::Late && !opt.small && asked.max_regress == 0 { early = Some((Box::new(built.clone()), laid.winner.clone())); }
            each_method(&analysis, &words, &mut built, opt, base, label, round, &mut laid);
            if asked.byte_gas > opt.byte_gas { each_method(&analysis, &words, &mut built, &dear, base, label, round, &mut laid); }
        }
        // This is the build for gas. What a call may pay is counted from it.
        let first = built.methods.clone();
        let gas = laid.winner.clone();
        if ordered && asked.max_regress > 0 {
            (laid.whole, laid.methods) = (built.whole.clone(), first.clone());
            for round in [Round::Either, Round::Late] { each_method(&analysis, &words, &mut built, asked, base, label, round, &mut laid); }
        }
        if ordered && opt.small { smallest(&analysis, &words, &mut built, opt, base, label, &mut laid); }
        let changed = gas != laid.winner;
        let (early, before) = early.unzip();
        schedules::keep(key, Kept { early: before.filter(|before| *before != laid.winner), winner: laid.winner, gas: changed.then_some(gas) });
        charge(&mut built, first);
        built.early = early;
        if !built.foot_tests { words.omit_foot_tests(); }
        Some((built, words))
    }
}

fn charge(built: &mut codegen::Structured, first: Vec<codegen::Method>) {
    for (m, first) in built.methods.iter_mut().zip(first) {
        m.paid = m.succeeding().zip(first.succeeding()).map(|(new, old)| new.saturating_sub(old)).max().unwrap_or(0);
    }
}

/// Which schedules `each_method` tries. A later round starts from what the one
/// before it kept, so no way that returns gets dearer than there.
#[derive(Clone, Copy, PartialEq)]
enum Round {
    /// Each form as it is.
    Own,
    /// With `EITHER`.
    Either,
    /// With `IDLE`, and with the constants below the forks.
    Late,
}

/// The layouts of an ordered frame whose arms all have one schedule, each
/// with its form, by the kind of dispatch they were laid out after and
/// whether operands may come in either order.
#[derive(Default)]
struct Laid {
    /// The frame and its arms before any of these: what a way that reverts
    /// may cost more is counted from there.
    whole: codegen::Method,
    methods: Vec<codegen::Method>,
    all: Vec<((bool, bool, bool, bool), Vec<(u8, codegen::Structured, Schedule)>)>,
    winner: Schedule,
    /// The dispatch of the mix that was kept last. Later ones have it too.
    kept: Option<(bool, bool, bool)>,
    /// What the project pays for a byte. What the last round keeps has to be
    /// worth its bytes at that price too.
    byte_gas: u128,
}

/// The most bytes of an arm that has every schedule, with a loop or without.
const SMALL_ARM: usize = 64;

/// No call takes two methods of an ordered frame: each has the schedule that
/// is cheapest for it of those by which none of its ways and turns gets
/// dearer. The dispatch is laid out with `pressure` and without: what it
/// leaves on the stack is where each method begins. A mix takes the place of
/// `built` where it improves on it.
#[allow(clippy::too_many_arguments)]
fn each_method(analysis: &codegen::Analysis, words: &tarn::words::Words, built: &mut codegen::Structured, opt: &codegen::Options, base: usize, label: &str, round: Round, laid: &mut Laid) {
    let _phase = Phase::start(format!("{label}, each method"));
    let low = analysis.low();
    let (either, late) = (round != Round::Own, round == Round::Late);
    let objective = Objective::gas(opt);
    let paid = objective.at(laid.byte_gas);
    let worth = |new: &codegen::Structured, built: &codegen::Structured| !late || new.total(&paid) < built.total(&paid);
    let calls: u64 = built.methods.iter().map(|m| m.expected(&objective).0).sum();
    let several = built.methods.iter().map(|m| m.returns.len()).sum::<usize>() > 1;
    let loops = low.ops.iter().any(|op| matches!(op, LOp::Effect(tarn::graph::Effect::Head, ..)));
    if !several {
        // One way in: the frame has one schedule as an arm would.
        let forms: Vec<u8> = match round {
            Round::Own => (0..codegen::LOOPING).collect(),
            Round::Either => (0..codegen::LOOPING).chain((0..codegen::LOOPING).map(|form| form + codegen::EITHER)).collect(),
            Round::Late => vec![codegen::EITHER + codegen::IDLE],
        };
        let trials: Vec<_> = forms.iter().map(|&form| codegen::Options { shapes: false, trim: either, ..codegen::form(opt, form) }).collect();
        for (form, new) in forms.into_iter().zip(analysis.uniform(&words.places, &trials, base)) {
            let Some(new) = new else { continue };
            if new.improves_ways(built, &laid.whole, &objective) && worth(&new, built) || built.whole.returns.is_empty() && new.improves(built) {
                laid.winner = Schedule::one(opt, form, either);
                *built = new;
            }
        }
        return;
    }
    if built.methods.len() > codegen::ARMS {
        println!("  [{label}] {} arms, of which only the first {} have a schedule of their own", built.methods.len(), codegen::ARMS);
    }
    // The widest schedule is for a loop. Of a large arm it takes longer than all
    // the others together, so one without a loop does without it.
    let widest: Vec<bool> = built.methods.iter().map(|m| !m.turns.is_empty() || m.size <= SMALL_ARM).collect();
    let constants = codegen::keeps_constants(low);
    let dispatches = [(true, false, false, "pressure"), (false, false, false, "plain"), (true, true, false, "bare pressure"), (false, true, false, "bare plain"), (true, false, true, "sunk pressure"), (false, false, true, "sunk plain")];
    let rounds = [false, true].into_iter().filter(|&idle| late || !idle).flat_map(|idle| dispatches.map(|dispatch| (idle, dispatch)))
        .filter(|&(idle, (_, _, sink, _))| idle || sink == late);
    for (idle, (pressure, bare, sink, dispatch)) in rounds {
        // Constants go below the forks after the dispatch that is best without,
        // and with every form: one arm that gets dearer there refuses them all.
        if sink && !(constants && laid.kept.is_none_or(|kept| kept.0 == pressure)) { continue; }
        if either && !sink && laid.kept.is_some_and(|kept| kept != (pressure, bare, sink)) { continue; }
        let trial = |arm_forms| codegen::Options { pressure, bare, sink, shapes: false, trim: either, arm_forms, ..*opt };
        // The form that is the dispatch's own is form 0.
        let own = if pressure { 5 } else { 1 };
        let forms: Vec<u8> = (0..if loops { codegen::FORMS as u8 } else { codegen::LOOPING }).filter(|&form| form != own)
            .flat_map(|form| [Some(form), loops.then_some(form + codegen::DROPS)]).flatten().collect();
        let of = |k: usize, form: u8| if form % codegen::DROPS == codegen::WIDEST && !widest.get(k).is_some_and(|&has| has) { 0 } else { form };
        let kind = (pressure, bare, sink, either);
        let known = laid.all.iter().position(|(known, _)| *known == kind).unwrap_or_else(|| {
            let more = forms.iter().map(|form| form + codegen::EITHER).chain([0, 6 - own].map(|form| form + codegen::EITHER + codegen::IDLE)).filter(|_| either);
            let forms: Vec<_> = forms.iter().copied().chain(more).collect();
            let trials: Vec<_> = forms.iter().map(|&form| trial(std::array::from_fn(|k| of(k, form)))).collect();
            let built = analysis.uniform(&words.places, &trials, base);
            laid.all.push((kind, forms.into_iter().zip(built).zip(&trials).filter_map(|((form, new), trial)| Some((form, new?, Schedule::arms(trial)))).collect()));
            laid.all.len() - 1
        });
        let all = &laid.all[known].1;
        // By price, and then by gas alone: the size of a method does
        // not say which of its reverts another has as well.
        let mut tried = Vec::new();
        for thrift in [true, false] {
            let mut mixed = [0u8; codegen::ARMS];
            for (k, form) in mixed.iter_mut().enumerate() {
                let (Some(kept), Some(first)) = (built.methods.get(k), laid.methods.get(k)) else { break };
                let fair = all.iter().filter(|(form, ..)| of(k, *form) == *form && (idle || form & codegen::IDLE == 0)).filter_map(|(form, new, _)| new.methods.get(k).filter(|m| m.allowed(kept, first, &objective)).map(|m| {
                    let gas = m.expected(&objective).1;
                    let price = objective.total(m.size, calls, gas);
                    (if thrift { price } else { gas }, price, *form)
                }));
                *form = fair.min().map_or(0, |(_, _, form)| form);
            }
            if tried.contains(&mixed) { continue; }
            tried.push(mixed);
            let Ok(new) = codegen::worked(|| analysis.emit(&words.places, &trial(mixed), base)).0 else { continue };
            let take = new.improves_ways(built, &laid.whole, &objective) && worth(&new, built);
            let said: String = mixed.iter().take(new.methods.len()).map(|form| format!(" {form}")).collect();
            println!("  [{label}, each method by its own schedule after a {dispatch} dispatch:{said}] {} B, modelled gas {}{}", new.linked().len(), new.gas, if take { ", kept" } else { "" });
            if take {
                new.notes.iter().for_each(|note| println!("  [{label}] {note}"));
                laid.winner = Schedule::arms(&trial(mixed));
                (*built, laid.kept) = (new, Some((pressure, bare, sink)));
            }
        }
    }
}

/// For `opt = "size"`: of the layouts that were tried, the one with the fewest
/// bytes once `outline` has shared what they repeat. The one that was cheapest
/// in gas is `built`, and bounds what a call may pay (`Objective::size`).
fn smallest(analysis: &codegen::Analysis, words: &tarn::words::Words, built: &mut codegen::Structured, opt: &codegen::Options, base: usize, label: &str, laid: &mut Laid) {
    let (first, objective) = (built.whole.clone(), Objective::size(opt));
    let forms = (0..codegen::LOOPING).flat_map(|form| [form, form + codegen::EITHER]);
    let alone = if laid.all.is_empty() {
        let trials: Vec<_> = forms.clone().map(|form| codegen::Options { shapes: false, trim: form >= codegen::EITHER, ..codegen::form(opt, form) }).collect();
        forms.zip(analysis.uniform(&words.places, &trials, base)).filter_map(|(form, new)|
            Some((form, new?, Schedule::one(opt, form, form >= codegen::EITHER)))).collect()
    } else { Vec::new() };
    let before = built.linked().len();
    for (_, new, schedule) in laid.all.drain(..).flat_map(|(_, all)| all).chain(alone) {
        if new.improves_ways(built, &first, &objective) {
            laid.winner = schedule;
            *built = new;
        }
    }
    println!("  [{label}, for size] {} B for {before} B before anything is shared", built.linked().len());
}

/// The search as given, with a stretch of no branch that fails in the
/// order as written tried in the order of what is needed.
fn by_need(opt: &codegen::Options) -> codegen::Options {
    codegen::Options { by_need: true, ..*opt }
}

/// A contract of several functions: a dispatcher on the selector, then each
/// function's code, entered with an empty stack. The plan gives the
/// dispatcher's steps and each function's own plan.
fn lean_contract(functions: Vec<(u32, Parsed)>, outdir: &str, name: &str, opt: &codegen::Options, share: Copies) {
    // PUSH0 CALLDATALOAD PUSH1 224 SHR; a test of 11 bytes for each function; PUSH0 PUSH0 REVERT.
    let mut code = vec![0x5f, 0x35, 0x60, 0xe0, 0x1c];
    let mut at = code.len() + 11 * functions.len() + 3;
    let mut bodies: Vec<u8> = Vec::new();
    let mut parts: Vec<(usize, codegen::Structured)> = Vec::new();
    let mut plan = vec!["DISPATCH 4".to_string()];
    // Each function's kernel of words and facts, after an `X <selector>` line.
    let (mut graphs, mut facts) = (String::new(), String::new());
    println!("{name}: {} functions", functions.len());
    for (selector, parsed) in functions {
        let kernel = Kernel::of(parsed, share);
        // The function starts after a JUMPDEST and the POP of the selector.
        let (built, lowered) = kernel.structured(opt, at + 2, &format!("{selector:08x}"));
        println!("  [{selector:08x}] {} B at offset {at}", built.code.len() + 2);
        // DUP1 PUSH4 selector EQ PUSH2 target JUMPI
        code.push(0x80);
        code.push(0x63);
        code.extend(selector.to_be_bytes());
        code.extend([0x14, 0x61, (at >> 8) as u8, at as u8, 0x57]);
        plan.push(format!("FUNCTION {selector} 4 2"));
        plan.extend(built.plan.iter().cloned());
        graphs += &format!("X {selector:08x}\n{}", lowered.graph);
        facts += &format!("X {selector:08x}\n{}", lowered.facts);
        bodies.extend([0x5b, 0x50]);
        bodies.extend(&built.code);
        let start = at + 2;
        at += 2 + built.code.len();
        parts.push((start, built));
    }
    code.extend([0x5f, 0x5f, 0xfd]);
    plan.push("NONE 2".into());
    code.extend(bodies);
    let parts: Vec<(usize, &codegen::Structured)> = parts.iter().map(|(start, built)| (*start, built)).collect();
    let code = codegen::link(code, &parts);
    println!("  bytecode {} B", code.len());
    write(format!("{outdir}/{name}.hex"), to_hex(&code));
    write(format!("{outdir}/{name}.plan"), plan.join("\n") + "\n");
    write(format!("{outdir}/{name}.ir"), graphs);
    write(format!("{outdir}/{name}.facts"), facts);
}

/// The builds of field arithmetic in a straight line from one copy: flat,
/// and, where `looped`, with its repeated part as a loop if it has one. Each
/// passes the Rust check against the source as read.
fn straight(kernel: &Kernel, how: &str, shared: &Shared, name: &str, opt: &codegen::Options, looped: bool) -> Vec<Build> {
    let (source, g, outputs) = (&kernel.source, &shared.graph, &shared.outputs);
    // A turn of the loop build may take several of the repetitions found.
    let shapes = lower::graph_shapes(g);
    let found = period::find(&shapes).and_then(|p| match opt.period {
        1 => Some(p),
        k => period::check(&shapes, p.start, k * p.len, p.reps / k).map(|carried| period::Period { start: p.start, len: k * p.len, reps: p.reps / k, carried }),
    });
    let mut wanted = vec![("flat", None, name.to_string())];
    if let Some(p) = found.as_ref().filter(|_| looped) {
        wanted.push(("loop", Some(p), format!("{name}-loop")));
    }
    let mut builds = Vec::new();
    for (tag, looped, file) in wanted {
        // Additions only: the Lean semantics has no SHL.
        let low = lower::lower(g, outputs, looped, false);
        let period = looped.and_then(|p| low.period(p));
        if looped.is_some() && period.is_none() {
            println!("  [loop, {how}] iterations lowered differently; skipped");
            continue;
        }
        let tell = |what: &str| println!("  [{tag}, {how}] {what}");
        let price = |emitted: &codegen::Emitted| cost(emitted.gas, emitted.code.len(), opt);
        let better = |new: &codegen::Emitted, old: &codegen::Emitted| price(new) < price(old) && new.gas <= old.gas;
        let emitted = match codegen::wider(opt, |opt| codegen::emit(&low, period.as_ref(), opt), better, tell) {
            Ok(emitted) => codegen::compete(emitted, &low, period.as_ref(), opt),
            Err(why) => {
                println!("  [{tag}, {how}] not emitted: {why}");
                continue;
            }
        };
        println!("  [{tag}, {how}] {} (model {})", op_counts(&low.ops), low.cost);
        println!("  [{tag}, {how}] bytecode {} B, modelled gas {}", emitted.code.len(), emitted.gas);
        let lifted = checked("lift", lift::lift(&emitted.code, source.graph.modulus));
        checked("check", lift::check(&lifted, &source.graph, &source.outputs));
        let made = checked("witness", lift::witness(&lifted, &source.graph));
        println!("  [{tag}, {how}] check PASS, {} steps, witness of {} nodes", lifted.steps, made.len());
        // An instruction that ran makes the operation of its source node:
        // the reduced copy if it is a MOD, the operation itself if not.
        let lowered = kernel.words(shared, &low).expect("a kernel in a straight line has no body");
        let mut of: std::collections::HashMap<(u32, bool), u32> = std::collections::HashMap::new();
        for (i, op) in low.ops.iter().enumerate() {
            of.entry((low.origin[i], matches!(op, LOp::Mod(_)))).or_insert(lowered.node[i]);
        }
        let wit: Vec<String> = lifted
            .trace
            .iter()
            .zip(&made)
            .map(|(&ran, &made)| of[&(shared.to[made as usize], matches!(lifted.nodes[ran as usize], lift::WNode::Mod(_)))].to_string())
            .collect();
        let model = format!("gas {}\n", emitted.gas);
        builds.push(Build { tag, file, code: emitted.code, gas: emitted.gas, words: lowered.graph, facts: lowered.facts, low: lowered.low, guide: ("wit", wit.join(" ") + "\n"), model });
    }
    builds
}

/// The flat build of a second graph of the kernel's function, with a
/// certificate that its words are the source's, where one is found: the
/// cheapest over the copies of that graph. The graph is a hint and no more:
/// the Rust check compares the code with it, and the certificate, which
/// Lean checks, is about the kernel as read. Why there is none is reported.
fn hinted(kernel: &Kernel, path: &str, name: &str, opt: &codegen::Options, share: Copies) -> Option<Build> {
    let source = &kernel.source;
    let other = Kernel::of(given_graph(path), share);
    if !other.source.graph.plain() || !other.source.requires.is_empty() || other.source.graph.modulus != source.graph.modulus {
        println!("  [hint] not used: it is not field arithmetic in a straight line over the kernel's modulus");
        return None;
    }
    let mut best: Option<Build> = None;
    for Copy { how, shared, .. } in &other.copies {
        let how = format!("hint, {how}");
        for mut build in straight(&other, &how, shared, name, opt, false) {
            let begun = Instant::now();
            match hint::certify(&source.graph, &source.outputs, &build.words) {
                Ok((facts, tally)) => {
                    println!("  [{how}] certificate: {tally}, {:.1} s", begun.elapsed().as_secs_f64());
                    build.facts = facts;
                    if best.as_ref().is_none_or(|kept| cost(build.gas, build.code.len(), opt) < cost(kept.gas, kept.code.len(), opt)) {
                        best = Some(build);
                    }
                }
                Err(why) => println!("  [{how}] not used: {why}"),
            }
        }
    }
    best
}

/// Bytecode for the Lean checker, straight-line and looped, each with what
/// the checker needs: the kernel of words the code was laid out from, the
/// fact each of its nodes stands for in the source, and the witness: per
/// arithmetic instruction, in execution order, the node of that kernel it
/// makes. False, with nothing written, where a build for gas (`gas`) asked for
/// the layouts for size and they are over the limit too.
fn lean(path: &str, outdir: &str, name: &str, opt: &codegen::Options, share: Copies, placed: Option<&str>, first: &str, forms: &[(String, String)], hint: Option<&str>, gas: Option<&[codegen::Method]>) -> bool {
    let text = read(path);
    let functions = parse_contract(&text);
    let pair_return = text.lines().any(|l| l == "PAIR_RETURN");
    let opt = &codegen::Options {
        dynamic_return: pair_return || text.lines().any(|l| l == "DYNAMIC_RETURN"),
        pair_return,
        raw_return: text.lines().find_map(|l| l.strip_prefix("RAW_RETURN ")).map(|n| n.parse().expect("a number of bytes")),
        ..*opt
    };
    make_dir(outdir);
    ask_room(outdir, name);
    let sidecar = format!("{outdir}/{name}.rewrite");
    // A later build with no rewrite must not pick up an old certificate.
    remove(&sidecar);
    let single = functions.is_empty() && placed.is_none() && forms.is_empty() && hint.is_none();
    let share = Copies { simplify: share.simplify && single, ..share };
    if !functions.is_empty() {
        lean_contract(functions, outdir, name, opt, share);
        return true;
    }
    // Two forms of one kernel: with its functions called, and with each
    // written in place where it is called. Both are laid out, and the
    // cheaper is kept by the measure of every other choice here: gas over
    // the calls expected plus 200 a byte. `<name>.form` says which.
    if !forms.is_empty() {
        let mut best: Option<(u128, String, codegen::Structured, tarn::words::Words)> = None;
        for (label, graph) in std::iter::once((first.to_string(), path.to_string())).chain(forms.iter().cloned()) {
            println!("{name}: as {label}");
            // A form other than the kernel as written has a limit on the
            // work of its search: past it, it is no candidate.
            let limited = codegen::Options { limit: if label == first { opt.limit } else { opt.limit.min(FORM_WORK) }, ..*opt };
            match Kernel::of(given_graph(&graph), share).laid_out(&limited, 0, &label) {
                // Nor is one whose code no contract may hold (EIP-170),
                // where it is not the kernel as written.
                Some((built, _)) if label != first && built.linked().len() > tarn::pack::CODE_LIMIT => {
                    println!("  [forms] {label}: {} B, past the {} a contract may hold", built.linked().len(), tarn::pack::CODE_LIMIT);
                }
                Some((built, lowered)) => {
                    let price = cost(built.gas_at, built.linked().len(), opt);
                    println!("  [forms] {label}: {} B, modelled gas {} with one turn of each loop and {} with {} expected, cost {price}", built.linked().len(), built.gas, built.gas_at, opt.turns);
                    if best.as_ref().is_none_or(|kept| price < kept.0) {
                        best = Some((price, label, built, lowered));
                    }
                }
                None => println!("  [forms] {label}: not laid out"),
            }
        }
        let Some((_, label, built, lowered)) = best else {
            refuse_layout("schedule", format!("{name}: no form of the kernel could be laid out"))
        };
        println!("  [forms] kept: {label}, over {} calls of {} turns", opt.runs, opt.turns);
        write(format!("{outdir}/{name}.form"), format!("{label}\n"));
        write(format!("{outdir}/{name}.gas"), built.model());
        write(format!("{outdir}/{name}.hex"), to_hex(&built.linked()));
        write_low(outdir, name, &lowered.low);
        write(format!("{outdir}/{name}.ir"), lowered.graph);
        write(format!("{outdir}/{name}.facts"), lowered.facts);
        write(format!("{outdir}/{name}.plan"), built.plan.join("\n") + "\n");
        return true;
    }
    if let Some(placed) = placed {
        let price = |built: &Option<(codegen::Structured, tarn::words::Words)>| built.as_ref().map(|(built, _)| cost(built.gas, built.linked().len(), opt));
        println!("{name}: with its functions called");
        codegen::order_untried();
        let mut called = Kernel::of(given_graph(path), share).laid_out(opt, 0, "called");
        println!("{name}: with its functions in place");
        let mut flat = Kernel::of(given_graph(placed), share).laid_out(opt, 0, "in place");
        if called.is_none() && flat.is_none() && codegen::order_untried() {
            println!("{name}: neither form laid out: again, with each operation where it is first needed");
            called = Kernel::of(given_graph(path), share).laid_out(&by_need(opt), 0, "called");
            flat = Kernel::of(given_graph(placed), share).laid_out(&by_need(opt), 0, "in place");
        }
        let tell = |built: &Option<(codegen::Structured, tarn::words::Words)>| match built {
            Some((built, _)) => format!("{} B, modelled gas {}, cost {}", built.linked().len(), built.gas, cost(built.gas, built.linked().len(), opt)),
            None => "not laid out".to_string(),
        };
        println!("  [forms] called: {}", tell(&called));
        println!("  [forms] in place: {}", tell(&flat));
        let keep_called = match (price(&called), price(&flat)) {
            (Some(called), Some(flat)) => called < flat,
            (Some(_), None) => true,
            (None, Some(_)) => false,
            (None, None) => {
                refuse_layout("schedule", format!("{name}: neither form of the kernel could be laid out"))
            }
        };
        println!("  [forms] kept: {}, over {} calls", if keep_called { "called" } else { "in place" }, opt.runs);
        write(format!("{outdir}/{name}.form"), if keep_called { "called\n" } else { "placed\n" });
        let Some((built, lowered)) = (if keep_called { called } else { return lean(placed, outdir, name, opt, share, None, first, &[], None, None) }) else { unreachable!() };
        write(format!("{outdir}/{name}.gas"), built.model());
        write(format!("{outdir}/{name}.hex"), to_hex(&built.linked()));
        write_low(outdir, name, &lowered.low);
        write(format!("{outdir}/{name}.ir"), lowered.graph);
        write(format!("{outdir}/{name}.facts"), lowered.facts);
        write(format!("{outdir}/{name}.plan"), built.plan.join("\n") + "\n");
        return true;
    }
    let mut source = given_graph(path);
    let ordered = source.graph.nodes.iter().any(|n| matches!(n, tarn::graph::FNode::Effect(..)));
    let mut scalar = None;
    let mut unrolled = None;
    if share.simplify && source.graph.loops.len() == 1 && source.graph.has_arrays() {
        let mut flat = given_graph(path);
        if let Some((n, proof)) = tarn::simplify::unroll_fixed(&mut flat, opt.cascade && opt.hot) {
            unrolled = Some((flat, n, proof));
        }
    }
    let mut alternative = None;
    if share.products > 0 && share.simplify && tarn::simplify::eligible(&source) {
        let proof = tarn::simplify::products(&mut source, share.products == 2);
        if !proof.is_empty() { write(&sidecar, proof); }
    } else if share.simplify && share.factor {
        let proof = tarn::simplify::factor(&mut source);
        if !proof.is_empty() { write(&sidecar, proof); }
    } else if share.simplify && tarn::simplify::eligible(&source) {
        let arrays = tarn::graph::has_payloads(&source.requires, &source.bodies) || source.graph.needs_regions(&source.bodies);
        let mut candidate = given_graph(path);
        let expand = if opt.objects { tarn::simplify::expand_selected } else { tarn::simplify::expand };
        let mut witness = expand(&mut candidate, share.expand, &opt.hot_bodies, share.budget).unwrap_or_default();
        if !witness.is_empty() { unrolled = None; }
        let expanded = !witness.is_empty();
        witness += &tarn::simplify::rewrite_inner(&mut candidate, false, false, tarn::simplify::Algebra {
            reduce: expanded || share.algebra.reduce, ..loop_algebra(&source, share.algebra)
        });
        if arrays && !opt.objects && !expanded && std::iter::once(&source.graph).chain(source.bodies.iter().map(|b| &b.graph))
            .any(|g| g.nodes.iter().any(|n| matches!(n, tarn::graph::FNode::ANew(..)))) {
            let mut other = given_graph(path);
            let proof = tarn::simplify::rewrite_inner(&mut other, true, false, share.algebra);
            if proof != witness { scalar = Some((other, proof)); }
        }
        if !witness.is_empty() {
            if arrays || expanded {
                source = candidate;
                write(&sidecar, witness);
            } else {
                alternative = Some((candidate, witness));
            }
        }
    }
    // A functional array loop can be a valid straight-line kernel even
    // when its back edge has no fixed region assignment. The kernel still
    // checks the complete outcome of the original loop in this case.
    let mut kernel = match Kernel::try_of(source, share) {
        Ok(k) => k,
        Err(why) => {
            let retry = || {
                if !share.simplify { return None; }
                let mut copy = given_graph(path);
                if !copy.graph.has_arrays() || copy.graph.loops.is_empty() || !tarn::simplify::eligible(&copy) {
                    return None;
                }
                let proof = tarn::simplify::rewrite_inner(&mut copy, false, true, share.algebra);
                Kernel::try_of(copy, share).inspect_err(|e| eprintln!("detached layout: {}", said(e))).ok().map(|k| (k, proof))
            };
            if let Some((k, proof)) = retry() {
                write(&sidecar, proof);
                scalar = None;
                k
            } else if let Some((flat, _, proof)) = unrolled.take() {
                let other = Kernel::of(flat, share);
                write(&sidecar, proof);
                scalar = None;
                other
            } else {
                refuse_layout("regions", not_laid(&why, &sidecar))
            }
        }
    };
    println!("{name}: {} nodes, {} in the copy that is lowered", kernel.source.graph.nodes.len(), kernel.copies[0].shared.graph.nodes.len());
    // With `--places`, a kernel in a straight line is laid out as one that
    // is more, its values sent to memory past that many on the stack: to
    // measure that layout where the other builds. No Rust check then.
    let straight_line = !opt.dynamic_return && opt.raw_return.is_none() && !opt.counted_return && kernel.source.graph.plain() && kernel.source.requires.is_empty() && opt.places == 0;
    // A hint for a kernel that is more is a hint for one of its functions.
    if let (false, Some(path)) = (straight_line, hint) {
        kernel.hint(path);
    }

    // A kernel with more than field arithmetic in a straight line: the code
    // comes with a plan of its pieces, which carries the witness. The Rust
    // check knows field arithmetic only and follows no branch on an input.
    let mut builds: Vec<Build> = Vec::new();
    if !straight_line {
        kernel.scout = (opt.scout > 0).then(|| scout::Scout::new(path, outdir, name, share));
        // Recover repeated loop helpers on the canonical schedule. When
        // this succeeds, the remaining search over independent schedules
        // would discard the common calling convention and price the copies
        // as inline code again. A failed trial leaves the full search open.
        let mut helpers = None;
        let trial = if ordered && opt.unify && !opt.small && opt.max_regress == 0
            && opt.fit > 0 && opt.region.is_none() && kernel.source.graph.nodes.iter()
                .filter(|n| matches!(n, tarn::graph::FNode::Effect(tarn::graph::Effect::Head, ..))).nth(1).is_some() {
            kernel.try_structured(&codegen::Options { fast: true, ..*opt }, 0, "loops")
                .and_then(|(mut built, words)| {
                    let before = built.linked().len();
                    if before > fit_limit(opt) || !built.under.is_empty() { return None; }
                    let done = built.factor_loops(&Objective::gas(opt))?;
                    helpers = Some((before, done));
                    Some((built, words))
                })
        } else { None };
        let (mut built, mut lowered) = trial.unwrap_or_else(|| kernel.structured(opt, 0, "structured"));
        let opt = &codegen::Options { scout: 0, ..*opt };
        let compare = !opt.fast && helpers.is_none();
        if let Some((candidate, proof)) = scalar.filter(|_| compare) {
            // Keep the array proof protocol even if all slots disappeared.
            let trial = codegen::Options { array_base: 32, ..*opt };
            if let Ok(other) = Kernel::try_of(candidate, share) {
                if let Some((new, words)) = other.try_structured(&trial, 0, "forwarded") {
                    if new.prefer(&built, opt) {
                        (built, lowered) = (new, words);
                        write(&sidecar, proof);
                    }
                }
            }
        }
        if let Some((flat, n, proof)) = unrolled.filter(|_| compare) {
            let trial = codegen::Options { array_base: 32, ..*opt };
            if let Ok(other) = Kernel::try_of(flat, share) {
                if let Some((new, words)) = other.try_structured(&trial, 0, "unrolled") {
                    // The relocation routine has a loop and a zero-length
                    // branch of its own, so improves_fixed cannot charge it
                    // as one fixed trip. Compare the straight expansion
                    // against just one turn of the dynamic layout.
                    let removes_copy = kernel.copies[0].shared.bodies.iter().any(|b|
                        b.graph.nodes.iter().any(|op| matches!(op, tarn::graph::FNode::Reserve(..))))
                        && new.loops_at.is_empty() && new.linked().len() <= built.linked().len()
                        && new.gas < built.gas;
                    // With an exact trip count there is no reason to use
                    // the hot mode's estimated number of turns. Charge
                    // deployment for every byte of the linked candidate.
                    let spend = !opt.objects && opt.cascade && opt.hot && built.loops_at.len() == 1
                        && new.loops_at.is_empty() && new.trace.is_empty() && built.trace.is_empty()
                        && new.linked().len() <= pack::CODE_LIMIT
                        && cost(new.gas, new.linked().len(), opt)
                            < cost(built.gas + u64::from(n - 1) * u64::from(built.loops_at[0].1),
                                built.linked().len(), opt);
                    if spend || removes_copy || new.improves_fixed(&built, n) {
                        (built, lowered) = (new, words);
                        write(&sidecar, proof);
                    }
                }
            }
        }
        // Pre-sharing may increase stack pressure. Keep a word rewrite
        // only where the actual layout wins with no dearer path.
        if let Some((candidate, witness)) = alternative.filter(|_| compare) {
            let other = Kernel::of(candidate, share);
            if let Some((new, words)) = other.try_structured(opt, 0, "simplified") {
                if better(&new, &built, opt, ordered) {
                    (built, lowered) = (new, words);
                    write(&sidecar, witness);
                }
            }
        }
        // Layouts are compared as they are: the copies that are left are of
        // the best one.
        let again = |opt: codegen::Options, gas: Option<&[codegen::Method]>| lean(path, outdir, name, &opt, share, placed, first, forms, hint, gas);
        let before = helpers.as_ref().map_or_else(|| built.linked().len(), |(bytes, _)| *bytes);
        let mut limit = fit_limit(opt);
        let over = opt.over || ordered && limit > 0 && before > limit;
        let fitted = if let Some((_, done)) = helpers { Ok(Fitted::Shared(done)) }
            else if ordered { share_code(&mut built, opt, None) }
            else { Ok(Fitted::AsItIs) };
        let mut outlined = match fitted {
            Ok(Fitted::AsItIs) => None,
            Ok(Fitted::Shared(done)) => Some(done),
            // A tentative layout cannot decide that a code needs splitting.
            // Leave it oversized so the caller can run the full search.
            Ok(Fitted::TooLarge(least)) if opt.fast => {
                if codegen::counting() { println!("  [probe] {} B at the least in the first layout", least.bytes); }
                None
            }
            // Layouts for size are the last resort: every method pays for one.
            Ok(Fitted::TooLarge(least)) if !opt.small => {
                println!("  [fit] {} B with all shared, over the limit of {limit} B: again from the layouts for size", least.bytes);
                let rewrite = std::path::Path::new(&sidecar).exists().then(|| read(&sidecar));
                codegen::forget();
                if again(codegen::Options { small: true, over, ..*opt }, Some(&built.methods)) { return true; }
                // No search knows the limit, so one without it would only
                // give this layout again.
                match rewrite { Some(text) => write(&sidecar, text), None => remove(&sidecar) }
                limit = 0;
                match share_code(&mut built, &codegen::Options { fit: 0, ..*opt }, None) {
                    Ok(Fitted::Shared(done)) => Some(done),
                    Ok(_) => None,
                    Err(why) => unshared(why),
                }
            }
            Ok(Fitted::TooLarge(least)) => {
                println!("  [fit] {} B at the least, over the limit of {limit} B: this is the build for gas", least.bytes);
                too_large_note(&built, before, &least).iter().for_each(|line| println!("  [fit] {line}"));
                // A build for gas asked for this one and still has its layout.
                return gas.is_none() && again(codegen::Options { small: false, fit: 0, over, ..*opt }, None);
            }
            Err(why) => unshared(why),
        };
        for id in opt.weights.iter().map(|w| w.0).filter(|id| ordered && !built.methods.iter().any(|m| m.selector == Some(*id))) {
            println!("  [weights] no method is asked for by 0x{id:08x}");
        }
        if let Some(done) = &outlined {
            println!("  {}", outline_note(done));
            fit_note(&built, done, before, limit, gas, opt.small).iter().for_each(|line| println!("  [fit] {line}"));
        }
        if opt.marked {
            let sites = built.leave_room(outlined.as_ref().map_or("", |done| &done.sites)).unwrap_or_else(|why| fail(format!("a bug in tarn: {why}")));
            if let Some(done) = &mut outlined { done.sites = sites; }
        }
        if ordered {
            let paid = outlined.as_ref().map_or(&[][..], |done| &done.paid);
            write(format!("{outdir}/{name}.price"), Price::of(&built, paid, over, gas.unwrap_or(&built.methods)).text() + &for_split(outlined.is_some(), &built.methods));
        }
        write_sites(outdir, name, outlined.as_ref());
        if !built.external_rom.is_empty() {
            write(format!("{outdir}/{name}.rom.hex"), to_hex(&built.external_rom));
        }
        let code = built.linked();
        if share.save_cost && (!built.calls.is_empty() || built.code.len() < code.len()) {
            let reloc = serde_json::to_vec(&(built.code.len(), &built.jumps, &built.calls, &built.refs)).unwrap();
            write(format!("{outdir}/{name}.reloc"), reloc);
        }
        if built.objects {
            // Object archives have no executable .hex, even temporarily.
            write(format!("{outdir}/{name}.obj"), code);
            write_low(outdir, name, &lowered.low);
            for (ext, text) in [("ir", lowered.graph), ("facts", lowered.facts),
                    ("plan", built.plan.join("\n") + "\n"), ("gas", built.model())] {
                write(format!("{outdir}/{name}.{ext}"), text);
            }
            return true;
        }
        if opt.hot && !opt.allow_oversize && code.len() > tarn::pack::CODE_LIMIT {
            refuse_layout("EIP-170", format!("hot layout exceeds EIP-170 ({} bytes)", code.len()))
        }
        if share.save_cost {
            write(format!("{outdir}/{name}.cost"), built.hot_cost(opt).1.to_string());
        }
        if ordered {
            write_code(outdir, name, &code, opt);
        }
        builds.push(Build { tag: "structured", file: name.to_string(), code, gas: built.gas, words: lowered.graph, facts: lowered.facts, low: lowered.low, guide: ("plan", built.plan.join("\n") + "\n"), model: built.model() });
    } else {
        for Copy { how, shared, .. } in &kernel.copies {
            for build in straight(&kernel, how, shared, name, opt, true) {
                match builds.iter_mut().find(|kept| kept.file == build.file) {
                    Some(kept) if cost(build.gas, build.code.len(), opt) < cost(kept.gas, kept.code.len(), opt) => *kept = build,
                    Some(_) => {}
                    None => builds.push(build),
                }
            }
        }
        // The same function computed another way, if a graph of it is given.
        if let Some(build) = hint.and_then(|path| hinted(&kernel, path, name, opt, share)) {
            let price = |build: &Build| cost(build.gas, build.code.len(), opt);
            let kept = builds.iter_mut().find(|kept| kept.file == build.file);
            let told = |kept: &Build| format!("{} B and gas {} as the hint computes, cost {}, for {} B and gas {}, cost {}", build.code.len(), build.gas, price(&build), kept.code.len(), kept.gas, price(kept));
            match kept {
                Some(kept) if price(&build) < price(kept) => {
                    println!("  [hint] kept: {}", told(kept));
                    *kept = build;
                }
                Some(kept) => println!("  [hint] not kept: {}", told(kept)),
                None => builds.push(build),
            }
        }
    }
    for build in builds {
        println!("  [{}] kept: {} B, modelled gas {}", build.tag, build.code.len(), build.gas);
        write(format!("{outdir}/{}.hex", build.file), to_hex(&build.code));
        write_low(outdir, &build.file, &build.low);
        write(format!("{outdir}/{}.ir", build.file), build.words);
        write(format!("{outdir}/{}.facts", build.file), build.facts);
        write(format!("{outdir}/{}.{}", build.file, build.guide.0), build.guide.1);
        write(format!("{outdir}/{}.gas", build.file), build.model);
    }
    true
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
    let lifted = checked("lift", lift::lift_fragment(&emitted.code, &inputs, g.modulus));
    checked("check", lift::check(&lifted, &g, &outputs));
    println!("{name}: fragment {} B, modelled gas {}, check PASS ({} steps)", emitted.code.len(), emitted.gas, lifted.steps);
    make_dir(outdir);
    write(format!("{outdir}/{name}.frag.hex"), to_hex(&emitted.code));
    write(format!("{outdir}/{name}.yul"), yul::wrapper(name, &inputs, outputs.len(), &to_hex(&emitted.code)));
}

fn mutants(path: &str, hexfile: &str, count: usize, outdir: &str) {
    let Parsed { graph: g, outputs, .. } = read_total(path);
    let code = read_hex(hexfile);
    if code.is_empty() {
        refuse(format!("{hexfile} holds no code"));
    }
    make_dir(outdir);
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
        match lift::lift(&mutant, g.modulus) {
            Err(_) => unliftable += 1,
            Ok(lifted) => match lift::check(&lifted, &g, &outputs) {
                Err(_) => rejected += 1,
                Ok(()) => {
                    accepted += 1;
                    write(format!("{outdir}/mutant-{i}.hex"), to_hex(&mutant));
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
    make_dir(outdir);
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
        if sites.is_empty() {
            refuse(format!("{path} has no {} to break", if wrong_operand { "product of two values" } else { "modular addition" }));
        }
        let at = sites[rng.next() as usize % sites.len()];
        low.ops[at] = match low.ops[at] {
            LOp::AddMod(a, b) => LOp::Add(a, b),
            LOp::MulMod(a, _) => LOp::MulMod(a, a),
            other => other,
        };
        let Ok(emitted) = codegen::emit(&low, None, &opt) else { continue };
        let verdict = lift::lift(&emitted.code, g.modulus).and_then(|lifted| lift::check(&lifted, &g, &outputs));
        match verdict {
            Err(_) => rejected += 1,
            Ok(()) => {
                accepted += 1;
                write(format!("{outdir}/injected-{i}.hex"), to_hex(&emitted.code));
            }
        }
    }
    println!("{count} injected bugs, {rejected} rejected, {accepted} accepted (written to {outdir})");
}

fn inline(ir: &str, prefix: &str, fragment: &str, out: &str) {
    let inlined = or_refuse(yul::inline(&read(ir), prefix, read(fragment).trim()));
    write(out, &inlined.source);
    println!("{}: {} in, {} out, body replaced", inlined.function, inlined.inputs, inlined.outputs);
}

fn compile_yul(input: &str, out: &str) {
    let solc = or_refuse(std::env::var("SOLC").map_err(|_| "set SOLC to the solc binary"));
    let code = or_refuse(yul::compile(&solc, &read(input)));
    write(out, &code);
    println!("{out}: {} B", code.len() / 2);
}

/// Which copies of a kernel are lowered.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Copies {
    save_cost: bool,
    factor: bool,
    products: u32,
    satellites: bool,
    specialize: bool,
    expand: u32,
    budget: usize,
    forward: bool,
    algebra: tarn::simplify::Algebra,
    word_bounds: bool,
    stride_bounds: bool,
    hot: bool,
    stops: bool,
    simplify: bool,
    share: bool,
    fold: bool,
}

/// What follows `name` among the arguments, if it is there.
fn flag<'a>(args: &'a [String], name: &str) -> Option<&'a str> {
    args.iter().position(|a| a == name).and_then(|i| args.get(i + 1)).map(String::as_str)
}

/// The files a Solidity project takes of a code, or the reason there are none.
fn pack_code(hexfile: &str, signatures: &str, name: &str, outdir: &str, hash: &str, address: &str, rest: &[String]) {
    let refuse = |why: String| -> ! {
        eprintln!("{name} is not packed: {why}");
        std::process::exit(1)
    };
    let code = read_hex(hexfile);
    let kernel = std::path::Path::new(hexfile).with_extension("ir");
    let kernel = std::fs::read_to_string(&kernel).unwrap_or_else(|_| refuse(format!("no kernel of words beside the code, {}", kernel.display())));
    let init = pack::init_code(&code).unwrap_or_else(|why| refuse(why));
    let functions = pack::matched(signatures, &kernel).unwrap_or_else(|why| refuse(why));
    let known = pack::Known { address, hash, theorem: flag(rest, "--theorem"), statements: flag(rest, "--statements") };
    let interface = pack::interface(name, &functions, &code, &known).unwrap_or_else(|why| refuse(why));
    let files = [
        (format!("src/I{name}.sol"), interface),
        (format!("test/{name}.t.sol"), pack::forge_test(name, &functions)),
        (format!("script/Deploy{name}.s.sol"), pack::forge_script(name)),
        (format!("tarn/{name}.hex"), format!("0x{}\n", to_hex(&code))),
        (format!("tarn/{name}.init.hex"), format!("0x{}\n", to_hex(&init))),
    ];
    let (fork, ..) = pack::needs(&code);
    let selectors: Vec<&str> = functions.iter().filter_map(|f| f.selector.as_deref()).collect();
    let answers = if selectors.is_empty() { String::new() } else { format!(", answers under {}", selectors.join(" and ")) };
    println!("{name}: {} bytes, an init code of {}, needs {fork}{answers}", code.len(), init.len());
    for (file, text) in files {
        let path = std::path::Path::new(outdir).join(file);
        write(&path, text);
        println!("  {}", path.display());
    }
}

/// The Lean module with the bytes of an ordered frame, for its witness.
fn write_code(outdir: &str, name: &str, code: &[u8], opt: &codegen::Options) {
    if code.len() + opt.image > opt.witness_limit {
        remove(&format!("{outdir}/{name}.lean"));
        return;
    }
    write(format!("{outdir}/{name}.lean"), format!("import Tarn.Tx.Flow\nnamespace Verified\n\
        @[irreducible] def code : _root_.List _root_.Nat := _root_.Tarn.bytesOf {} 0x{}\n\
        end Verified\n", code.len(), to_hex(code)));
}

/// The bytes that the code itself may have, or 0 for no limit.
fn fit_limit(opt: &codegen::Options) -> usize {
    if opt.fit > 0 { opt.fit.saturating_sub(opt.image).max(1) } else { 0 }
}

/// Share what a finished ordered frame repeats, as far as the goal asks for it,
/// with the `region` that it enters.
fn share_code(built: &mut codegen::Structured, opt: &codegen::Options, region: Option<codegen::Entered>) -> Result<Fitted, codegen::Unshared> {
    if opt.small && opt.fit == 0 {
        built.outline(&Objective::size(opt), region).map(|done| done.map_or(Fitted::AsItIs, Fitted::Shared))
    } else {
        let others = match opt { _ if !opt.unify => Unify::Never, _ if opt.small => Unify::Last, _ => Unify::Cheaper };
        built.fit(&Objective::gas(opt), fit_limit(opt), others, region)
    }
}

fn outline_note(done: &codegen::Outlined) -> String {
    let of_them = if done.unified > 0 { format!(", {} of them for copies laid out in different ways", done.unified) } else { String::new() };
    format!("[outline] {} bodies{of_them} for {} calls, at most {} gas each", done.bodies, done.calls, done.gas)
}

/// `<name>.sites` beside a code that shares parts, for the checker, and
/// `<name>.unified` where `unify.rs` made one of them: TxExport.lean builds
/// again without those if the checker does not follow the code.
fn write_sites(outdir: &str, name: &str, done: Option<&codegen::Outlined>) {
    let file = |ext: &str| format!("{outdir}/{name}.{ext}");
    match done {
        Some(done) => write(file("sites"), &done.sites),
        None => remove(&file("sites")),
    }
    match done.map_or(0, |done| done.unified) {
        0 => remove(&file("unified")),
        n => write(file("unified"), format!("{n}\n")),
    }
}

/// End a build with a region, which the one without can stand in for, or end
/// with a bug: code that was just laid out has to read back.
fn unshared(why: codegen::Unshared) -> ! {
    match why {
        codegen::Unshared::Region(why) => refuse_layout("region", why.into()),
        codegen::Unshared::Broken(why) => fail(format!("a bug in tarn: the code does not read back where it is shared: {why}")),
    }
}

/// `<name>.price` beside the code of an ordered frame: what a build of it from
/// another graph is compared with. The ways of two graphs cannot be paired, so
/// a method counts by the way that returns and costs the most, which is the
/// same calls in both.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Price {
    bytes: usize,
    /// It was over its limit before any code was shared.
    over: bool,
    /// For each method where a call returns: the selector, what the dearest
    /// such call costs, and what it costs in the build for gas.
    calls: Vec<(Option<u32>, u32, u32)>,
}

impl Price {
    /// `gas` has the methods of the build for gas.
    fn of(built: &codegen::Structured, paid: &[codegen::Paid], over: bool, gas: &[codegen::Method]) -> Self {
        let calls = built.methods.iter().enumerate().filter_map(|(k, m)| {
            let shared = paid.get(k).map_or(0, |paid| paid.gas);
            let now = m.succeeding().max()? + shared;
            Some((m.selector, now, gas.get(k).and_then(|m| m.succeeding().max()).unwrap_or(now)))
        }).collect();
        Price { bytes: built.linked().len(), over, calls }
    }

    fn text(&self) -> String {
        let calls: String = self.calls.iter().map(|(id, now, gas)| format!("call {} {now} {gas}\n", id.map_or("-".into(), |id| format!("0x{id:08x}")))).collect();
        format!("bytes {}\nover {}\n{calls}", self.bytes, u8::from(self.over))
    }

    fn read(text: &str) -> Option<Self> {
        let of = |key: &str| text.lines().find_map(|line| line.strip_prefix(key));
        let call = |line: &str| {
            let mut words = line.split(' ');
            let id = match words.next()? { "-" => None, id => Some(u32::from_str_radix(id.strip_prefix("0x")?, 16).ok()?) };
            Some((id, words.next()?.parse().ok()?, words.next()?.parse().ok()?))
        };
        let calls = text.lines().filter_map(|line| line.strip_prefix("call ")).map(call).collect::<Option<_>>()?;
        Some(Price { bytes: of("bytes ")?.parse().ok()?, over: of("over ")? == "1", calls })
    }

    fn total(&self, objective: &Objective) -> u128 {
        let calls = self.calls.iter().map(|call| objective.weight(call.0)).sum::<u64>().max(1);
        objective.total(self.bytes, calls, self.calls.iter().map(|&(id, now, _)| u128::from(objective.weight(id)) * u128::from(now)).sum())
    }

    /// Whether this is taken in place of `old`: one that fits before one that
    /// does not, and then the cheaper.
    fn beats(&self, old: &Self, objective: &Objective, limit: usize) -> bool {
        let fits = |price: &Self| limit == 0 || price.bytes <= limit;
        if fits(self) == fits(old) { self.total(objective) < old.total(objective) } else { fits(self) }
    }
}

/// What a split asks of a layout, after its price in the same file: whether any
/// code is shared, for whatever reason, and the bytes of each method before.
fn for_split(shared: bool, methods: &[codegen::Method]) -> String {
    let sizes: String = methods.iter().filter_map(|m| m.selector.map(|id| format!("size {id} {}\n", m.size))).collect();
    format!("shared {}\n{sizes}", u8::from(shared))
}

/// The build of an ordered frame that enters a region (`Enter`), and of the
/// region from a graph of its own, by the same options as the build that
/// `beside` is the price of. Each has a kernel of words and facts, and one code
/// has both. Its files are there only if it is better by the same objective.
fn lean_region(path: &str, region: &str, outdir: &str, name: &str, opt: &codegen::Options, share: Copies, beside: &str) {
    make_dir(outdir);
    ask_room(outdir, name);
    let old = Price::read(&read(beside)).unwrap_or_else(|| refuse(&format!("{beside} is no price of a build")));
    let below = format!("{name}.region");
    let file = |name: &str, ext: &str| format!("{outdir}/{name}.{ext}");
    for (name, ext) in ["hex", "sites", "unified", "gas", "plan", "lean"].map(|ext| (name, ext)).into_iter()
        .chain([name, &below].into_iter().flat_map(|name| ["low", "ir", "facts", "rewrite"].map(|ext| (name, ext)))) {
        remove(&file(name, ext));
    }
    let lay = |path: &str, name: &str, opt: &codegen::Options| {
        let source = given_graph(path);
        let args = source.graph.nodes.iter().filter(|n| matches!(n, tarn::graph::FNode::Effect(tarn::graph::Effect::Param(_), ..))).count();
        // The words as the source has them, and rewritten.
        let mut other = given_graph(path);
        let proof = if share.simplify && tarn::simplify::eligible(&source) {
            tarn::simplify::rewrite_inner(&mut other, false, false, loop_algebra(&source, share.algebra))
        } else { String::new() };
        let kernel = Kernel::of(source, share);
        println!("{name}: {} nodes, {} in the copy that is lowered", kernel.source.graph.nodes.len(), kernel.copies[0].shared.graph.nodes.len());
        let (mut built, mut lowered) = kernel.structured(opt, 0, name);
        let mut rewrite = None;
        if !proof.is_empty() {
            if let Some((new, words)) = Kernel::of(other, share).try_structured(opt, 0, "simplified") {
                if better(&new, &built, opt, true) { (built, lowered, rewrite) = (new, words, Some(proof)); }
            }
        }
        (built, lowered, rewrite, args)
    };
    let limit = fit_limit(opt);
    let build = |opt: &codegen::Options| {
        let (shared, words, proof, args) = lay(region, &below, opt);
        let callee = shared.callee(args).unwrap_or_else(|why| unshared(why));
        let (mut built, lowered, rewrite, _) = lay(path, name, &codegen::Options { region: Some(callee), ..*opt });
        println!("  [region] {} B with {args} arguments, entered by {} B, at most {} gas and {} words", shared.code.len(), built.code.len(), callee.gas, callee.peak);
        let done = share_code(&mut built, opt, Some((&shared, callee))).unwrap_or_else(|why| unshared(why));
        (built, done, [(name, lowered, rewrite), (below.as_str(), words, proof)])
    };
    let mut found = build(opt);
    if let (false, Fitted::TooLarge(least)) = (opt.small, &found.1) {
        println!("  [region] {} B with all shared, over the limit of {limit} B: again from the layouts for size", least.bytes);
        codegen::forget();
        found = build(&codegen::Options { small: true, ..*opt });
    }
    let (built, done, parts) = found;
    let done = match done {
        Fitted::Shared(done) => done,
        Fitted::TooLarge(least) => return println!("  [region] not kept: {} B at the least, with {} bodies for {} calls, over the limit of {limit} B", least.bytes, least.bodies, least.calls),
        Fitted::AsItIs => unshared(codegen::Unshared::Region("a region that nothing enters")),
    };
    let new = Price::of(&built, &done.paid, true, &[]);
    let kept = new.beats(&old, &if limit == 0 { Objective::size(opt) } else { Objective::gas(opt) }, limit);
    println!("  [region] {}: {} B, {} B without it", if kept { "kept" } else { "not kept" }, new.bytes, old.bytes);
    if !kept { return; }
    println!("  {}", outline_note(&done));
    if limit > 0 { region_note(&new, &old, limit).iter().for_each(|line| println!("  [fit] {line}")); }
    let code = built.linked();
    write_sites(outdir, name, Some(&done));
    write(file(name, "hex"), to_hex(&code));
    write(file(name, "gas"), built.model());
    write(file(name, "plan"), built.plan.join("\n") + "\n");
    write_code(outdir, name, &code, opt);
    for (name, words, proof) in parts {
        write_low(outdir, name, &words.low);
        write(file(name, "ir"), words.graph);
        write(file(name, "facts"), words.facts);
        if let Some(proof) = proof { write(file(name, "rewrite"), proof); }
    }
}

/// What of a code that is over its limit with everything shared takes the
/// bytes: each method before any is shared, and what is shared.
fn too_large_note(built: &codegen::Structured, before: usize, least: &codegen::Least) -> Vec<String> {
    let name = |id: Option<u32>| id.map_or("without a selector".into(), |id| format!("0x{id:08x}"));
    let mut lines = vec![format!("{before} B before any code is shared, in the layouts for size. Of each method:")];
    let mut methods: Vec<_> = built.methods.iter().collect();
    methods.sort_by_key(|m| std::cmp::Reverse(m.size));
    lines.extend(methods.iter().map(|m| format!("  {}: {} B", name(m.selector), m.size)));
    lines.push(format!("{} bodies for {} calls take {} B less", least.bodies, least.calls, before.saturating_sub(least.bytes)));
    lines
}

/// `fit_note` of a build with a region, whose ways are not those of the build
/// for gas: the dearest call that returns of each method beside it.
fn region_note(new: &Price, old: &Price, limit: usize) -> Vec<String> {
    let mut lines = vec![format!("{} B, under the limit of {limit} B. What the dearest call that returns pays over the build for gas:", new.bytes)];
    lines.extend(new.calls.iter().filter_map(|(id, now, _)| {
        let gas = old.calls.iter().find(|call| call.0 == *id)?.2;
        let name = id.map_or("without a selector".into(), |id| format!("0x{id:08x}"));
        Some(format!("  {name}: {} gas", i64::from(*now) - i64::from(gas)))
    }));
    lines
}

/// Ordered loop heads are graph effects. The same algebra certificate
/// covers their word operations in a monolith and in an outlined region.
fn loop_algebra(source: &Parsed, mut algebra: tarn::simplify::Algebra) -> tarn::simplify::Algebra {
    use tarn::graph::{Effect, FNode};
    if source.graph.nodes.iter().any(|n| matches!(n, FNode::Effect(Effect::Head, ..))) {
        algebra.lazy_mod = true;
    }
    algebra
}

/// `--share 0` lowers the source as it is written: for measuring what
/// sharing equal nodes and folding constants gains. `--fold 0` leaves out
/// the copy with numbers added to a word at once.
fn sharing(args: &[String]) -> Copies {
    let off = |name: &str| args.chunks_exact(2).any(|pair| pair[0] == name && pair[1] == "0");
    let on = |name: &str| flag(args, name).is_some_and(|x| x != "0");
    // A bundle trial must keep the scratch argument of remote word
    // frames even when the selected loop has been expanded away.
    let expanding_bundle = on("--objects") && on("--expand");
    Copies {
        save_cost: false,
        factor: on("--factor"),
        products: flag(args, "--products").and_then(|x| x.parse().ok()).unwrap_or(0),
        satellites: on("--objects"),
        specialize: !expanding_bundle && on("--deep-hot"),
        expand: flag(args, "--expand").and_then(|x| x.parse().ok()).unwrap_or(0),
        budget: flag(args, "--budget").and_then(|x| x.parse().ok()).unwrap_or(pack::CODE_LIMIT),
        forward: on("--forward"),
        algebra: tarn::simplify::Algebra { objects: on("--objects"), lanes: on("--lanes"), lazy_mod: on("--lazy-mod"), reduce: on("--reduce-words") },
        word_bounds: on("--word-bounds"),
        stride_bounds: on("--stride-bounds"),
        hot: !expanding_bundle && (on("--hot") || args.chunks_exact(2).any(|pair| pair[0]=="--hot-frame")),
        simplify: !off("--simplify"),
        stops: !off("--stop-only"),
        share: !off("--share"),
        fold: !off("--fold"),
    }
}

/// The graph of the same kernel with its functions written in place.
fn placed(args: &[String]) -> Option<&str> {
    args.chunks_exact(2).find(|pair| pair[0] == "--placed").map(|pair| pair[1].as_str())
}

/// The other forms of the kernel: each a label and a graph.
fn forms(args: &[String]) -> Result<Vec<(String, String)>, String> {
    let given = args.chunks_exact(2).filter(|pair| pair[0] == "--form");
    given.map(|pair| {
        let (label, graph) = pair[1].split_once('=').ok_or_else(|| format!("--form expects <label>=<graph>, not {:?}", pair[1]))?;
        Ok((label.to_string(), graph.to_string()))
    }).collect()
}

/// A second graph of the kernel's function, computed another way.
fn hint_graph(args: &[String]) -> Option<&str> {
    args.chunks_exact(2).find(|pair| pair[0] == "--hint").map(|pair| pair[1].as_str())
}

/// The label of the graph given first, among the forms.
fn first_form(args: &[String]) -> &str {
    args.chunks_exact(2).find(|pair| pair[0] == "--as").map_or("called", |pair| pair[1].as_str())
}

/// The weights of the methods, each `<selector>=<number>`.
fn weights(args: &[String]) -> Result<Vec<(u32, u32)>, String> {
    let given = args.chunks_exact(2).filter(|pair| pair[0] == "--weight");
    let weights: Vec<(u32, u32)> = given.map(|pair| {
        let parsed = pair[1].split_once('=').and_then(|(id, n)| Some((u32::from_str_radix(id.strip_prefix("0x")?, 16).ok()?, n.parse().ok()?)));
        parsed.ok_or_else(|| format!("--weight expects 0x<selector>=<number>, not {:?}", pair[1]))
    }).collect::<Result<_, _>>()?;
    match weights.iter().enumerate().find(|(k, w)| weights[..*k].iter().any(|o| o.0 == w.0)) {
        Some((_, twice)) => Err(format!("two weights for 0x{:08x}", twice.0)),
        None => Ok(weights),
    }
}

/// The options of a layout, each a name and a value.
fn options(args: &[String]) -> Result<codegen::Options, String> {
    let mut opt = codegen::Options::default();
    let pairs = args.chunks_exact(2);
    if let [last] = pairs.remainder() {
        return Err(format!("{last} is without a value: options come as --name value"));
    }
    for pair in pairs.filter(|pair| !["--placed", "--form", "--as", "--hint", "--weight", "--region", "--beside"].contains(&pair[0].as_str())) {
        let value = pair[1].parse::<usize>();
        if !pair[0].starts_with("--") {
            return Err(format!("expected an option, got {:?}", pair[0]));
        }
        let value = value.map_err(|_| format!("{} expects a nonnegative integer, not {:?}", pair[0], pair[1]))?;
        match pair[0].as_str() {
            "--record" | "--replay" | "--products" | "--factor" | "--share" | "--fold" | "--stop-only" | "--simplify" | "--stride-bounds" | "--word-bounds" | "--lanes" | "--lazy-mod" | "--reduce-words" | "--forward" | "--expand" | "--budget" | "--most-layouts" | "--most-sums" => {}
            "--beam" => opt.beam = value,
            "--moves" => opt.max_moves = value,
            // A depth that is asked for is the only one tried.
            "--swap" => (opt.max_swap, opt.wide) = (value, false),
            // In millions of layouts.
            "--again" => opt.again = 1_000_000 * value as u64,
            "--lookahead" => opt.lookahead = value,
            "--slack" => opt.slack = value,
            "--runs" => opt.runs = value as u64,
            "--byte-gas" => opt.byte_gas = value as u64,
            "--small" => opt.small = value != 0,
            "--fit" => opt.fit = value,
            "--router" => opt.router = value != 0,
            "--fast" => opt.fast = value != 0,
            "--scout" => opt.scout = value,
            "--witness-limit" => opt.witness_limit = value,
            "--unify" => opt.unify = value != 0,
            "--marked" => opt.marked = value != 0,
            "--max-regress" => opt.max_regress = u32::try_from(value).map_err(|_| format!("--max-regress is too large: {value}"))?,
            "--hot" => opt.hot = value != 0,
            "--fuse-count" => opt.fuse_count = value != 0,
            "--table-only" => opt.table_only = value != 0,
            "--frame-order" => opt.frame_order = value as usize,
            "--cascade" => opt.cascade = value != 0,
            "--pin" => opt.pin = value != 0,
            "--align-turns" => opt.align_turns = value != 0,
            "--deep-operands" => opt.deep_operands = value != 0,
            "--bounded-joins" => opt.bounded_joins = value != 0,
            "--static-entries" => opt.static_entries = value != 0,
            "--read-schedule" => opt.read_schedule = value != 0,
            "--entry-cost" => opt.entry_cost = value != 0,
            "--keep-spills" => opt.keep_spills = value != 0,
            "--immediate-offsets" => opt.immediate_offsets = value != 0,
            "--deep-hot" => opt.deep_hot = value != 0,
            "--hot-frame" => {
                if let Some(slot) = opt.hot_frames.iter_mut().find(|id| id.is_none()) {
                    *slot = Some(value);
                }
            }
            "--hot-body" => {
                if let Some(slot) = opt.hot_bodies.iter_mut().find(|id| **id == usize::MAX) {
                    *slot = value;
                }
            }
            "--literal-turns" => opt.literal_turns = value != 0,
            "--spill" => opt.spill = value,
            "--image" => opt.image = value,
            "--zero-offset" => opt.zero_offset = Some(match value {
                0xffff => 0xffff,
                0xffffff => 0xffffff,
                _ => return Err("expected a two or three byte zero fill offset".into()),
            }),
            "--counted-return" => opt.counted_return = value != 0,
            "--places" => opt.places = value,
            "--under" => opt.under = value != 0,
            "--turn-jumps" => opt.turn_jumps = value != 0,
            "--reach" => opt.reach = value,
            "--shapes" => opt.shapes = value != 0,
            "--external-rom" => opt.external_rom = value != 0,
            "--objects" => opt.objects = value != 0,
            "--allow-oversize" => opt.allow_oversize = value != 0,
            "--land" => opt.land = value != 0,
            "--fall-cheap" => opt.fall_cheap = value != 0,
            "--turns" => opt.turns = value as u64,
            "--period" => opt.period = value.max(1),
            other => return Err(format!("unknown option {other}")),
        }
    }
    if opt.hot && flag(args, "--turns").is_none() { opt.turns = 8; }
    // One command has one list, and `Options` is copied everywhere.
    opt.weights = weights(args)?.leak();
    Ok(opt)
}

/// The arguments that every low-level command needs, by the name of each.
fn needs(command: &str) -> &'static [&'static str] {
    match command {
        "cascade-plan" => &["plan", "hex file", "budget"],
        "frame-plan" => &["graph", "frame names", "budget"],
        "lean" | "evm" | "fragment" => &["graph", "output directory", "name"],
        "mutants" => &["graph", "hex file", "count", "output directory"],
        "inject" => &["graph", "count", "output directory"],
        "inline" => &["ir", "prefix", "fragment", "output file"],
        "yul" => &["input file", "output file"],
        "pack" => &["hex file", "signatures", "name", "output directory", "hash", "address"],
        _ => &[],
    }
}

fn main() {
    let mut args: Vec<String> = std::env::args().collect();
    if args.iter().any(|s| s == "--verify-ir") {
        args.retain(|s| s != "--verify-ir");
        // Inherited by every layout candidate, before any workers start.
        std::env::set_var("TARN_VERIFY_IR", "1");
    }
    let command = args.get(1).map_or("", String::as_str);
    let expected = needs(command);
    if args.len() < 2 + expected.len() && !expected.is_empty() {
        let list: String = expected.iter().map(|name| format!(" <{name}>")).collect();
        refuse(format!("expected tarn {command}{list}"));
    }
    let count = |i: usize| or_refuse(args[i].parse::<usize>().map_err(|_| format!("expected a number, got {:?}", args[i])));
    let options = |args: &[String]| or_refuse(options(args));
    match args.get(1).map(String::as_str) {
        Some("init" | "check" | "build" | "test" | "audit" | "deploy" | "doctor" | "ethlib" | "--help" | "-h"
            // Removed. The project driver says what took their place.
            | "verify" | "inspect" | "export" | "ship" | "profile") => project::run(&args[1..]),
        Some("__candidate") if args.len() >= 4 => {
            report_broken();
            if tarn::verify_ir::faulted("killed") {
                let _ = std::process::Command::new("kill").args(["-9", &std::process::id().to_string()]).status();
            }
            // One started by hand may leave them out.
            let most = |name| flag(&args[4..], name).map_or(u64::MAX, |n| or_refuse(n.parse().map_err(|_| format!("{name} expects a number, got {n:?}"))));
            effort::limit(Effort { layouts: most("--most-layouts"), sums: most("--most-sums") }, |done| {
                refuse_layout(EFFORT, format!("{PAST_LIMIT} {} stack layouts and {} sums of bounds", done.layouts, done.sums))
            });
            lean(&args[2], &args[3], "code", &codegen::Options { project: true, ..options(&args[4..]) }, Copies { save_cost: true, ..sharing(&args[4..]) }, None, "called", &[], None, None);
            // A file, since a layout from the cache has no log.
            write(format!("{}/{WORK_FILE}", args[3]), effort::done().to_string());
        }
        // TxExport.lean asks with the selectors of a table, after `--`.
        Some("__ask") => {
            let at = args.iter().position(|arg| arg == "--").unwrap_or_else(|| refuse("expected selectors after --"));
            let selectors: Vec<u32> = or_refuse(args[at + 1..].iter().map(|s| s.parse()).collect::<Result<_, _>>().map_err(|e| format!("a selector: {e}")));
            println!("{}", project::order(&selectors, &options(&args[2..at])).map_or("source".into(), |ask| ask.to_string()));
        }
        // Asked by TxSplit.lean for the facets of the next layout: a line each.
        // `__refill` is for a router that fits. It has the methods that left in
        // place of their number, and the bytes left in place of its size.
        Some(asked @ ("__split" | "__refill")) => {
            let at = args.iter().position(|arg| arg == "--").unwrap_or_else(|| refuse("expected methods after --"));
            let methods: Vec<_> = or_refuse(args[at + 1..].iter().map(|said| project::facets::method(said)).collect::<Result<_, _>>());
            let opt = options(&args[6..at]);
            let by = codegen::Objective::gas(&opt);
            let weight = |id| by.weight(Some(id));
            let (whole, size, limit) = (count(2), count(4), count(5));
            let facets = if asked == "__refill" {
                let gone: Vec<u32> = or_refuse(args[3].split(',').map(|s| s.parse()).collect::<Result<_, _>>().map_err(|e| format!("a selector: {e}")));
                project::facets::refill(&methods, weight, whole, &gone, size, limit)
            } else {
                or_refuse(project::facets::plan(&methods, weight, whole, project::facets::Tried { gone: count(3), size }, limit))
            };
            for takes in facets {
                println!("{}", takes.iter().map(u32::to_string).collect::<Vec<_>>().join(" "));
            }
        }
        // Asked by TxSplit.lean for the order of the table of a router or a facet.
        Some("__route") => {
            let at = args.iter().position(|arg| arg == "--").unwrap_or_else(|| refuse("expected methods after --"));
            let opt = options(&args[3..at]);
            let by = codegen::Objective::gas(&opt);
            let methods: Vec<_> = or_refuse(args[at + 1..].iter().map(|said| project::Shared::read(said, |id| by.weight(Some(id)))).collect::<Result<_, _>>());
            println!("{}", project::route(&methods, args[2] == "true", &opt));
        }
        // Where the proxy deploys a code, and the hash that the account has then.
        Some("__create2") => {
            let code = read_hex(&args[2]);
            println!("{} 0x{}", evmrun::create2_address(evmrun::PROXY, &[0; 32], &or_refuse(pack::init_code(&code))), evmrun::to_hex(&evmrun::keccak(&code)));
        }
        Some("cascade-plan") => {
            let plan = read(&args[2]);
            let size = read_hex(&args[3]).len();
            let chosen = or_refuse(frame_plan::cascade(&plan, size, count(4).min(pack::CODE_LIMIT)));
            println!("{}", chosen.iter().map(usize::to_string).collect::<Vec<_>>().join(" "));
        }
        Some("frame-plan") => {
            let opt = options(&args[5..]);
            if !opt.hot {
                refuse("frame-plan requires --hot 1");
            }
            let frames = read(&args[3]);
            println!("{}", frame_plan::plan(&given_graph(&args[2]), &frames.split_whitespace().collect::<Vec<_>>(), count(4).min(pack::CODE_LIMIT), opt.turns));
        }
        Some("lean") => {
            let phase = Phase::start("Rust layout");
            if phase.is_some() { codegen::start_counting(); }
            or_refuse(codegen::slots::join());
            let flags = &args[5..];
            let schedule = format!("{}/{}.schedule", args[3], args[4]);
            let replay = flag(flags, "--replay") == Some("1");
            if replay || flag(flags, "--record") == Some("1") { schedules::begin(&schedule, replay); }
            let asked = options(flags);
            if let (true, Some(region)) = (asked.scout > 0, flag(flags, "--region")) {
                return scout::region(&args[2], region, &args[3], &args[4], &asked, sharing(flags));
            }
            if let Some(region) = flag(flags, "--region") {
                let beside = flag(flags, "--beside").unwrap_or_else(|| refuse("--region needs --beside, the price of the build without it"));
                lean_region(&args[2], region, &args[3], &args[4], &options(flags), sharing(flags), beside);
            } else {
                lean(&args[2], &args[3], &args[4], &options(flags), sharing(flags), placed(flags),
                    first_form(flags), &or_refuse(forms(flags)), hint_graph(flags), None);
            }
            schedules::finish(&schedule);
            codegen::slowest_arms(5).iter().for_each(|line| println!("  [probe] {line}"));
            if let Some((calls, distinct)) = codegen::search_counts() {
                println!("  [probe] search_moves={calls} distinct={distinct}");
            }
        }
        Some("evm") => evm(&args[2], &args[3], &args[4], &options(&args[5..])),
        Some("fragment") => fragment(&args[2], &args[3], &args[4], &options(&args[5..])),
        Some("mutants") => mutants(&args[2], &args[3], count(4), &args[5]),
        Some("inject") => inject(&args[2], count(3), &args[4]),
        Some("inline") => inline(&args[2], &args[3], &args[4], &args[5]),
        Some("yul") => compile_yul(&args[2], &args[3]),
        Some("opcodes") => print!("{}", pack::opcodes()),
        Some("pack") => pack_code(&args[2], &args[3], &args[4], &args[5], &args[6], &args[7], &args[8..]),
        other => {
            match other {
                Some(name) => eprintln!("tarn: unknown command {name:?}"),
                None => eprintln!("tarn: no command"),
            }
            eprintln!("Run 'tarn --help' for usage.");
            std::process::exit(2);
        }
    }
}

#[test]
fn stop_only_is_on_unless_explicitly_disabled() {
    assert!(sharing(&[]).stops);
    assert!(sharing(&["--stop-only".into(), "1".into()]).stops);
    assert!(!sharing(&["--share".into(), "1".into(), "--stop-only".into(), "0".into()]).stops);
}

#[test]
fn ordered_heads_enable_the_lazy_mod_trial() {
    let word = parse("W 0\nO 0\n");
    let head = parse("U 0\neffect Carry - 0\neffect Head 1 1\nO 2\n");
    let algebra = sharing(&[]).algebra;
    assert!(!loop_algebra(&word, algebra).lazy_mod);
    assert!(loop_algebra(&head, algebra).lazy_mod);
}

#[test]
fn rewrites_are_on_unless_disabled() {
    assert!(sharing(&[]).simplify);
    assert!(!sharing(&["--simplify".into(), "0".into()]).simplify);
    let requested = sharing(&["--stop-only".into(), "0".into(), "--simplify".into(), "1".into()]);
    assert!(requested.simplify && !requested.stops);
}

#[test]
fn a_frame_is_searched_twice_only_where_first_use_moves_a_word() {
    // Arrange: x * x, read on both sides of a fork, stands before it. Then
    // the same once on each side, which is what the first use makes of it.
    let named = "W 4\nwmul 0 0\nU 1\nZ 0\neffect SStore - 2 1\neffect Return 4 1\neffect SStore - 0 1\neffect Return 6 1\neffect Select - 3 5 7\nO 8\n";
    let written = "W 4\nZ 0\nU 1\nwmul 0 0\neffect SStore - 2 3\neffect Return 4 3\nwmul 0 0\neffect SStore - 0 6\neffect Return 7 6\neffect Select - 1 5 8\nO 9\n";

    // Act
    let searched = [named, written].map(|text| Kernel::try_of(tarn::graph::parse(text), sharing(&[])).unwrap().copies.iter().any(|copy| copy.order == Order::FirstUse));

    // Assert
    assert_eq!(searched, [true, false]);
}

#[test]
fn a_loop_has_its_steady_words_in_its_turns_as_a_second_choice() {
    // Arrange: a loop of x turns that stores by x * x, which what follows
    // returns with, and by x * 3, or by x * 3 alone.
    let text = |turn: u32| {
        format!("W 4\nU 3\nwmul 0 0\nwmul 0 1\nU 0\neffect Carry - 4\nU 1\nwadd 5 6\neffect Head 5 5\nS 5 0\n\
            effect SStore 8 {turn} 3\neffect Carry 10 7\neffect Next 11 11\neffect Return 8 2\neffect Select 8 9 12 13\nO\n")
    };

    // Act
    let orders = [2, 3].map(|turn| {
        let kernel = Kernel::try_of(tarn::graph::parse(&text(turn)), sharing(&[])).unwrap();
        [Order::FirstUse, Order::InTurns].map(|order| kernel.copies.iter().any(|copy| copy.order == order))
    });

    // Assert: with nothing to put before the loop there is no choice.
    assert_eq!(orders, [[true, true], [true, false]]);
}

#[test]
fn a_required_loop_with_discarded_results_still_executes() {
    let src = tarn::graph::parse("B\nWV 0\nQ 0:01\nN 0\nW 4\nW 36\nWL 0 0 0 1\nO 0\nQ ran:2\n");
    let k = Kernel::try_of(src, sharing(&[])).unwrap();
    let (built, _) = k.try_structured(&codegen::Options { shapes: false, ..Default::default() }, 0, "test").unwrap();
    assert!(built.plan.iter().any(|s| s.starts_with("LOOP ")));
    assert!(built.code.contains(&0xfd));
}

#[test]
fn discarded_validation_precedes_a_failing_array_loop() {
    let src = tarn::graph::parse(
        "B\nWV 0\nQ 0:01\nN 0\nB\nWV 0\nAV 0\nU 0\naset 1 2 0\nQ 0:02\nAN 3\nN 0\n\
         W 4\nW 36\nU 2\nWL 0 2 0 0\nU 0\nanew 2 4\nXL 1 2 a 0 1 | 5\naget 6 4\nO 7\nQ ran:3 ran:6\n"
    );
    let k = Kernel::try_of(src, sharing(&[])).unwrap();
    let (built, _) = k.try_structured(&codegen::Options { shapes: false, ..Default::default() }, 0, "test").unwrap();
    let loops: Vec<_> = built.plan.iter().filter_map(|s| s.strip_prefix("LOOP ")).collect();
    assert_eq!(loops.iter().map(|s| s.split_whitespace().next().unwrap()).collect::<Vec<_>>(), ["0", "1"]);
}

#[test]
fn counted_return_checks_capacity_before_scaling() {
    let src = tarn::graph::parse("W 4\nW 36\nW 68\nO 0 1 2\n");
    let k = Kernel::try_of(src, sharing(&[])).unwrap();
    let opts = codegen::Options { counted_return: true, shapes: false, ..Default::default() };
    let (built, _) = k.try_structured(&opts, 0, "test").unwrap();
    assert!(built.plan.iter().any(|s| s.starts_with("COUNTED_RETURN ")));
    assert!(built.linked().ends_with(&[0x5f,0x51,0x80,0x60,3,0x90,0x10,0x02,0x60,5,0x1b,0x60,32,0xf3]));
}

#[test]
fn raw_return_takes_the_first_bytes_of_its_words() {
    let of = |graph: &str, bytes| {
        let k = Kernel::try_of(tarn::graph::parse(graph), sharing(&[])).unwrap();
        let opts = codegen::Options { raw_return: Some(bytes), shapes: false, ..Default::default() };
        k.try_structured(&opts, 0, "test")
    };
    let build = |bytes| of("W 4\nW 36\nO 0 1\n", bytes);
    let input: Vec<u8> = (0..68).collect();
    for bytes in [33, 40, 63, 64] {
        let (built, _) = build(bytes).unwrap();
        assert!(built.plan.iter().any(|s| s.starts_with("END_RAW ") && s.contains(&format!(" {bytes} :"))));
        let out = evmrun::World::new(&built.linked()).call(&input);
        assert_eq!((out.error, out.output.as_slice()), (None, &input[4..][..bytes as usize]));
    }
    // No words and no bytes: PUSH0 PUSH0 RETURN.
    let (none, _) = of("W 4\nO \n", 0).unwrap();
    let out = evmrun::World::new(&none.linked()).call(&input);
    assert!(none.linked().ends_with(&[0x5f, 0x5f, 0xf3]));
    assert_eq!((out.error, out.output), (None, vec![]));
    // One word is too few for the first, and two are too many for the others.
    assert!(build(65).is_none() && build(32).is_none() && build(0).is_none());
}

#[test]
fn dynamic_return_copies_only_live_bytes() {
    let graph = tarn::graph::parse("W 4\nW 36\nW 68\nW 100\nW 132\nO 0 1 2 3 4\n");
    let k = Kernel::try_of(graph, sharing(&[])).unwrap();
    let opts = codegen::Options { dynamic_return: true, shapes: false, ..Default::default() };
    let (built, _) = k.try_structured(&opts, 0, "test").unwrap();
    assert!(built.plan.iter().any(|s| s.starts_with("END_DYNAMIC ")));
    let world = evmrun::World::new(&built.linked());
    for h in 0..=3usize {
        for n in [0, 1, 5, 31, 32, 33, 64, 65, 513] {
            let mut input = vec![0; 4];
            for v in [h, 164, n, 32, n] {
                input.extend(ruint::aliases::U256::from(v).to_be_bytes::<32>());
            }
            input.extend((0..n).map(|i| i as u8));
            input.extend([0xff; 32]);
            let mut expected = input[100..100 + if h <= 2 { 32*h } else { 0 }].to_vec();
            expected.extend_from_slice(&input[164..164+n]);
            expected.resize(expected.len().next_multiple_of(32), 0);
            let out = world.call(&input);
            assert!(out.error.is_none());
            assert_eq!(out.output, expected, "head={h} bytes={n}");
        }
    }
}

#[test]
fn a_build_that_fits_comes_before_a_cheaper_one() {
    let price = |bytes, gas| Price { bytes, over: true, calls: vec![(Some(1), gas, 10), (None, 7, 7)] };
    let by = |weights| Objective::gas(&codegen::Options { runs: 1, byte_gas: 1, weights, ..codegen::Options::default() });
    let (plain, hot, size) = (by(&[]), by(&[(1, 1000)]), Objective::size(&codegen::Options::default()));

    let (small, quick) = (price(90, 40), price(110, 20));

    // 20 bytes for each of two calls against 20 gas in one of them.
    assert!(small.beats(&quick, &plain, 0) && !quick.beats(&small, &plain, 0));
    assert!(quick.beats(&price(90, 61), &plain, 0));
    // For size gas is between two of as many bytes.
    assert!(small.beats(&price(91, 1), &size, 0) && !price(91, 1).beats(&small, &size, 0));
    assert!(price(90, 39).beats(&small, &size, 0) && !small.beats(&small, &size, 0));
    // One over the limit loses to one that is not, whatever they cost.
    let dear = price(90, 1_000_000);
    assert!(quick.beats(&dear, &hot, 0) && dear.beats(&quick, &hot, 100) && quick.beats(&dear, &hot, 80));
    assert_eq!(Price::read(&small.text()), Some(small.clone()));
    assert_eq!(Price::read("bytes 7\nover 1\ncall 0x01 x 3\n"), None);
}

#[test]
fn weights_are_read_by_selector() {
    let parsed = |args: &[&str]| options(&args.iter().map(|arg| arg.to_string()).collect::<Vec<_>>()).map(|opt| (opt.weights.to_vec(), opt.max_regress, opt.fit));

    assert_eq!(parsed(&[]), Ok((vec![], 0, 0)));
    assert_eq!(parsed(&["--weight", "0xa9059cbb=90", "--max-regress", "5", "--fit", "24576", "--weight", "0x1=0"]), Ok((vec![(0xa9059cbb, 90), (1, 0)], 5, 24576)));
    for wrong in ["a9059cbb=1", "0xa9059cbb", "0xa9059cbb=-1", "0xa9059cbb01=1", "0xa9059cbb="] {
        assert!(parsed(&["--weight", wrong]).unwrap_err().contains("--weight expects"), "{wrong}");
    }
    assert!(parsed(&["--weight", "0x1=1", "--weight", "0x00000001=2"]).unwrap_err().contains("two weights for 0x00000001"));
}
