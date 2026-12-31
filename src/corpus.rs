//! The scout beside the full search, on the graphs that the builds of the
//! stateful projects left. `make check-scout` runs it after them.
//!
//! Check both gas and size probes against the tighter gas margin. Splitting
//! adds calls to facets and changes the theorem even when the split succeeds.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{atomic::{AtomicUsize, Ordering}, Mutex};

/// The most that the scout may find for each hundred bytes of the full search.
/// It has found up to 109, and 17 B for the 16 B of the smallest.
const MOST: usize = 110;

/// A few bytes are many hundredths of a small code, and none of those is near a limit.
const SMALL: usize = 100;

/// Runtime and paired regional graphs of every project below `dir`.
fn graphs(dir: &Path, found: &mut Vec<PathBuf>) {
    for path in fs::read_dir(dir).unwrap().map(|file| file.unwrap().path()).filter(|path| path.is_dir() && !path.is_symlink()) {
        let name = path.file_name().unwrap();
        if name == "formal" || name == ".lake" { continue; }
        let graph = path.join("Witness.graph");
        if name == "out" && graph.exists() {
            found.push(graph);
            if path.join("Shared.region.graph").exists() && path.join("Shared.graph").exists() {
                found.push(path.join("Shared.graph"));
            }
        } else { graphs(&path, found); }
    }
}

/// At a one-byte limit both percentage cutoffs round to one. The split
/// report therefore gives the unified minimum even on the gas path.
fn asked(graph: &Path, out: &Path, flags: &[&str]) -> String {
    let mut run = Command::new(env!("CARGO_BIN_EXE_tarn"));
    run.arg("lean").arg(graph).arg(out).arg(graph.file_stem().unwrap()).args([
        "--runs", "200", "--byte-gas", "1530", "--witness-limit", "0", "--zero-offset", "65535",
    ]).args(flags);
    if graph.ends_with("Shared.graph") {
        let price = out.join("Witness.price");
        // Keep the incumbent within the cutoff so the full search always runs.
        fs::write(&price, "bytes 1\nover 1\n").unwrap();
        run.arg("--region").arg(graph.with_extension("region.graph")).arg("--beside").arg(price);
    }
    let done = run.output().unwrap();
    assert!(done.status.success(), "{}: {}", graph.display(), String::from_utf8_lossy(&done.stderr));
    String::from_utf8(done.stdout).unwrap()
}

fn scout(graph: &Path, out: &Path, goal: &str) -> usize {
    asked(graph, out, &[goal, "1", "--scout", "1"]);
    let report = out.join(graph.file_name().unwrap()).with_extension("scout");
    let said = fs::read_to_string(report).unwrap_or_else(|_| panic!("{}: the scout has no layout", graph.display()));
    said.split(' ').next().unwrap().parse().unwrap()
}

/// A gas build over the limit tries ordinary sharing, then the layouts
/// for size with last-resort unification. Either minimum can rescue it.
fn full(graph: &Path, out: &Path) -> usize {
    let trace = asked(graph, out, &["--fit", "1"]);
    let mut gas = None;
    let mut size = None;
    for line in trace.lines() {
        let Some(line) = line.strip_prefix("  [fit] ").or_else(|| line.strip_prefix("  [region] ")) else { continue };
        if let Some((bytes, _)) = line.split_once(" B with all shared,") {
            gas = Some(bytes.parse::<usize>().unwrap());
        }
        if let Some((bytes, _)) = line.strip_prefix("not kept: ").unwrap_or(line).split_once(" B at the least,") {
            size = Some(bytes.parse::<usize>().unwrap());
        }
    }
    match (gas, size) {
        (Some(gas), Some(size)) => gas.min(size),
        _ => panic!("{}: missing gas or size search in {trace}", graph.display()),
    }
}

#[test]
#[ignore = "reads what the builds of the projects left: make check-scout"]
fn the_full_search_finds_no_code_far_smaller_than_the_scout() {
    // Arrange: `SCOUT_NODES` leaves out the graphs whose full search takes minutes.
    let most: usize = std::env::var("SCOUT_NODES").map_or(1300, |n| n.parse().expect("SCOUT_NODES is a number"));
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut all = Vec::new();
    for dir in ["tests", "benchmarks", "examples"] { graphs(&root.join(dir), &mut all); }
    all.retain(|graph| {
        let nodes = fs::read_to_string(graph).unwrap().lines().count();
        if nodes > most { println!("left out: {} with {nodes} nodes", graph.display()); }
        nodes <= most
    });
    all.sort();
    assert!(!all.is_empty(), "no project is built");

    // Act
    let (next, said) = (AtomicUsize::new(0), Mutex::new(Vec::new()));
    std::thread::scope(|scope| for _ in 0..2 {
        scope.spawn(|| while let Some(graph) = all.get(next.fetch_add(1, Ordering::Relaxed)) {
            let tmp = tempfile::tempdir().unwrap();
            let gas = scout(graph, tmp.path(), "--fit");
            let size = scout(graph, tmp.path(), "--small");
            let full = full(graph, tmp.path());
            println!("gas {gas} B, size {size} B for {full} B: {}", graph.strip_prefix(root).unwrap().display());
            said.lock().unwrap().push((gas.max(size), full, graph));
        });
    });

    // Assert
    let wrong: Vec<_> = said.into_inner().unwrap().into_iter()
        .filter(|&(scout, full, _)| full >= SMALL && scout * 100 > full * MOST).collect();
    assert!(wrong.is_empty(), "the scout is too far from the full search: {wrong:?}");
}
