//! The scout beside the full search, on the graphs that the builds of the
//! stateful projects left. `make check-scout` runs it after them.
//!
//! A code that fits is split if the scout is wrong by a quarter (`scout.rs`),
//! and a split makes the router call its facets and changes the theorem. This
//! fails long before that. It does not say that a search is the best there is.

use std::fs;
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{atomic::{AtomicUsize, Ordering}, Mutex};

/// The most that the scout may find for each hundred bytes of the full search.
/// It has found up to 109, and 17 B for the 16 B of the smallest.
const MOST: usize = 118;

/// A few bytes are many hundredths of a small code, and none of those is near a limit.
const SMALL: usize = 100;

/// `out/Witness.graph` of every project below `dir`.
fn graphs(dir: &Path, found: &mut Vec<PathBuf>) {
    for path in fs::read_dir(dir).unwrap().map(|file| file.unwrap().path()).filter(|path| path.is_dir() && !path.is_symlink()) {
        let name = path.file_name().unwrap();
        if name == "formal" || name == ".lake" { continue; }
        let graph = path.join("Witness.graph");
        if name == "out" && graph.exists() { found.push(graph); } else { graphs(&path, found); }
    }
}

/// The optimizer on `graph`, for no limit that a code is within.
fn asked(graph: &Path, out: &Path, flag: &str) -> Command {
    let mut run = Command::new(env!("CARGO_BIN_EXE_tarn"));
    // Replay runtime graphs with the same zero-fill offset as TxExport.
    run.arg("lean").arg(graph).arg(out).args([
        "Witness", "--runs", "200", "--byte-gas", "1530", "--witness-limit", "0",
        "--small", "1", "--zero-offset", "65535", flag, "1",
    ]);
    run
}

fn scout(graph: &Path, out: &Path) -> usize {
    let done = asked(graph, out, "--scout").output().unwrap();
    assert!(done.status.success(), "{}: {}", graph.display(), String::from_utf8_lossy(&done.stderr));
    let said = fs::read_to_string(out.join("Witness.scout")).unwrap_or_else(|_| panic!("{}: the scout has no layout", graph.display()));
    said.split(' ').next().unwrap().parse().unwrap()
}

/// The fewest bytes that the full search finds, which it says before it goes on
/// to a build for gas.
fn full(graph: &Path, out: &Path) -> usize {
    let mut run = asked(graph, out, "--fit").stdout(Stdio::piped()).spawn().unwrap();
    let mut said = BufReader::new(run.stdout.take().unwrap()).lines().map_while(Result::ok);
    let least = said.find_map(|line| line.strip_prefix("  [fit] ")?.split_once(" B at the least").and_then(|(bytes, _)| bytes.parse().ok()));
    // Before its output is closed, which it would call a bug.
    let _ = run.kill();
    run.wait().unwrap();
    least.unwrap_or_else(|| panic!("{}: the full search has no layout", graph.display()))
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
            let (scout, full) = (scout(graph, tmp.path()), full(graph, tmp.path()));
            println!("{:.3} {scout} B for {full} B: {}", scout as f64 / full as f64, graph.strip_prefix(root).unwrap().display());
            said.lock().unwrap().push((scout, full, graph));
        });
    });

    // Assert
    let wrong: Vec<_> = said.into_inner().unwrap().into_iter()
        .filter(|&(scout, full, _)| full >= SMALL && scout * 100 > full * MOST).collect();
    assert!(wrong.is_empty(), "the scout is too far from the full search: {wrong:?}");
}
