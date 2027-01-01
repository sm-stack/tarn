//! Check final instruction sequences before appending table data. Each frame
//! is visited once, in callee-first order. The peak includes all its callees.
use super::*;

/// Stack height and distance to the unique return address, measured from
/// the top. A back edge must restore both before it can enter a loop.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Frame {
    pub height: usize,
    pub above: usize,
}

impl Frame {
    pub fn step(&mut self, op: u8) -> Result<(), String> {
        let (take, give) = words(op).ok_or("unknown procedure instruction")?;
        let below = self
            .height
            .checked_sub(take)
            .ok_or("procedure reads the caller stack")?;
        match op {
            0x80..=0x8f if take != self.above + 1 => self.above += 1,
            0x90..=0x9f => {
                if self.above == 0 {
                    self.above = take - 1;
                } else if self.above == take - 1 {
                    self.above = 0;
                }
            }
            _ if take <= self.above => self.above = self.above - take + give,
            _ => return Err("procedure consumes its return address".into()),
        }
        self.height = below + give;
        if self.height > 1024 {
            return Err("procedure exceeds stack limit".into());
        }
        Ok(())
    }
}

#[derive(Clone, Copy)]
pub(super) struct Summary {
    pub inputs: usize,
    pub results: usize,
    pub peak: usize,
}

impl Summary {
    // The partitioner may replace a project call by a STATICCALL stub.
    // Its caller prefix stays on the machine. Bound both possible layouts
    // before the partition is known (see project/split/stubs.rs).
    pub(super) fn include_stub(&mut self, arrays: bool) {
        // inputs includes the return PC. Scalar marshalling adds the ID
        // and store address, and STATICCALL needs six words over the PC.
        // The array ABI also keeps the base during stores and result loads.
        // The transform stub keeps four words below the six call arguments.
        let stub = if arrays {
            (self.inputs + 3).max(10).max(self.results + 3)
        } else {
            (self.inputs + 2).max(7).max(self.results + 1)
        };
        self.peak = self.peak.max(stub);
    }
}

#[derive(Default)]
struct Edges<'a> {
    quiet: Option<&'a mut HashMap<usize, usize>>,
    calls: HashMap<usize, Summary>,
    ways: HashMap<usize, &'a [(usize, u32)]>,
    jumps: HashMap<usize, usize>,
    failures: HashSet<usize>,
}

// The linker appends this routine after frame layout. Check the same
// instructions and local edges that will be linked, once per caller frame.
fn copy_summary() -> Result<Summary, String> {
    let start = rom::COPY_PROLOGUE.len();
    let code = [&rom::COPY_PROLOGUE[..], &COPY_WORDS, &rom::COPY_EPILOGUE].concat();
    let mut edges = Edges::default();
    for (site, target) in rom::jumps(RelocKind::CopyWords) {
        edges.jumps.insert(start + site + 2, start + target);
    }
    let peak = walk(&code, 4, 0, Some(1), edges)?;
    Ok(Summary {
        inputs: 4,
        results: 1,
        peak,
    })
}

pub(super) fn frame(
    unit: &Structured,
    base: usize,
    inputs: usize,
    results: usize,
    done: &HashMap<usize, Summary>,
) -> Result<Summary, String> {
    measure(unit, base, inputs, results, done, None)
}

/// Record the live stack below each call before resolving its target.
pub(super) fn measure(
    unit: &Structured,
    base: usize,
    inputs: usize,
    results: usize,
    done: &HashMap<usize, Summary>,
    quiet: Option<&mut HashMap<usize, usize>>,
) -> Result<Summary, String> {
    let mut edges = Edges { quiet, ..Edges::default() };
    for &(at, number) in &unit.calls {
        edges.calls.insert(
            wide::operand(&unit.code, at).ok_or("invalid procedure operand")?.end,
            *done.get(&number).ok_or("missing callee stack summary")?,
        );
    }
    for (pc, mark) in &unit.marks {
        match mark {
            Mark::Ways(ways) => {
                edges.ways.insert(*pc, ways);
            }
            Mark::Fail(..) => {
                edges.failures.insert(*pc);
            }
            _ => {}
        }
    }
    let mut copy = None;
    for r in &unit.relocs {
        for (site, target) in rom::jumps(r.kind) {
            edges.jumps.insert(r.at + site + 2, r.at + target);
        }
        if r.kind == RelocKind::CallCopy {
            let callee = match copy {
                Some(summary) => summary,
                None => *copy.insert(copy_summary()?),
            };
            edges.calls.insert(r.at + 6, callee);
        }
    }
    let peak = walk(
        &unit.code,
        inputs,
        base,
        (inputs != 0).then_some(results),
        edges,
    )?;
    Ok(Summary {
        inputs,
        results,
        peak,
    })
}

/// Why `shared` gives no peak.
#[derive(Debug, PartialEq)]
pub(super) enum Unfit {
    /// The stack goes past its limit of 1,024 words.
    Overflow(String),
    /// The code does not do what it was made to do.
    Broken(String),
}

impl From<String> for Unfit {
    fn from(why: String) -> Self {
        Self::Broken(why)
    }
}

impl From<&str> for Unfit {
    fn from(why: &str) -> Self {
        Self::Broken(why.into())
    }
}

/// The peak of finished code that shares parts (`outline`). A body is entered
/// from several heights, so a place in it is told apart by its return address,
/// which `sites` finds on the stack. A jump goes to the literal on top.
pub(super) fn shared(code: &[u8], sites: &[(usize, usize)]) -> Result<usize, Unfit> {
    shared_from(code, sites, None)
}

/// A standalone local body starts with its arguments and a distinguished
/// exit PC. All nested destinations still have to be real JUMPDESTs.
pub(super) fn shared_from(code: &[u8], sites: &[(usize, usize)], args: Option<usize>) -> Result<usize, Unfit> {
    let sites: HashMap<usize, usize> = sites.iter().copied().collect();
    // An inner return PC identifies its site in the parent, which can
    // itself have several callers. Visit each chain of returns.
    let mut seen = HashMap::new();
    let mut initial = vec![None; args.unwrap_or(0)];
    if args.is_some() { initial.push(Some(usize::MAX)); }
    let mut todo = vec![(0, initial)];
    let mut peak = 0;
    while let Some((mut pc, mut stack)) = todo.pop() {
        while let Some(&op) = code.get(pc) {
            let back = sites.get(&pc).and_then(|above| stack.iter().rev().nth(*above).copied().flatten());
            // Ends are met at several heights: the highest counts. A cycle
            // that grows ends at the limit.
            let outer = if back.is_some_and(|r| sites.contains_key(&r)) {
                stack.iter().flatten().copied().filter(|&r| code.get(r) == Some(&0x5b)).collect::<Vec<_>>()
            } else { Vec::new() };
            let height = seen.entry((pc, back, outer)).or_insert(None);
            if height.is_some_and(|h| h >= stack.len()) { break; }
            *height = Some(stack.len());
            let (take, give) = words(op).ok_or_else(|| format!("unknown stack effect of opcode {op:#x} at pc {pc}"))?;
            let below = stack.len().checked_sub(take).ok_or_else(|| format!("stack underflow at pc {pc}"))?;
            let top = stack.last().copied().flatten();
            let len = usize::from(op.saturating_sub(0x5f)) * usize::from(op < 0x80);
            match op {
                0x80..=0x8f => stack.push(stack[below]),
                0x90..=0x9f => { let last = stack.len() - 1; stack.swap(below, last); }
                _ => {
                    stack.truncate(below);
                    stack.resize(below + give, None);
                }
            }
            if (0x5f..=0x62).contains(&op) {
                let bytes = code.get(pc + 1..pc + 1 + len).ok_or("a push past the end")?;
                *stack.last_mut().expect("the word pushed") = Some(bytes.iter().fold(0, |n, &b| n << 8 | usize::from(b)));
            }
            peak = peak.max(stack.len());
            if peak > 1024 { return Err(Unfit::Overflow(format!("EVM stack depth {peak} exceeds 1024 at pc {pc}"))); }
            if matches!(op, 0x56 | 0x57) {
                if op == 0x56 && top == Some(usize::MAX) && stack.is_empty() { break; }
                let target = top.filter(|&to| code.get(to) == Some(&0x5b)).ok_or_else(|| format!("no JUMPDEST for the jump at pc {pc}"))?;
                todo.push((target, stack.clone()));
            }
            if matches!(op, 0x00 | 0x56 | 0xf3 | 0xfd | 0xff) { break; }
            pc += 1 + len;
        }
    }
    Ok(peak)
}

pub(in crate::codegen) fn straight(code: &[u8], inputs: usize) -> Result<usize, String> {
    walk(code, inputs, 0, None, Edges::default())
}

/// Whether the code from `pc` runs into a REVERT with no jump before it.
fn reverts(code: &[u8], mut pc: usize) -> bool {
    while let Some(&op) = code.get(pc) {
        if matches!(op, 0x00 | 0x56 | 0x57 | 0xf3 | 0xfd | 0xff) { return op == 0xfd; }
        pc += 1 + if (0x60..=0x7f).contains(&op) { (op - 0x5f) as usize } else { 0 };
    }
    false
}

/// How many words an instruction takes from the stack and how many it leaves.
pub(super) fn words(op: u8) -> Option<(usize, usize)> {
    Some(match op {
        0x01..=0x07 | 0x0a..=0x0b | 0x10..=0x14 | 0x16..=0x18 | 0x1a..=0x1d | 0x20 => {
            (2, 1)
        }
        0x08 | 0x09 => (3, 1),
        0x15 | 0x19 | 0x1e | 0x31 | 0x35 | 0x3b | 0x3f | 0x40 | 0x49 | 0x51 | 0x54 | 0x5c => (1, 1),
        0x30 | 0x32..=0x34 | 0x36 | 0x38 | 0x3a | 0x3d | 0x41..=0x48 | 0x4a
        | 0x58..=0x5a | 0x5f..=0x7f => (0, 1),
        0x37 | 0x39 | 0x3e | 0x5e => (3, 0),
        0x3c => (4, 0),
        0x50 | 0x56 | 0xff => (1, 0),
        0x52 | 0x53 | 0x55 | 0x5d | 0x57 | 0xf3 | 0xfd => (2, 0),
        0x5b => (0, 0),
        0x80..=0x8f => ((op - 0x7f) as usize, (op - 0x7e) as usize),
        0x90..=0x9f => ((op - 0x8e) as usize, (op - 0x8e) as usize),
        0xa0..=0xa4 => (2 + usize::from(op - 0xa0), 0),
        0xf1 | 0xf2 => (7, 1),
        0xf4 | 0xfa => (6, 1),
        0xf0 => (3, 1),
        0xf5 => (4, 1),
        0x00 => (0, 0),
        _ => return None,
    })
}

fn walk(
    code: &[u8],
    inputs: usize,
    base: usize,
    returns: Option<usize>,
    mut edges: Edges<'_>,
) -> Result<usize, String> {
    let mut seen = vec![None; code.len()];
    let mut todo = vec![(0, inputs)];
    let mut peak = inputs;
    while let Some((mut pc, mut height)) = todo.pop() {
        // A back edge must preserve height. A growing cycle fails on
        // its first revisit, without unrolling an input-dependent loop.
        let mut push_target = None;
        loop {
            peak = peak.max(height);
            if peak > 1024 {
                return Err(format!("EVM stack depth {peak} exceeds 1024 at pc {pc}"));
            }
            if pc == code.len() {
                break;
            }
            let prev = seen.get_mut(pc).ok_or("jump outside frame")?;
            if let Some(old) = prev {
                // Arms that revert alike are one, whatever lies under them.
                if *old != height && reverts(code, pc) {
                    peak = peak.max(straight(&code[pc..], height)?);
                } else if *old != height {
                    return Err(format!(
                        "inconsistent stack depth at pc {pc}: {old} and {height}"
                    ));
                }
                break;
            }
            *prev = Some(height);
            let op = code[pc];
            let call = edges.calls.get(&pc);
            let (take, give) = if op == 0x00 { break } else {
                words(op).ok_or_else(|| format!("unknown stack effect of opcode {op:#x} at pc {pc}"))?
            };
            height = height
                .checked_sub(take)
                .ok_or_else(|| format!("stack underflow at pc {pc}"))?
                + give;
            if matches!(op, 0xf3 | 0xfd | 0xff) {
                break;
            }
            if let Some(callee) = call {
                let prefix = height
                    .checked_sub(callee.inputs)
                    .ok_or("too few call arguments")?;
                if let Some(quiet) = edges.quiet.as_mut() { quiet.insert(pc, prefix); }
                peak = peak.max(prefix + callee.peak);
                height = prefix + callee.results;
            } else if let Some(ways) = edges.ways.get(&pc) {
                for &(target, _) in *ways {
                    todo.push((target, height));
                }
                break;
            } else if edges.failures.contains(&pc) {
                // Shared empty revert is reached with different prefixes.
                // JUMPDEST PUSH0 PUSH0 REVERT adds exactly two slots.
                peak = peak.max(height + 2);
            } else if matches!(op, 0x56 | 0x57) {
                if let Some(target) = edges.jumps.get(&pc).copied().or(push_target) {
                    todo.push((target, height));
                } else if op != 0x56 || returns != Some(height) {
                    return Err(format!(
                        "unresolved jump or invalid function return at pc {pc}"
                    ));
                }
                if op == 0x56 {
                    break;
                }
            }
            push_target = if matches!(op, 0x60..=0x62) {
                let n = usize::from(op - 0x5f);
                let bytes = code.get(pc + 1..pc + 1 + n).ok_or("truncated jump operand")?;
                bytes.iter().fold(0usize, |v, &b| v * 256 + usize::from(b)).checked_sub(base)
            } else {
                None
            };
            pc += 1 + if (0x60..=0x7f).contains(&op) {
                (op - 0x5f) as usize
            } else {
                0
            };
        }
    }
    Ok(peak)
}

#[test]
fn depth_counts_hidden_callers_and_skips_immediates() {
    assert_eq!(copy_summary().unwrap().peak, 8);
    assert_eq!(straight(&[0x5f; 1024], 0), Ok(1024));
    assert!(straight(&[0x5f; 1025], 0).unwrap_err().contains("1024"));
    assert_eq!(straight(&[0x61, 0x5f, 0x5f], 1023), Ok(1024));
    let mut edges = Edges::default();
    edges.calls.insert(
        0,
        Summary {
            inputs: 4,
            results: 1,
            peak: 1000,
        },
    );
    assert!(walk(&[0x56], 30, 0, None, edges)
        .unwrap_err()
        .contains("1024"));
    let mut split = Summary {
        inputs: 4,
        results: 1,
        peak: 5,
    };
    split.include_stub(true);
    let mut edges = Edges::default();
    edges.calls.insert(0, split);
    assert!(walk(&[0x56], 1020, 0, None, edges)
        .unwrap_err()
        .contains("1024"));
    assert!(straight(&[0x5b, 0x5f, 0x61, 0, 0, 0x56], 0).is_err());
}

#[test]
fn shared_depth_checks_every_outer_continuation() {
    // Two calls to a parent at 12. The parent calls a leaf at 20,
    // always returning to 18. Only the second outer site enters without a return slot.
    let mut code = [0x60, 5, 0x60, 12, 0x56, 0x5b, 0x60, 11, 0x60, 12, 0x56, 0x5b,
                    0x5b, 0x60, 18, 0x60, 20, 0x56, 0x5b, 0x56, 0x5b, 0x56];
    let sites = [(12, 0), (13, 0), (15, 1), (17, 0), (18, 0), (19, 0), (20, 0), (21, 0)];
    // At 11 the machine falls into the parent without a return address.
    // The error must be found even after the first visit to the leaf.
    assert!(shared(&code, &sites).is_err());
    code[6] = 0x00;
    assert!(shared(&code, &sites).is_ok());
}
