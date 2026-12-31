//! Split a pure ordered frame at boundaries through which every successful
//! path passes. Instruction order in the object is not execution order:
//! the body of a loop can follow the entire continuation. Work on edges,
//! and charge shared failure paths to each account that can reach them.
mod procedure;
pub use procedure::{Placement, Procedure};
use super::{depth, Structured};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Debug)]
struct Block {
    end: usize,
    jump: Option<usize>,
    fall: Option<usize>,
    returns: bool,
    delta: isize,
    need: usize,
    peak: usize,
}

impl Block {
    fn edges(&self) -> impl Iterator<Item = usize> {
        self.jump.into_iter().chain(self.fall)
    }
}

struct Graph {
    blocks: BTreeMap<usize, Block>,
    heights: BTreeMap<usize, usize>,
}

fn next(code: &[u8], pc: usize) -> Result<usize, String> {
    let op = *code.get(pc).ok_or("missing instruction")?;
    let end = pc
        + 1
        + if (0x60..=0x7f).contains(&op) {
            (op - 0x5f) as usize
        } else {
            0
        };
    if end > code.len() {
        return Err("truncated PUSH in ordered program".into());
    }
    Ok(end)
}

impl Graph {
    fn read(code: &[u8]) -> Result<Self, String> {
        let mut blocks = BTreeMap::new();
        let mut pc = 0;
        while pc < code.len() {
            let start = pc;
            let mut previous = None;
            let mut peak = 0;
            let (mut need, mut delta) = (0isize, 0isize);
            loop {
                let op = code[pc];
                // A storage read, an open call or a context-dependent opcode
                // needs the original frame. Do not infer purity from a name.
                if !matches!(op, 0x01..=0x0b | 0x10..=0x1e | 0x20 | 0x34..=0x37 | 0x39 |
                    0x50..=0x53 | 0x56 | 0x57 | 0x5b | 0x5e..=0x9f | 0xf3 | 0xfd)
                {
                    return Err(format!("opcode {op:#x} at {pc} needs its original account"));
                }
                let (take, give) = depth::words(op).ok_or("unknown stack effect")?;
                need = need.max(take as isize - delta);
                delta += give as isize - take as isize;
                // The relocated read can have two extra operands while
                // shifting an offset. A literal may become two operands.
                let extra = match op {
                    0x35 | 0x37 => 2,
                    0x36 | 0x39 | 0x68..=0x7f => 1,
                    _ => 0,
                };
                peak = peak.max(delta + (take as isize - give as isize).max(0) + extra);
                let end = next(code, pc)?;
                let jump = if matches!(op, 0x56 | 0x57) {
                    let at: usize = previous.ok_or("jump without its operand")?;
                    if !matches!(code[at], 0x60..=0x62) {
                        return Err("indirect jump in ordered frame".into());
                    }
                    Some(
                        code[at + 1..pc]
                            .iter()
                            .fold(0usize, |a, &v| a * 256 + usize::from(v)),
                    )
                } else {
                    None
                };
                let stops = matches!(op, 0x56 | 0xf3 | 0xfd);
                if stops || jump.is_some() || code.get(end) == Some(&0x5b) {
                    blocks.insert(
                        start,
                        Block {
                            end,
                            jump,
                            fall: (!stops).then_some(end),
                            returns: op == 0xf3,
                            delta,
                            need: need as usize,
                            peak: peak as usize,
                        },
                    );
                    pc = end;
                    break;
                }
                if end == code.len() {
                    return Err("unterminated ordered frame".into());
                }
                previous = Some(pc);
                pc = end;
            }
        }
        let mut heights = BTreeMap::new();
        let mut todo = vec![(0, 0usize)];
        while let Some((start, height)) = todo.pop() {
            let b = blocks.get(&start).ok_or("edge outside the ordered frame")?;
            if height < b.need {
                return Err(format!("stack underflow at block {start}"));
            }
            if height + b.peak > 1024 {
                return Err(format!("stack overflow at block {start}"));
            }
            if let Some(&known) = heights.get(&start) {
                // A shared empty revert can discard different prefixes.
                if known != height && (b.edges().next().is_some() || b.returns) {
                    return Err(format!("inconsistent stack at block {start}"));
                }
                continue;
            }
            if b.jump.is_some_and(|to| code.get(to) != Some(&0x5b)) {
                return Err("invalid ordered jump".into());
            }
            heights.insert(start, height);
            todo.extend(
                b.edges()
                    .map(|to| (to, height.checked_add_signed(b.delta).unwrap())),
            );
        }
        Ok(Self { blocks, heights })
    }

    fn reach(&self, start: usize, stop: Option<usize>) -> BTreeSet<usize> {
        let mut work = vec![start];
        let mut seen = BTreeSet::new();
        while let Some(pc) = work.pop() {
            if Some(pc) != stop && seen.insert(pc) {
                work.extend(self.blocks[&pc].edges());
            }
        }
        seen
    }

    // A boundary on every successful path must also lie on the shortest one.
    fn candidates(&self) -> Result<Vec<usize>, String> {
        let mut parent = BTreeMap::from([(0, 0)]);
        let mut queue = VecDeque::from([0]);
        while let Some(mut pc) = queue.pop_front() {
            if self.blocks[&pc].returns {
                let mut path = vec![];
                while pc != 0 {
                    let before = self.reach(0, Some(pc));
                    if self.heights[&pc] < 1024 && !before.iter().any(|p| self.blocks[p].returns) {
                        let after = self.reach(pc, None);
                        // Keep a cycle in one account. Duplicate only terminal
                        // revert blocks, never a path back into the caller.
                        if before
                            .intersection(&after)
                            .all(|p| self.blocks[p].edges().next().is_none())
                        {
                            path.push(pc);
                        }
                    }
                    pc = parent[&pc];
                }
                path.reverse();
                return Ok(path);
            }
            for to in self.blocks[&pc].edges() {
                if let std::collections::btree_map::Entry::Vacant(slot) = parent.entry(to) {
                    slot.insert(pc);
                    queue.push_back(to);
                }
            }
        }
        Err("ordered frame has no reachable RETURN".into())
    }
}

use super::{push_bytes, U256};
use evmrun::Address;

/// An untrusted proposal. The program counters give the checker a correspondence
/// between instructions in the single ordered witness and in this account.
#[derive(Debug)]
pub struct Page {
    pub entry: usize,
    pub input: usize,
    pub code: Vec<u8>,
    pub locations: BTreeMap<usize, usize>,
    // Flat half-open ranges, local starts and entry heights. The checker
    // derives the interior boundaries and validates each incoming edge.
    blocks: Vec<(usize, usize, usize, Option<usize>)>,
}

#[derive(Debug)]
pub struct Accounts {
    pub base: usize,
    pub witness: Vec<u8>,
    pub pages: Vec<Page>,
    pub tables: Vec<Vec<u8>>,
}

impl Page {
    pub fn boundaries(&self) -> String {
        use std::fmt::Write;
        let mut result = String::new();
        for &(start, end, pos, height) in &self.blocks {
            let h = height.map_or_else(|| "-".into(), |v| v.to_string());
            writeln!(result, "{start} {end} {pos} {h}").unwrap();
        }
        result
    }
}

fn address(code: &[u8]) -> Result<Address, String> {
    Ok(evmrun::create2_address(
        evmrun::PROXY,
        &[0; 32],
        &crate::pack::init_code(code)?,
    ))
}

fn push(code: &mut Vec<u8>, n: usize) {
    code.extend(push_bytes(U256::from(n)));
}

fn size(code: &mut Vec<u8>, prefix: usize) {
    if prefix == 0 {
        code.push(0x36);
    } else {
        push(code, prefix);
        code.extend([0x36, 0x03]);
    }
}

// Shift a calldata offset past the saved state. A sum that wraps must read
// padding, never the state at the beginning of the child's input.
fn shift(code: &mut Vec<u8>, prefix: usize) {
    push(code, prefix);
    code.extend([0x01, 0x80]);
    push(code, prefix);
    code.extend([0x11, 0x5f, 0x03, 0x17]);
}

// Transfer the live memory prefix, stack top first, then original calldata.
// On failure bubble the revert. No caller resumes its own computation.
fn transfer(code: &mut Vec<u8>, prefix: usize, mem: usize, height: usize, to: Address) {
    let next = mem + height * 32;
    for slot in 0..height {
        push(code, mem + slot * 32);
        code.push(0x52);
    }
    size(code, prefix);
    push(code, prefix);
    push(code, next);
    code.push(0x37);
    code.extend([0x5f, 0x5f]);
    size(code, prefix);
    push(code, next);
    code.extend([0x01, 0x5f, 0x73]);
    code.extend(to.as_slice());
    code.extend([0x5f, 0x19, 0xfa]);
    // Match the ordered relay rule on both arms of the status test.
    let success = code.len() + 11;
    code.extend([0x61, (success >> 8) as u8, success as u8, 0x57]);
    let copy = [0x3d, 0x5f, 0x5f, 0x3e, 0x3d, 0x5f];
    code.extend(copy);
    code.extend([0xfd, 0x5b]);
    code.extend(copy);
    code.push(0xf3);
}

/// Recover the exact calldata premise from the deployed transfer sites.
/// Skip PUSH data and STOP-prefixed ROM. Every executable successor must
/// be the next CREATE2 account, and the last one must make no transfer.
impl Accounts {
    pub fn largest_prefix(root: &[u8], accounts: &[Vec<u8>]) -> Result<usize, String> {
        let pages = accounts.partition_point(|code| code.first() != Some(&0));
        if accounts[pages..].iter().any(|code| code.first() != Some(&0)) {
            return Err("expected all ROM after the executable pages".into());
        }
        let mut largest = 0;
        let mut prefix = 0;
        for (index, code) in std::iter::once(root)
            .chain(accounts[..pages].iter().map(Vec::as_slice)).enumerate()
        {
            let mut pc = 0;
            let mut call = None;
            let mut addend = None;
            while pc < code.len() {
                let end = next(code, pc)?;
                if matches!(code[pc], 0x60..=0x64) && code[end..].starts_with(&[0x01, 0x5f, 0x73]) {
                    let n = code[pc+1..end].iter().fold(0usize, |a, b| a * 256 + usize::from(*b));
                    addend = Some((n, pc, end));
                }
                if code[pc] == 0xfa {
                    let (n, start, end) = addend.ok_or("missing packed length")?;
                    let Some(child) = accounts[..pages].get(index) else {
                        return Err("missing packed successor".into());
                    };
                    // The copy destination and the length increment must
                    // name exactly the same prefix. Both lengths subtract
                    // the prefix already present on entry.
                    let mut expected = Vec::new();
                    size(&mut expected, prefix);
                    push(&mut expected, prefix);
                    push(&mut expected, n);
                    expected.extend([0x37, 0x5f, 0x5f]);
                    size(&mut expected, prefix);
                    if call.is_some() || n == 0 || n % 32 != 0 || !code[..start].ends_with(&expected)
                        || pc != end + 25 || code[end+3..end+23] != address(child)?[..]
                        || code[end+23..pc] != [0x5f, 0x19]
                    {
                        return Err("unexpected packed transfer".into());
                    }
                    call = Some(n);
                }
                pc = end;
            }
            if call.is_some() != (index < pages) {
                return Err("wrong number of packed successors".into());
            }
            prefix = call.unwrap_or(0);
            largest = largest.max(prefix);
        }
        Ok(largest)
    }
}

type Tables = BTreeMap<usize, (Address, usize)>;

fn tables(
    data: &[u8],
    refs: &[(usize, usize)],
    limit: usize,
) -> Result<(Vec<Vec<u8>>, Tables), String> {
    if refs
        .iter()
        .any(|&(site, off)| site == 0 || off >= data.len())
    {
        return Err("invalid ordered data relocation".into());
    }
    let starts: BTreeSet<_> = refs.iter().map(|&(_, off)| off).collect();
    if starts.first().copied().unwrap_or(data.len()) != 0 {
        return Err("unaccounted ordered data".into());
    }
    let mut images = vec![];
    let mut at = BTreeMap::new();
    let mut first = 0;
    let mut rest = starts.iter().copied().peekable();
    while rest.peek().is_some() {
        let mut end = first;
        while let Some(off) = rest.peek().copied() {
            let last = starts
                .range(off + 1..)
                .next()
                .copied()
                .unwrap_or(data.len());
            // A read copies 32 bytes, even from a table of single bytes.
            if last > data.len() || (last + 31).min(data.len()) - first + 1 > limit {
                break;
            }
            end = last;
            rest.next();
        }
        if end == first {
            return Err("ordered table does not fit an account".into());
        }
        let mut image = vec![0];
        image.extend(&data[first..(end + 31).min(data.len())]);
        let addr = address(&image)?;
        for &off in starts.range(first..end) {
            at.insert(off, (addr, 1 + off - first));
        }
        images.push(image);
        first = end;
    }
    let sites = refs
        .iter()
        .map(|&(site, off)| (site - 1, at[&off]))
        .collect();
    Ok((images, sites))
}

struct Packing<'a> {
    graph: Graph,
    code: &'a [u8],
    mem: usize,
    tables: Tables,
}

// A high part shifted left, plus a narrow low part. The ordered checker
// folds both operations on literal tags. This can keep an otherwise
// indivisible loop inside a single account.
fn short_literal(bytes: &[u8]) -> Option<Vec<u8>> {
    if bytes.len() < 9 {
        return None;
    }
    let value = U256::from_be_slice(bytes);
    let mut best = push_bytes(!value);
    best.push(0x19);
    let low = value & U256::from(255);
    let high = value - low;
    if !high.is_zero() {
        let bits = high.trailing_zeros();
        let mut form = push_bytes(high >> bits);
        push(&mut form, bits);
        form.push(0x1b);
        if !low.is_zero() {
            form.extend(push_bytes(low));
            form.push(0x01);
        }
        if form.len() < best.len() {
            best = form;
        }
    }
    (best.len() < bytes.len() + 1).then_some(best)
}

impl Packing<'_> {
    fn page(
        &self,
        entry: usize,
        stop: Option<usize>,
        to: Address,
        limit: usize,
    ) -> Result<Option<Page>, String> {
        let g = &self.graph;
        let live = g.reach(entry, stop);
        let mut code = vec![];
        let mut locations = BTreeMap::new();
        let mut blocks = vec![];
        let mut jumps = vec![];
        let height = g.heights[&entry];
        let input = if entry == 0 {
            0
        } else {
            self.mem + 32 * height
        };
        if input != 0 {
            push(&mut code, self.mem);
            code.extend([0x5f, 0x5f, 0x37]);
            for slot in (0..height).rev() {
                push(&mut code, self.mem + 32 * slot);
                code.push(0x35);
            }
        }
        if live.first() != Some(&entry) {
            // A fall-through entry has no destination in the flat
            // program. It must follow the prologue directly.
            if self.code[entry] != 0x5b { return Ok(None); }
            jumps.push((code.len() + 1, entry));
            code.extend([0x61, 0, 0, 0x56]);
        }
        for start in live {
            let block = &g.blocks[&start];
            let height = (block.returns || block.edges().next().is_some()).then(|| g.heights[&start]);
            blocks.push((start, block.end, code.len(), height));
            let mut pc = start;
            while pc < block.end {
                if code.len() > limit {
                    return Ok(None);
                }
                locations.insert(pc, code.len());
                let op = self.code[pc];
                let end = next(self.code, pc)?;
                if let Some((addr, off)) = self.tables.get(&pc) {
                    if self.code.get(end..end + 3) != Some(&[0x01, 0x5f, 0x39]) {
                        return Err("unexpected ordered table read".into());
                    }
                    push(&mut code, *off);
                    code.extend([0x01, 0x5f, 0x73]);
                    code.extend(addr.as_slice());
                    code.push(0x3c);
                    pc = end + 3;
                    continue;
                }
                if let Some(to) = block.jump.filter(|_| end + 1 == block.end) {
                    jumps.push((code.len() + 1, to));
                    code.extend([0x61, 0, 0]);
                } else {
                    match op {
                        0x34 if input != 0 => return Err("satellite cannot read call value".into()),
                        0x35 if input != 0 => {
                            shift(&mut code, input);
                            code.push(op);
                        }
                        0x36 => size(&mut code, input),
                        0x37 if input != 0 => {
                            code.push(0x90);
                            shift(&mut code, input);
                            code.extend([0x90, op]);
                        }
                        0x39 if !(pc >= 5
                            && self.code[pc - 5..pc] == [0x62, 255, 255, 255, 0x90])
                            && !(pc >= 4 && self.code[pc - 4..pc] == [0x61, 255, 255, 0x90]) =>
                        {
                            return Err("unmapped ordered copy".into())
                        }
                        0x68..=0x7f => code.extend(
                            short_literal(&self.code[pc + 1..end])
                                .unwrap_or_else(|| self.code[pc..end].to_vec()),
                        ),
                        _ => code.extend(&self.code[pc..end]),
                    }
                }
                pc = end;
            }
            if let Some(to) = block.fall.filter(|&p| Some(p) == stop) {
                jumps.push((code.len() + 1, to));
                code.extend([0x61, 0, 0, 0x56]);
            }
        }
        if let Some(pc) = stop {
            blocks.push((pc, pc, code.len(), Some(g.heights[&pc])));
            locations.insert(pc, code.len());
            code.push(0x5b);
            transfer(&mut code, input, self.mem, g.heights[&pc], to);
        }
        if code.len() > limit {
            return Ok(None);
        }
        for (at, target) in jumps {
            let pc = *locations
                .get(&target)
                .ok_or("missing local ordered destination")?;
            if code.get(pc) != Some(&0x5b) {
                return Err("invalid local destination".into());
            }
            code[at..at + 2].copy_from_slice(&(pc as u16).to_be_bytes());
        }
        Ok(Some(Page {
            entry,
            input,
            code,
            locations,
            blocks,
        }))
    }
}

fn ceiling(flat: &mut Vec<u8>, slot: u8, bound: usize) {
    flat.push(0x7f + slot);
    push(flat, bound);
    flat.extend([0x10, 0x5f, 0x57]);
}

/// Construct the proof input with checked operand bounds. Never put a
/// witness assertion in an account. Jumps and table addresses in this
/// intermediate program may need three bytes even if the input fit PUSH2.
fn witness(
    graph: &Graph,
    code: &[u8],
    data: &[u8],
    refs: &[(usize, usize)],
    pages: &mut [Page],
    mem: usize,
    copy: usize,
) -> Result<Vec<u8>, String> {
    let mut guarded = !refs.is_empty();
    let starts: BTreeSet<_> = refs.iter().map(|&(_, off)| off).collect();
    let mut sites = BTreeMap::new();
    for &(at, off) in refs {
        let end = starts
            .range(off + 1..)
            .next()
            .copied()
            .unwrap_or(data.len());
        let site = at.checked_sub(1).ok_or("missing table operand")?;
        if off >= end || end > data.len() || sites.insert(site, (off, end - off - 1)).is_some() {
            return Err("invalid table extent".into());
        }
    }
    let mut flat = Vec::with_capacity(code.len() + data.len());
    let mut moved = BTreeMap::new();
    let mut patches = vec![];
    for (&start, b) in &graph.blocks {
        let mut pc = start;
        let mut literal = None;
        while pc < b.end {
            moved.insert(pc, flat.len());
            let end = next(code, pc)?;
            if let Some((off, upper)) = sites.remove(&pc) {
                ceiling(&mut flat, 1, upper);
                flat.extend([0x81, 0x60, 32, 0x18, 0x5f, 0x57]);
                patches.push((flat.len() + 1, code.len() + off));
                flat.extend([0x62, 0, 0, 0]);
            } else if let Some(target) = b.jump.filter(|_| end + 1 == b.end) {
                patches.push((flat.len() + 1, target));
                flat.extend([0x62, 0, 0, 0]);
            } else {
                // Literal stores can be checked directly on the page.
                // A dynamic store or raw input window needs the region
                // proof to bound its destination. Reserve its maximum
                // width, checking the actual length independently.
                if code[pc] == 0x37 || code[pc] == 0x52 && literal.is_none() {
                    ceiling(
                        &mut flat,
                        1,
                        mem.checked_sub(if code[pc] == 0x37 { copy } else { 32 }).ok_or("short write prefix")?,
                    );
                    if code[pc] == 0x37 {
                        ceiling(&mut flat, 3, copy);
                    }
                    guarded = true;
                } else if code[pc] == 0x52
                    && literal.is_some_and(|dst: usize| dst.saturating_add(32) > mem)
                {
                    return Err("literal store outside the memory prefix".into());
                }
                flat.extend_from_slice(&code[pc..end]);
            }
            literal = (0x5f..=0x7f).contains(&code[pc]).then(|| {
                code[pc + 1..end].iter().fold(0usize, |n, &v| {
                    n.saturating_mul(256).saturating_add(v as usize)
                })
            });
            pc = end;
        }
    }
    if !guarded {
        return Ok(code.to_vec());
    }
    if code.first() == Some(&0x5b) {
        return Err("flat assertions require an invalid jump target at zero".into());
    }
    if !sites.is_empty() || flat.len() + data.len() >= 1 << 24 {
        return Err("unmapped table or oversized flat witness".into());
    }
    moved.insert(code.len(), flat.len());
    let relocate = |pc: usize| moved.get(&pc).copied().ok_or("missing witness instruction");
    for (at, target) in patches {
        let to = if target >= code.len() {
            flat.len() + (target - code.len())
        } else {
            relocate(target)?
        };
        flat[at..at + 3].copy_from_slice(&(to as u32).to_be_bytes()[1..]);
    }
    flat.extend_from_slice(data);
    for page in pages {
        page.entry = relocate(page.entry)?;
        for (start, end, _, _) in &mut page.blocks {
            *start = relocate(*start)?;
            *end = relocate(*end)?;
        }
        page.locations = std::mem::take(&mut page.locations)
            .into_iter()
            .map(|(pc, p)| Ok((relocate(pc)?, p)))
            .collect::<Result<_, String>>()?;
    }
    Ok(flat)
}

/// Propose a chain of closed calls, with each account pinned by its creator.
/// The memory bound is an input to the certificate, never a user option.
fn pack_frame(
    code: &[u8],
    data: &[u8],
    refs: &[(usize, usize)],
    mem: usize,
    copy: usize,
    limit: usize,
) -> Result<Accounts, String> {
    if mem % 32 != 0 || mem > u32::MAX as usize {
        return Err("invalid memory prefix".into());
    }
    let limit = limit.min(crate::pack::CODE_LIMIT);
    let (images, tables) = tables(data, refs, limit)?;
    for &(site, off) in refs {
        let width = match code.get(site - 1) {
            Some(0x61) => 2,
            Some(0x62) => 3,
            _ => return Err("expected PUSH2 or PUSH3 for a table address".into()),
        };
        let actual = code
            .get(site..site + width)
            .ok_or("truncated table address")?
            .iter()
            .fold(0usize, |n, b| (n << 8) + usize::from(*b));
        if actual != code.len() + off {
            return Err("incorrect ordered table address".into());
        }
    }
    let graph = Graph::read(code)?;
    let mut starts = vec![0];
    starts.extend(graph.candidates()?);
    let packing = Packing {
        graph,
        code,
        mem,
        tables,
    };
    // Build from the end. The actual target address, including the code of
    // its continuation, is known when the caller is assembled.
    let mut pages = vec![];
    let mut stop = None;
    let mut to = Address::ZERO;
    while !starts.is_empty() {
        let mut best = None;
        for (i, &entry) in starts.iter().enumerate().rev() {
            if let Some(page) = packing.page(entry, stop, to, limit)? {
                best = Some((i, page));
            } else if best.is_some() {
                break;
            }
        }
        let (i, page) =
            best.ok_or_else(|| format!("no complete ordered region fits before {stop:?}"))?;
        to = address(&page.code)?;
        stop = Some(page.entry);
        pages.push(page);
        starts.truncate(i);
    }
    pages.reverse();
    let witness = witness(&packing.graph, code, data, refs, &mut pages, mem, copy)?;
    Ok(Accounts {
        base: mem,
        witness,
        pages,
        tables: images,
    })
}

impl Structured {
    pub fn remote_regions(&self, end: usize, copy: usize, limit: usize) -> Result<Accounts, String> {
        if self.objects
            || !self.calls.is_empty()
            || !self.rom.is_empty()
            || !self.external_rom.is_empty()
        {
            return Err("expected a local ordered frame".into());
        }
        let mem = end.max(self.memory_end).max(self.top).max(self.table_end)
            .checked_add(31).ok_or("memory prefix overflow")? / 32 * 32;
        pack_frame(
            &self.linked()[..self.code.len()],
            &self.data,
            &self.refs,
            mem,
            copy,
            limit,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn propose(code: &[u8], data: &[u8], refs: &[(usize, usize)], mem: usize, limit: usize) -> Result<Accounts, String> {
        pack_frame(code, data, refs, mem, 32, limit)
    }

    #[test]
    fn wide_copy_keeps_its_own_checked_ceiling() {
        let code = [0x5f, 0x35, 0x5f, 0x60, 32, 0x37, 0x60, 64, 0x5f, 0xf3];
        let pages = pack_frame(&code, &[], &[], 544, 511, 256).unwrap();
        let flat = evmrun::World::new(&pages.witness);
        for len in [31, 32, 33, 511, 512] {
            let cd = U256::from(len).to_be_bytes::<32>();
            let result = flat.call(&cd);
            assert_eq!(result.error.is_none(), len <= 511);
            if len <= 511 {
                assert_eq!(result.output, world(&pages).call(&cd).output);
            }
        }
    }

    fn world(accounts: &Accounts) -> evmrun::World {
        let mut world = evmrun::World::new(&accounts.pages[0].code);
        for code in accounts
            .pages
            .iter()
            .skip(1)
            .map(|p| &p.code)
            .chain(&accounts.tables)
        {
            world.deploy(address(code).unwrap(), code);
        }
        world
    }

    #[test]
    fn reject_context_and_indirect_jumps() {
        assert!(Graph::read(&[0x5f, 0x54, 0x5f, 0xf3]).is_err());
        assert!(Graph::read(&[0x5f, 0x35, 0x56]).is_err());
        assert!(Graph::read(&[0x61, 0, 1, 0x56]).is_err());
    }

    #[test]
    fn rejects_unmovable_state_and_malformed_relocations() {
        for op in [0x54, 0x55, 0x5c, 0x5d, 0xf1, 0xf4, 0xff] {
            assert!(propose(&[0x5f, 0x5f, op, 0x5f, 0x5f, 0xf3], &[], &[], 0, 256).is_err());
        }
        for site in [0, 1, usize::MAX] {
            assert!(propose(&[0x5f, 0x5f, 0xf3], &[1], &[(site, 0)], 0, 256).is_err());
        }
        assert!(propose(&[0x5f, 0x5f, 0xf3], &[], &[(1, 0)], 0, 256).is_err());
        assert!(propose(&[0x5f, 0x5f, 0xf3], &[], &[], 0, 2).is_err());
        assert!(propose(&[0x5f, 0x5f, 0xf3], &[1; 256], &[(1, 0)], 0, 256).is_err());
        let mut too_deep = vec![0x5f; 1025];
        too_deep.push(0xf3);
        assert!(propose(&too_deep, &[], &[], 0, 4096).is_err());
    }

    #[test]
    fn continuation_bubbles_the_actual_revert_data() {
        let mut code = vec![];
        for _ in 0..128 {
            code.extend([0x5b, 0x5f, 0x50]);
        }
        code.extend([
            0x36, 0x61, 0x01, 0x88, 0x57, 0x5f, 0x5f, 0xf3, 0x5b, 0x60, 0x42, 0x5f, 0x52, 0x60, 1,
            0x60, 31, 0xfd,
        ]);
        let accounts = propose(&code, &[], &[], 32, 160).unwrap();
        assert!(accounts.pages.len() >= 3);
        let deployed = world(&accounts);
        assert_eq!(deployed.call(&[]).error, None);
        let failed = deployed.call(&[1]);
        assert!(failed.reverted);
        assert_eq!(failed.output, [0x42]);
    }

    #[test]
    fn reads_pinned_table_after_data_split() {
        let input = [
            0x60, 32, 0x5f, 0x35, 0x61, 0, 14, 0x01, 0x5f, 0x39, 0x60, 32, 0x5f, 0xf3,
        ];
        let data: Vec<u8> = (1..=160).collect();
        let pages = propose(&input, &data, &[(5, 0)], 0, 200).unwrap();
        let w = world(&pages);
        let proof = evmrun::World::new(&pages.witness);
        assert!(proof
            .call(&U256::from(160).to_be_bytes::<32>())
            .error
            .is_some());
        for off in [0, 12, 102, 159] {
            let out = w.call(&U256::from(off).to_be_bytes::<32>());
            let expected: Vec<u8> = data
                .iter()
                .copied()
                .chain(std::iter::repeat(0))
                .skip(off)
                .take(32)
                .collect();
            assert_eq!(out.output, expected);
            let checked = proof.call(&U256::from(off).to_be_bytes::<32>());
            assert_eq!(checked.error, None);
            assert_eq!(checked.output, expected);
        }
    }

    #[test]
    fn flat_writes_check_the_last_byte_of_the_prefix() {
        for op in [0x52, 0x37] {
            let mut code = vec![];
            if op == 0x37 {
                code.extend([0x60, 32, 0x35]); // copy length
            }
            code.extend([0x5f, 0x5f, 0x35, op, 0x60, 64, 0x5f, 0xf3]);
            let accounts = propose(&code, &[], &[], 64, 256).unwrap();
            assert_eq!(accounts.pages[0].code, code);
            let flat = evmrun::World::new(&accounts.witness);
            let page = world(&accounts);
            for (dst, len) in [(0, 0), (32, 32), (33, 32), (32, 33)] {
                let cd = [dst, len]
                    .map(|v| U256::from(v).to_be_bytes::<32>())
                    .concat();
                let result = flat.call(&cd);
                let valid = dst <= 32 && (op != 0x37 || len <= 32);
                assert_eq!(result.error.is_none(), valid);
                if valid {
                    assert_eq!(result.output, page.call(&cd).output);
                }
            }
        }
        assert!(propose(&[0x5f, 0x60, 1, 0x52, 0x5f, 0x5f, 0xf3], &[], &[], 32, 256).is_err());
    }

    #[test]
    fn audit_uses_the_largest_prefix_even_when_the_next_frame_shrinks() {
        let last = vec![0x60, 0xfa, 0x5f, 0xf3];
        let mut middle = Vec::new();
        transfer(&mut middle, 160, 64, 1, address(&last).unwrap());
        let mut root = Vec::new();
        transfer(&mut root, 0, 64, 3, address(&middle).unwrap());
        let accounts = [middle, last, vec![0, 0xfa]];
        assert_eq!(Accounts::largest_prefix(&root, &accounts).unwrap(), 160);
        // Changing just the addend would report a different bound.
        let add = root.windows(4).position(|w| w == [160, 0x01, 0x5f, 0x73]).unwrap();
        root[add] = 128;
        assert!(Accounts::largest_prefix(&root, &accounts).is_err());
    }

    #[test]
    fn stack_memory_and_calldata_cross_multiple_accounts() {
        let mut code = vec![0x5f, 0x35, 0x5f, 0x52, 0x36];
        for i in 0..96 {
            code.extend([0x5b, 0x60, i, 0x01]);
        }
        code.extend([
            0x60, 32, 0x35, 0x01, 0x5f, 0x51, 0x01, 0x5f, 0x52, 0x60, 32, 0x5f, 0xf3,
        ]);
        let accounts = propose(&code, &[], &[], 32, 160).unwrap();
        assert!(accounts.pages.len() >= 3);
        let mut children: Vec<_> = accounts.pages.iter().skip(1).map(|p| p.code.clone()).collect();
        children.push(vec![0, 0xfa]); // STATICCALL in ROM is data.
        let root = &accounts.pages[0].code;
        assert_eq!(Accounts::largest_prefix(root, &children).unwrap(), 64);
        assert_eq!(Accounts::largest_prefix(root, &children).unwrap(),
            accounts.pages.iter().map(|p| p.input).max().unwrap());
        children[0][0] ^= 1;
        assert!(Accounts::largest_prefix(root, &children).is_err());
        assert!(Accounts::largest_prefix(root, &[]).is_err());
        let w = world(&accounts);
        let flat = evmrun::World::new(&code);
        for input in [vec![], vec![3; 12], vec![5; 40], vec![8; 70]] {
            let out = w.call(&input);
            assert_eq!(out.error, None);
            assert_eq!(out.output, flat.call(&input).output);
        }
    }
}
