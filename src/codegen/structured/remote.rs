//! Split a pure ordered frame at boundaries through which every successful
//! path passes. Instruction order in the object is not execution order:
//! the body of a loop can follow the entire continuation. Work on edges,
//! and charge shared failure paths to each account that can reach them.
mod procedure;
mod upgrades;
use super::{depth, Structured};
use super::{Heat, Options};
pub use procedure::{Placement, Procedure};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use upgrades::{Totals, Upgrades};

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
#[derive(Clone, Debug)]
pub struct Page {
    pub entry: usize,
    pub input: usize,
    pub code: Vec<u8>,
    pub locations: BTreeMap<usize, usize>,
    local: BTreeSet<usize>,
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
    /// Additional execution cost relative to the flat frame, excluding cold accesses.
    pub overhead: u64,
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

impl Accounts {
    /// Propose a bound for the satellite relay proof. Lean decodes the
    /// image again and checks every jump and the data boundary itself.
    pub fn page_data_boundary(code: &[u8]) -> Option<usize> {
        let mut pc = 0;
        while pc < code.len() {
            if code[pc] == 0xfe {
                return Some(pc);
            }
            pc = next(code, pc).ok()?;
        }
        None
    }

    /// Recover the exact calldata premise from the deployed transfer sites.
    /// Skip PUSH data and STOP-prefixed ROM. Every executable successor must
    /// be the next CREATE2 account, and the last one must make no transfer.
    pub fn largest_prefix(root: &[u8], accounts: &[Vec<u8>]) -> Result<usize, String> {
        let pages = accounts.partition_point(|code| code.first() != Some(&0));
        if accounts[pages..]
            .iter()
            .any(|code| code.first() != Some(&0))
        {
            return Err("expected all ROM after the executable pages".into());
        }
        let mut largest = 0;
        let mut prefix = 0;
        for (index, code) in std::iter::once(root)
            .chain(accounts[..pages].iter().map(Vec::as_slice))
            .enumerate()
        {
            let mut pc = 0;
            let mut call = None;
            let mut addend = None;
            let mut data = code.len();
            let mut prev = None;
            let mut dests = BTreeSet::new();
            let mut jumps = Vec::new();
            while pc < code.len() {
                if code[pc] == 0xfe {
                    // The first local CODECOPY must name the byte after
                    // the separator. No fallthrough or jump may enter it.
                    if pc + 1 != data
                        || data == code.len()
                        || !prev.is_some_and(|p: usize| matches!(code[p], 0x56 | 0xf3 | 0xfd))
                    {
                        return Err("invalid packed data boundary".into());
                    }
                    break;
                }
                let end = next(code, pc)?;
                if code[pc] == 0x61 && code[end..].starts_with(&[0x01, 0x5f, 0x39]) {
                    let off = usize::from(u16::from_be_bytes([code[pc + 1], code[pc + 2]]));
                    if off.checked_add(32).is_none_or(|last| last > code.len()) {
                        return Err("packed table outside page".into());
                    }
                    data = data.min(off);
                }
                if data != code.len() && end >= data {
                    return Err("packed table overlaps code".into());
                }
                match code[pc] {
                    0x5b => {
                        dests.insert(pc);
                    }
                    0x56 | 0x57 => {
                        let Some(p) = prev.filter(|&p| code[p] == 0x61) else {
                            return Err("indirect packed jump".into());
                        };
                        jumps.push(usize::from(u16::from_be_bytes([code[p + 1], code[p + 2]])));
                    }
                    _ => {}
                }
                prev = Some(pc);
                if matches!(code[pc], 0x60..=0x64) && code[end..].starts_with(&[0x01, 0x5f, 0x73]) {
                    let n = code[pc + 1..end]
                        .iter()
                        .fold(0usize, |a, b| a * 256 + usize::from(*b));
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
                    if call.is_some()
                        || n == 0
                        || n % 32 != 0
                        || !code[..start].ends_with(&expected)
                        || pc != end + 25
                        || code[end + 3..end + 23] != address(child)?[..]
                        || code[end + 23..pc] != [0x5f, 0x19]
                    {
                        return Err("unexpected packed transfer".into());
                    }
                    call = Some(n);
                }
                pc = end;
            }
            if jumps.iter().any(|pc| !dests.contains(pc)) {
                return Err("packed jump outside executable code".into());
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

#[derive(Clone, Copy)]
struct Table {
    addr: Address,
    off: usize,
    base: usize,
}

type Tables = BTreeMap<usize, Table>;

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
            at.insert(
                off,
                Table {
                    addr,
                    off: 1 + off - first,
                    base: off,
                },
            );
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
    data: &'a [u8],
    extents: BTreeMap<usize, usize>,
    short: BTreeMap<usize, Vec<u8>>,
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

pub(super) fn compact_width(value: U256) -> usize {
    let direct = push_bytes(value);
    short_literal(&direct[1..]).map_or(direct.len(), |form| form.len())
}

impl Packing<'_> {
    // Only compact encodings determine the cuts. Address operands
    // have fixed width, so the final backward pass can link them later.
    fn partition(
        &self,
        mut starts: &[usize],
        cap: usize,
        count: usize,
    ) -> Result<Option<Vec<Page>>, String> {
        let mut pages = Vec::new();
        let mut stop = None;
        while !starts.is_empty() {
            if pages.len() == count {
                return Ok(None);
            }
            let mut best = None;
            for (i, &entry) in starts.iter().enumerate().rev() {
                if let Some(page) = self.page(entry, stop, Address::ZERO, cap, None)? {
                    best = Some((i, page));
                } else if best.is_some() {
                    break;
                }
            }
            let Some((i, page)) = best else {
                return Ok(None);
            };
            stop = Some(page.entry);
            pages.push(page);
            starts = &starts[..i];
        }
        pages.reverse();
        Ok(Some(pages))
    }

    // Lower the cap once for each page count. When the largest
    // indivisible region fixes the cap, the greedy count can skip P+1.
    fn balanced(
        &self,
        starts: &[usize],
        limit: usize,
    ) -> Result<(Vec<Page>, Option<Vec<Page>>), String> {
        let mut best = self
            .partition(starts, limit, usize::MAX)?
            .ok_or("no complete ordered region fits")?;
        let count = best.len();
        let mut hi = limit;
        if count > 1 {
            let mut lo = 0;
            while lo + 1 < hi {
                let cap = (hi + lo) / 2;
                match self.partition(starts, cap, count)? {
                    Some(pages) if pages.len() == count => {
                        best = pages;
                        hi = cap;
                    }
                    _ => lo = cap,
                }
            }
        } else {
            hi = best[0].code.len();
        }
        let mut extra = None;
        if starts.len() > count && !(self.tables.is_empty() && self.short.is_empty()) {
            let mut lo = 0;
            while lo + 1 < hi {
                let cap = (hi + lo) / 2;
                match self.partition(starts, cap, count + 1) {
                    Ok(Some(pages)) => {
                        if pages.len() == count + 1 {
                            extra = Some(pages);
                        }
                        hi = cap;
                    }
                    _ => lo = cap,
                }
            }
            if extra.is_none() {
                extra = self.split_largest(starts, &best, limit);
            }
        }
        Ok((best, extra))
    }

    // Try the middle boundary of each splittable page, largest first.
    // Rebuild only the two halves. Backward linking handles their callers.
    fn split_largest(&self, starts: &[usize], pages: &[Page], limit: usize) -> Option<Vec<Page>> {
        let mut order: Vec<_> = (0..pages.len()).collect();
        order.sort_by_key(|&i| std::cmp::Reverse(pages[i].code.len()));
        for i in order {
            let start = pages[i].entry;
            let end = pages.get(i + 1).map(|page| page.entry);
            let from = starts.iter().position(|&p| p == start)?;
            let to = end
                .and_then(|e| starts.iter().position(|&p| p == e))
                .unwrap_or(starts.len());
            if to <= from + 1 {
                continue;
            }
            let mid = starts[(from + to) / 2];
            let Ok(Some(left)) = self.page(start, Some(mid), Address::ZERO, limit, None) else {
                continue;
            };
            let Ok(Some(right)) = self.page(mid, end, Address::ZERO, limit, None) else {
                continue;
            };
            let mut split = pages.to_vec();
            split.splice(i..=i, [left, right]);
            return Some(split);
        }
        None
    }

    fn page(
        &self,
        entry: usize,
        stop: Option<usize>,
        to: Address,
        limit: usize,
        picks: Option<&Upgrades>,
    ) -> Result<Option<Page>, String> {
        let g = &self.graph;
        let live = g.reach(entry, stop);
        let compact;
        let picks = match picks {
            Some(picks) => picks,
            None => {
                compact = self.compact(&live);
                &compact
            }
        };
        let mut code = vec![];
        let mut locations = BTreeMap::new();
        let mut blocks = vec![];
        let mut jumps = vec![];
        let mut patches = BTreeMap::<usize, Vec<usize>>::new();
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
            if self.code[entry] != 0x5b {
                return Ok(None);
            }
            jumps.push((code.len() + 1, entry));
            code.extend([0x61, 0, 0, 0x56]);
        }
        for start in live {
            let block = &g.blocks[&start];
            let height =
                (block.returns || block.edges().next().is_some()).then(|| g.heights[&start]);
            blocks.push((start, block.end, code.len(), height));
            let mut pc = start;
            while pc < block.end {
                if code.len() > limit {
                    return Ok(None);
                }
                locations.insert(pc, code.len());
                let op = self.code[pc];
                let end = next(self.code, pc)?;
                if let Some(t) = self.tables.get(&pc) {
                    if self.code.get(end..end + 3) != Some(&[0x01, 0x5f, 0x39]) {
                        return Err("unexpected ordered table read".into());
                    }
                    if picks.local.contains(&t.base) {
                        patches.entry(t.base).or_default().push(code.len() + 1);
                        code.extend([0x61, 0, 0, 0x01, 0x5f, 0x39]);
                    } else {
                        push(&mut code, t.off);
                        code.extend([0x01, 0x5f, 0x73]);
                        code.extend(t.addr.as_slice());
                        code.push(0x3c);
                    }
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
                        0x68..=0x7f if !picks.plain.contains(&pc) => code.extend_from_slice(
                            self.short
                                .get(&pc)
                                .map_or(&self.code[pc..end], Vec::as_slice),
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
        if !patches.is_empty() {
            code.push(0xfe); // invalid opcode separates executable bytes from table data
            for (base, sites) in patches {
                let off = u16::try_from(code.len()).map_err(|_| "page table offset overflow")?;
                for at in sites {
                    code[at..at + 2].copy_from_slice(&off.to_be_bytes());
                }
                let end = base + self.extents[&base];
                code.extend_from_slice(&self.data[base..end.min(self.data.len())]);
                code.resize(code.len() + end.saturating_sub(self.data.len()), 0);
            }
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
            local: picks.local.clone(),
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
                        mem.checked_sub(if code[pc] == 0x37 { copy } else { 32 })
                            .ok_or("short write prefix")?,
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
    heat: &Heat,
    opt: &Options,
    calldata: usize,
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
    let mut end = data.len();
    let mut extents = BTreeMap::new();
    for base in refs
        .iter()
        .map(|r| r.1)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .rev()
    {
        extents.insert(base, end - base + 31);
        end = base;
    }
    let mut short = BTreeMap::new();
    let mut pc = 0;
    while pc < code.len() {
        let after = next(code, pc)?;
        if let Some(form) = short_literal(&code[pc + 1..after]) {
            short.insert(pc, form);
        }
        pc = after;
    }
    let packing = Packing {
        graph,
        code,
        mem,
        tables,
        data,
        extents,
        short,
    };
    let freq = packing.graph.frequencies(heat);
    let (pages, extra) = packing.balanced(&starts, limit)?;
    let link = |mut pages: Vec<Page>| -> Result<_, String> {
        let mut totals = Totals::default();
        let mut to = Address::ZERO;
        let mut stop = None;
        for page in pages.iter_mut().rev() {
            let picks = packing.choose(page, limit, &freq, opt, &mut totals)?;
            *page = packing
                .page(page.entry, stop, to, limit, Some(&picks))?
                .ok_or("upgrades exceeded page budget")?;
            to = address(&page.code)?;
            stop = Some(page.entry);
        }
        for (i, page) in pages.iter().skip(1).enumerate() {
            totals.overhead = totals.overhead.saturating_add(upgrades::forwarding(
                mem,
                page.input,
                calldata,
                i == 0,
            ));
        }
        let mut tables = Vec::new();
        for image in &images {
            if totals.external.contains(&address(image)?) {
                tables.push(image.clone());
            }
        }
        let accounts = Accounts {
            base: mem,
            witness: vec![],
            pages,
            tables,
            overhead: totals.overhead,
        };
        // The flat frame cost is common to both candidates.
        let (gas, bytes) = accounts.packed_cost(0);
        let price = if opt.small {
            bytes as u128
        } else {
            super::Objective::gas(opt).total(bytes, 1, gas.into())
        };
        if std::env::var_os("TARN_TIME").is_some() {
            println!(
                "  [page price] {} pages, {bytes} bytes, {gas} extra gas, price {price}",
                accounts.pages.len()
            );
        }
        Ok((price, accounts, totals))
    };
    let mut best = link(pages)?;
    if let Some(more) = extra {
        if let Ok(candidate) = link(more) {
            if candidate.0 < best.0 {
                best = candidate;
            }
        }
    }
    let (_, mut accounts, totals) = best;
    if std::env::var_os("TARN_TIME").is_some() {
        println!("  [packing] {} pages, {}/{} literals restored, {} local tables, {} external accounts, {} extra gas",
            accounts.pages.len(), totals.plain, totals.shortened, totals.local, accounts.tables.len(), totals.overhead);
    }
    accounts.witness = witness(
        &packing.graph,
        code,
        data,
        refs,
        &mut accounts.pages,
        mem,
        copy,
    )?;
    Ok(accounts)
}

impl Accounts {
    /// The first access to a successor pays for a cold STATICCALL. Each
    /// ROM account's first EXTCODECOPY pays the cold minus warm difference.
    pub fn packed_cost(&self, frame: u64) -> (u64, usize) {
        let bytes = self.pages.iter().map(|p| p.code.len()).sum::<usize>()
            + self.tables.iter().map(Vec::len).sum::<usize>();
        let calls = (self.pages.len().saturating_sub(1) as u64).saturating_mul(2600);
        let cold = (self.tables.len() as u64).saturating_mul(2500);
        (
            frame
                .saturating_add(self.overhead)
                .saturating_add(calls)
                .saturating_add(cold),
            bytes,
        )
    }
}

impl Structured {
    pub fn remote_regions(
        &self,
        end: usize,
        opt: &Options,
        profile: Option<&super::HeatProfile>,
    ) -> Result<Accounts, String> {
        if self.objects
            || !self.calls.is_empty()
            || !self.rom.is_empty()
            || !self.external_rom.is_empty()
        {
            return Err("expected a local ordered frame".into());
        }
        let mem = end
            .max(self.memory_end)
            .max(self.top)
            .max(self.table_end)
            .checked_add(31)
            .ok_or("memory prefix overflow")?
            / 32
            * 32;
        let cases = profile.map(super::HeatProfile::cases).unwrap_or_default();
        let total = cases.iter().map(|(w, _, _)| u128::from(*w)).sum::<u128>();
        let calldata = cases
            .iter()
            .map(|(w, _, hex)| u128::from(*w) * (hex.len() / 2) as u128)
            .sum::<u128>()
            / total.max(1);
        let calldata = usize::try_from(calldata).map_err(|_| "calldata length overflow")?;
        pack_frame(
            &self.heat,
            opt,
            calldata,
            &self.linked()[..self.code.len()],
            &self.data,
            &self.refs,
            mem,
            opt.remote_copy,
            opt.witness_limit,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn propose(
        code: &[u8],
        data: &[u8],
        refs: &[(usize, usize)],
        mem: usize,
        limit: usize,
    ) -> Result<Accounts, String> {
        pack_frame(
            &Heat::default(),
            &Options::default(),
            0,
            code,
            data,
            refs,
            mem,
            32,
            limit,
        )
    }

    #[test]
    fn wide_copy_keeps_its_own_checked_ceiling() {
        let code = [0x5f, 0x35, 0x5f, 0x60, 32, 0x37, 0x60, 64, 0x5f, 0xf3];
        let pages = pack_frame(
            &Heat::default(),
            &Options::default(),
            0,
            &code,
            &[],
            &[],
            544,
            511,
            256,
        )
        .unwrap();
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
    fn balancing_spreads_slack_without_another_forward() {
        let mut code = [0x5b, 0x5f, 0x50].repeat(100);
        code.extend([0x5f, 0x5f, 0xf3]);
        let graph = Graph::read(&code).unwrap();
        let mut starts = vec![0];
        starts.extend(graph.candidates().unwrap());
        let packing = Packing {
            graph,
            code: &code,
            mem: 32,
            tables: Tables::new(),
            data: &[],
            extents: BTreeMap::new(),
            short: BTreeMap::new(),
        };
        let greedy = packing
            .partition(&starts, 220, usize::MAX)
            .unwrap()
            .unwrap();
        let (pages, _) = packing.balanced(&starts, 220).unwrap();
        assert_eq!(pages.len(), greedy.len());
        let peak = |pages: &[Page]| pages.iter().map(|p| p.code.len()).max().unwrap();
        assert!(peak(&pages) < peak(&greedy));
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
        let add = root
            .windows(4)
            .position(|w| w == [160, 0x01, 0x5f, 0x73])
            .unwrap();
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
        let mut children: Vec<_> = accounts
            .pages
            .iter()
            .skip(1)
            .map(|p| p.code.clone())
            .collect();
        children.push(vec![0, 0xfa]); // STATICCALL in ROM is data.
        let root = &accounts.pages[0].code;
        assert_eq!(Accounts::largest_prefix(root, &children).unwrap(), 64);
        assert_eq!(
            Accounts::largest_prefix(root, &children).unwrap(),
            accounts.pages.iter().map(|p| p.input).max().unwrap()
        );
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
    fn loop_heat(id: usize, header: usize, trips: u64) -> Heat {
        let mut heat = Heat::default();
        heat.heads.insert(
            id,
            crate::codegen::objective::LoopHeat {
                trips: Some(trips),
                parents: vec![],
                fork: id,
                header,
                body: None,
            },
        );
        heat
    }

    #[test]
    fn nested_latches_use_relocated_headers_and_leave_the_exit_cold() {
        let graph = Graph::read(&[
            0x5f, 0x50, 0x5b, 0x36, 0x60, 15, 0x57, 0x5b, 0x36, 0x60, 7, 0x57, 0x60, 2, 0x56, 0x5b,
            0x5f, 0x5f, 0xf3,
        ])
        .unwrap();
        let mut heat = loop_heat(41, 2, 5);
        heat.heads.extend(loop_heat(92, 7, 6).heads);
        assert_eq!(
            graph.frequencies(&heat),
            BTreeMap::from([(2, 5), (7, 30), (12, 5)])
        );
    }

    #[test]
    fn direct_push_pays_only_at_a_hot_site_with_room() {
        let mut code = vec![0x5b];
        code.extend(push_bytes((U256::from(3) << 120) + U256::from(1)));
        code.extend([0x50, 0x36, 0x61, 0, 0, 0x57, 0x5f, 0x5f, 0xf3]);
        let opt = Options {
            runs: 1,
            byte_gas: 10,
            ..Options::default()
        };
        let pack = |trips, limit| {
            pack_frame(
                &loop_heat(5, 0, trips),
                &opt,
                0,
                &code,
                &[],
                &[],
                32,
                0,
                limit,
            )
            .unwrap()
        };
        let cold = pack(1, code.len());
        assert_eq!(cold.overhead, 12);
        assert!(cold.pages[0].code.len() < code.len());
        let hot = pack(20, code.len());
        assert_eq!(hot.overhead, 0);
        assert_eq!(hot.pages[0].code[1], 0x6f);
        let tight = pack(20, code.len() - 1);
        assert_eq!(tight.pages.len(), 1);
        assert_eq!(tight.overhead, 240);
        assert_eq!(tight.pages[0].code, cold.pages[0].code);
    }

    #[test]
    fn restoring_one_saturated_literal_still_charges_the_other() {
        let mut code = vec![0x5b];
        for k in [3, 5] {
            code.extend(push_bytes((U256::from(k) << 120) + U256::ONE));
            code.push(0x50);
        }
        code.extend([0x36, 0x61, 0, 0, 0x57, 0x5f, 0x5f, 0xf3]);
        let opt = Options {
            runs: 1,
            byte_gas: 1,
            ..Options::default()
        };
        let pack = |limit| {
            pack_frame(
                &loop_heat(5, 0, u64::MAX),
                &opt,
                0,
                &code,
                &[],
                &[],
                32,
                0,
                limit,
            )
            .unwrap()
        };
        let tight = pack(code.len() - 1);
        assert_eq!(tight.pages.len(), 1);
        assert_eq!(
            tight.pages[0].code.iter().filter(|&&b| b == 0x6f).count(),
            1
        );
        assert_eq!(tight.overhead, u64::MAX);
        assert_eq!(pack(code.len()).overhead, 0);
    }

    #[test]
    fn another_page_has_to_pay_for_its_transfer() {
        let mut code = [0x5f, 0x50].repeat(70);
        let head = code.len();
        code.extend([0x5b, 0x60, 32, 0x5f, 0x61, 0, 0, 0x01, 0x5f, 0x39]);
        code.extend([0x36, 0x61, 0, head as u8, 0x57, 0x60, 32, 0x5f, 0xf3]);
        code[head + 6] = code.len() as u8;
        let opt = Options {
            runs: 100,
            byte_gas: 1,
            ..Options::default()
        };
        let pack = |trips| {
            pack_frame(
                &loop_heat(1, head, trips),
                &opt,
                0,
                &code,
                &[7; 90],
                &[(head + 5, 0)],
                32,
                0,
                220,
            )
            .unwrap()
        };
        let cold = pack(1);
        assert_eq!((cold.pages.len(), cold.tables.len()), (1, 1));
        let hot = pack(100);
        assert_eq!((hot.pages.len(), hot.tables.len()), (2, 0));
        assert!(hot.pages.iter().all(|p| p.code.len() <= 220));
        for layout in [&cold, &hot] {
            let result = world(layout).call(&[]);
            assert_eq!(result.error, None);
            assert_eq!(result.output, vec![7; 32]);
        }
    }

    #[test]
    fn compact_table_savings_fund_other_upgrades() {
        let mut code = [0x60, 32, 0x5f, 0x61, 0, 0, 0x01, 0x5f, 0x39].repeat(3);
        code.extend(push_bytes((U256::from(3) << 120) + U256::from(1)));
        code.extend([0x50, 0x60, 32, 0x5f, 0xf3]);
        let refs = [(4, 0), (13, 0), (22, 0)];
        for &(at, _) in &refs {
            code[at + 1] = code.len() as u8;
        }
        let pack = |len, limit, small| {
            let opt = Options {
                small,
                runs: 10,
                byte_gas: 1,
                ..Options::default()
            };
            pack_frame(
                &Heat::default(),
                &opt,
                0,
                &code,
                &vec![7; len],
                &refs,
                32,
                0,
                limit,
            )
            .unwrap()
        };
        // Three external reads cost 60 extra bytes. A single-byte table
        // uses 33 with padding and separator, freeing room for PUSH16.
        let hot = pack(1, code.len() + 33, false);
        assert_eq!(hot.pages[0].code.len(), code.len() + 33);
        assert_eq!(hot.pages[0].code[27], 0x6f);
        assert!(hot.tables.is_empty());
        assert_eq!(hot.overhead, 0);
        assert_eq!(
            world(&hot).call(&[]).output,
            evmrun::World::new(&hot.witness).call(&[]).output
        );
        // Exactly neutral, including the separator, even in size mode.
        let neutral = pack(28, code.len() + 60, true);
        assert!(neutral.tables.is_empty());
        assert_eq!(neutral.overhead, 12);
    }

    #[test]
    fn audit_decodes_only_sealed_page_code() {
        let code = [
            0x60, 32, 0x5f, 0x35, 0x61, 0, 14, 0x01, 0x5f, 0x39, 0x60, 32, 0x5f, 0xf3,
        ];
        let data = [0x5b, 0xfa, 0x7f, 0xfe, 0xfa];
        let opt = Options {
            byte_gas: 1,
            runs: 10,
            ..Options::default()
        };
        let a = pack_frame(
            &Heat::default(),
            &opt,
            0,
            &code,
            &data,
            &[(5, 0)],
            32,
            0,
            100,
        )
        .unwrap();
        let page = &a.pages[0].code;
        assert!(a.tables.is_empty());
        assert_eq!(Accounts::largest_prefix(page, &[]).unwrap(), 0);
        for n in 0..data.len() {
            let cd = U256::from(n).to_be_bytes::<32>();
            assert_eq!(
                world(&a).call(&cd).output,
                evmrun::World::new(&a.witness).call(&cd).output
            );
        }
        for at in [6, 13, 14] {
            let mut bad = page.clone();
            bad[at] ^= 1;
            assert!(Accounts::largest_prefix(&bad, &[]).is_err());
        }
        // A direct jump into the data would invalidate the separator.
        let mut bad = page.clone();
        bad[10..14].copy_from_slice(&[0x61, 0, 15, 0x56]);
        assert!(Accounts::largest_prefix(&bad, &[]).is_err());
    }
}
