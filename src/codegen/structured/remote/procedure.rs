//! A returning procedure has a local jump ABI and a closed STATICCALL ABI.
//! Only its parameters cross the account boundary. Keep the caller's stack
//! prefix and return address in the caller, above its live memory.
use super::super::wide;
use super::{address, depth, next, push, shift, size, Address, BTreeMap};
use crate::pack::CODE_LIMIT;

/// The child's private memory below the array remains available for
/// loop spills. Its address is independent of the caller's array base.
#[derive(Clone, Copy, Debug)]
struct Window {
    home: usize,
    bytes: usize,
}

impl Window {
    fn new(home: usize, bytes: usize) -> Result<Self, String> {
        if bytes == 0 || bytes % 32 != 0 || home.checked_add(bytes).is_none() {
            return Err("invalid procedure array window".into());
        }
        Ok(Self { home, bytes })
    }
}

/// A proposal for the checker. The locations relate instruction boundaries
/// of the original procedure to their deployed counterparts.
#[derive(Clone, Debug)]
pub struct Procedure {
    pub code: Vec<u8>,
    pub locations: BTreeMap<usize, usize>,
    pub args: usize,
    pub results: usize,
    pub calldata: bool,
    // A nonempty fixed array uses a single in-place byte window.
    // Neither its address nor its elements are scalar arguments.
    window: Option<Window>,
    sites: Vec<(usize, usize)>,
    heads: Vec<Vec<u32>>,
}

fn patch(code: &mut [u8], at: usize, label: usize) -> Result<(), String> {
    let label = u16::try_from(label).map_err(|_| "procedure destination exceeds PUSH2")?;
    code[at..at + 2].copy_from_slice(&label.to_be_bytes());
    Ok(())
}

impl Procedure {
    /// Local branches use the absolute addresses of the original frame.
    /// Parameter words and return words are in physical stack order.
    pub fn from_frame(
        body: &[u8],
        base: usize,
        args: usize,
        results: usize,
    ) -> Result<Self, String> {
        Self::relocate(body, base, args, results, None, None)
    }

    /// Keep the array at the address used when laying out the local
    /// frame. The caller passes exactly the argument bytes.
    pub fn from_array(body: &[u8], base: usize, home: usize, count: usize) -> Result<Self, String> {
        Self::array_frame(body, base, home, count, 0)
    }

    /// The result overwrites only the array. Scalar inputs follow the
    /// last array word and are consumed on entry.
    pub fn array_frame(body: &[u8], base: usize, home: usize, count: usize, args: usize) -> Result<Self, String> {
        let bytes = count.checked_mul(32).ok_or("invalid array size")?;
        Self::relocate(body, base, args, 0, Some(Window::new(home, bytes)?), None)
    }

    /// A scheduled region owns its tables. Relocate only the recorded
    /// operands after the child wrapper and branches have their final widths.
    pub(crate) fn region(unit: &super::Structured, sites: &[(usize, usize)], home: usize, count: usize, args: usize) -> Result<Self, String> {
        if unit.objects || !unit.calls.is_empty() || !unit.rom.is_empty() || !unit.external_rom.is_empty() {
            return Err("expected a standalone array region".into());
        }
        let bytes = count.checked_mul(32).ok_or("invalid array size")?;
        // The local buffer checker verifies both table reads and zero
        // fills past the end of the deployed runtime. Only tables relocate.
        let mut labels = unit.jumps.clone();
        labels.extend_from_slice(&unit.thin);
        labels.sort_unstable();
        let mut child = Self::relocate(&unit.code, 0, args, 0, Some(Window::new(home, bytes)?), Some((&labels, sites)))?;
        let end = child.code.len();
        if end + unit.data.len() > CODE_LIMIT { return Err("array procedure exceeds account limit".into()); }
        for &(at, offset) in &unit.refs {
            let before = at.checked_sub(1).ok_or("invalid data reference")?;
            let site = child.locations.get(&before).ok_or("non-instruction data reference")?;
            if offset >= unit.data.len() { return Err("nonlocal data reference".into()); }
            wide::patch(&mut child.code, site+1, end+offset)?;
        }
        child.code.extend(&unit.data);
        child.heads.clone_from(&unit.head_stacks);
        Ok(child)
    }

    fn array_bytes(&self) -> usize {
        self.window.map_or(0, |w| w.bytes)
    }

    fn input_bytes(&self) -> usize {
        self.array_bytes() + 32 * self.args
    }

    fn relocate(
        body: &[u8],
        base: usize,
        args: usize,
        results: usize,
        window: Option<Window>,
        schedule: Option<(&[usize], &[(usize, usize)])>,
    ) -> Result<Self, String> {
        if body.first() != Some(&0x5b) || args > 1023 || results > 1023 || body.len() > CODE_LIMIT {
            return Err("invalid procedure frame".into());
        }
        let array_bytes = window.map_or(0, |a| a.bytes);
        let prefix = array_bytes.checked_add(32 * args).ok_or("procedure input overflow")?;
        let shared = schedule.filter(|(_, sites)| !sites.is_empty());
        let mut code = Vec::new();
        if let Some(array) = window {
            push(&mut code, array.bytes);
            code.push(0x5f);
            push(&mut code, array.home);
            code.push(0x37);
        }
        for j in (0..args).rev() {
            push(&mut code, array_bytes + 32 * j);
            code.push(0x35);
        }
        let end = code.len() + 1;
        code.extend([0x61, 0, 0]);
        let mut locations = BTreeMap::new();
        let mut frames = BTreeMap::new();
        let mut jumps = Vec::new();
        let mut previous = None;
        let mut pc = 0;
        let mut calldata = false;
        while pc < body.len() {
            let op = body[pc];
            let after = next(body, pc)?;
            let at = code.len();
            locations.insert(pc, at);
            match op {
                // The outliner records return labels as well as branch
                // targets. Both move when a calldata operand expands.
                0x60 | 0x61 if shared.is_some_and(|(xs, _)| xs.binary_search(&(pc + 1)).is_ok()) => {
                    let target = literal(body, pc)?;
                    jumps.push((at + 1, target));
                    code.extend([0x61, 0, 0]);
                }
                0x56 | 0x57 if shared.is_some() => code.push(op),
                0x01..=0x0b | 0x10..=0x1e | 0x50 | 0x5b | 0x5f..=0x9f | 0xfd => {
                    code.extend(&body[pc..after])
                }
                0x20 | 0x51 | 0x52 if window.is_some() => code.push(op),
                0x39 if schedule.is_some() => code.push(op),
                0x35 => {
                    calldata = true;
                    // A literal offset can be relocated at compile time.
                    // Dynamic offsets still saturate on word overflow.
                    let adjusted = previous.and_then(|p| {
                        Some((p, literal(body, p).ok()?.checked_add(prefix)?))
                    });
                    if let Some((p, off)) = adjusted {
                        code.truncate(locations[&p]);
                        push(&mut code, off);
                        locations.insert(pc, code.len());
                    } else if prefix != 0 {
                        shift(&mut code, prefix);
                    }
                    code.push(op);
                }
                0x36 => {
                    calldata = true;
                    size(&mut code, prefix);
                }
                0x56 | 0x57 => {
                    if let Some(p) = previous.filter(|&p| matches!(body[p], 0x60..=0x62)) {
                        let dest = body[p + 1..pc]
                            .iter()
                            .fold(0usize, |v, &b| v * 256 + b as usize);
                        let to = dest.checked_sub(base).ok_or("branch leaves procedure")?;
                        if body.get(to) != Some(&0x5b) {
                            return Err("invalid procedure branch".into());
                        }
                        code.truncate(locations[&p]);
                        jumps.push((code.len() + 1, to));
                        code.extend([0x61, 0, 0]);
                        locations.insert(pc, code.len());
                        frames.insert(pc, to);
                    } else if op == 0x57 {
                        return Err("indirect procedure branch".into());
                    }
                    code.push(op);
                }
                _ => return Err(format!("procedure depends on caller context at {pc}")),
            }
            previous = Some(pc);
            pc = after;
        }
        for (at, to) in jumps {
            patch(
                &mut code,
                at,
                *locations.get(&to).ok_or("branch into push data")?,
            )?;
        }
        if shared.is_none() {
            Self::check_frame(body, &frames, args, results, prefix)?;
        }
        let done = code.len();
        patch(&mut code, end, done)?;
        code.push(0x5b);
        for j in 0..results {
            push(&mut code, 32 * j);
            code.push(0x52);
        }
        push(&mut code, window.map_or(32 * results, |a| a.bytes));
        push(&mut code, window.map_or(0, |a| a.home));
        code.push(0xf3);
        if code.len() > CODE_LIMIT {
            return Err("procedure exceeds account limit".into());
        }
        let mut sites = Vec::new();
        if let Some((_, original)) = shared {
            for &(pc, depth) in original {
                let at = locations.get(&pc).ok_or("invalid shared site")?;
                sites.push((*at, depth));
            }
            depth::shared(&code, &sites).map_err(|e| format!("child stack: {e:?}"))?;
        }
        Ok(Self {
            code,
            sites,
            heads: Vec::new(),
            locations,
            args,
            results,
            calldata,
            window,
        })
    }

    fn check_frame(body: &[u8], frames: &BTreeMap<usize, usize>, args: usize, results: usize, prefix: usize) -> Result<(), String> {
        let mut todo = vec![(
            0,
            depth::Frame {
                height: args + 1,
                above: 0,
            },
        )];
        let mut visited = BTreeMap::new();
        let mut returns = false;
        while let Some((pc, mut frame)) = todo.pop() {
            if let Some(old) = visited.insert(pc, frame) {
                if old != frame {
                    return Err("inconsistent procedure join".into());
                }
                continue;
            }
            let op = *body.get(pc).ok_or("fallthrough from procedure")?;
            if op == 0x56 && !frames.contains_key(&pc) {
                if frame.above != 0 || frame.height != results + 1 {
                    return Err("procedure return does not match signature".into());
                }
                returns = true;
                continue;
            }
            if op == 0x35 && prefix != 0 && frame.height > 1022 {
                return Err("no stack room to shift procedure offset".into());
            }
            frame.step(op).map_err(|why| format!("{why} at {pc} ({op:#x}, {args} args)"))?;
            if let Some(&to) = frames.get(&pc) {
                todo.push((to, frame));
            }
            if !matches!(op, 0x56 | 0xfd) {
                todo.push((next(body, pc)?, frame));
            }
        }
        if !returns {
            return Err("procedure has no return".into());
        }
        Ok(())
    }

    pub fn address(&self) -> Result<Address, String> {
        address(&self.code)
    }

    /// The extra calldata bound only applies when the original input is
    /// appended. A word-only procedure accepts the ordinary padded call.
    pub fn prefix(&self) -> usize {
        if self.calldata {
            self.input_bytes()
        } else {
            0
        }
    }

    /// Replace the entry JUMPDEST at `pc` with a returning call. The
    /// scalar scratch window starts beyond all live memory. An array
    /// window starts at the argument and owns all space above it.
    pub fn stub(&self, pc: usize, scratch: usize) -> Result<Vec<u8>, String> {
        self.send(pc, scratch, false)
    }

    fn send(&self, pc: usize, scratch: usize, reuse: bool) -> Result<Vec<u8>, String> {
        let input = self.input_bytes();
        let output = self.window.map_or(32 * self.results, |a| a.bytes);
        scratch
            .checked_add(input.max(output))
            .ok_or("procedure scratch overflow")?;
        let mut code = vec![0x5b];
        for j in 0..self.args {
            code.push(0x90);
            push(&mut code, scratch + self.array_bytes() + 32 * j);
            code.push(0x52);
        }
        if self.calldata && !reuse {
            code.extend([0x36, 0x5f]);
            push(&mut code, scratch + input);
            code.push(0x37);
        }
        push(&mut code, output);
        push(&mut code, scratch);
        push(&mut code, input);
        if self.calldata {
            code.extend([0x36, 0x01]);
        }
        push(&mut code, scratch);
        code.push(0x73);
        code.extend(self.address()?.as_slice());
        code.extend([0x5f, 0x19, 0xfa]);
        let ok = code.len() + 1;
        code.extend([0x61, 0, 0, 0x57, 0x3d, 0x5f, 0x5f, 0x3e, 0x3d, 0x5f, 0xfd]);
        let success = pc.checked_add(code.len()).ok_or("procedure pc overflow")?;
        patch(&mut code, ok, success)?;
        code.push(0x5b);
        for j in (0..self.results).rev() {
            push(&mut code, scratch + 32 * j);
            code.extend([0x51, 0x90]);
        }
        code.push(0x56);
        Ok(code)
    }
}

type ArrayInterval = (u32, usize, usize, Vec<u32>);

/// The next call can reuse the suffix only at the exact end of this
/// source interval, on the same buffer and at the same byte offset.
#[derive(Default)]
pub(super) struct Suffix(Option<(u32, usize, usize)>);

impl Suffix {
    pub(super) fn advance(&mut self, p: &Procedure, fill: u32, skip: usize, steps: usize) -> bool {
        let reuse = p.calldata && self.0 == Some((fill, skip, p.input_bytes()));
        self.0 = if p.calldata {
            skip.checked_add(steps).map(|end| (fill, end, p.input_bytes()))
        } else { None };
        reuse
    }
}


/// Complete procedure placements keyed by the entry PC in the original
/// checked layout. All remaining instructions retain their original order.
pub struct Placement {
    pub root: Vec<u8>,
    pub procedures: BTreeMap<usize, Procedure>,
    pub scratch: usize,
    pub locations: BTreeMap<usize, usize>,
    // Source fill, skipped steps and complete steps in the open buffer.
    intervals: BTreeMap<usize, ArrayInterval>,
    local: Vec<(usize, usize)>,
}

/// A word-sized literal in a generated call wrapper. Decode only on
/// instruction boundaries, including PUSH0 for an empty input.
fn literal(code: &[u8], at: usize) -> Result<usize, String> {
    let end = next(code, at)?;
    if !(0x5f..=0x67).contains(&code[at]) {
        return Err("expected procedure wrapper literal".into());
    }
    code[at + 1..end].iter().try_fold(0usize, |v, b| {
        v.checked_mul(256)
            .and_then(|x| x.checked_add(usize::from(*b)))
            .ok_or_else(|| "procedure literal overflow".into())
    })
}

impl Procedure {
    /// Reconstruct the ABI without consulting the optimizer's frame plan.
    /// The proof checks the body. The audit needs its exact input prefix,
    /// including whether any instruction reads the original calldata.
    fn deployed(code: &[u8]) -> Result<Self, String> {
        let mut pc = 0;
        // The copy operand is an array length only for this exact
        // prologue. Scalar loads must continue to use descending slots.
        let first = next(code, 0)?;
        let window = if code.get(first) == Some(&0x5f) {
            let home = literal(code, first + 1)?;
            let copy = next(code, first + 1)?;
            if code.get(copy) != Some(&0x37) {
                return Err("invalid procedure array copy".into());
            }
            pc = copy + 1;
            Some(Window::new(home, literal(code, 0)?)?)
        } else {
            None
        };
        let mut slots = Vec::new();
        let back = loop {
            let value = literal(code, pc)?;
            let after = next(code, pc)?;
            if code.get(after) == Some(&0x35) {
                slots.push(value);
                pc = after + 1;
                continue;
            }
            if code[pc] != 0x61 || code.get(after) != Some(&0x5b) {
                return Err("invalid procedure prologue".into());
            }
            pc = after;
            break value;
        };
        let args = slots.len();
        let bytes = window.map_or(0, |w| w.bytes);
        if args > 1023 || bytes.checked_add(32 * args).is_none()
            || slots.iter().rev().copied().ne((0..args).map(|i| bytes + i * 32)) {
            return Err("invalid procedure arguments".into());
        }
        let mut calldata = false;
        let mut reads_data = false;
        while pc < back {
            let end = next(code, pc)?;
            match code[pc] {
                0x35 | 0x36 => calldata = true,
                0x20 | 0x51 | 0x52 if window.is_some() => {}
                0x39 if window.is_some() => reads_data = true,
                0x01..=0x0b | 0x10..=0x1e | 0x50 | 0x56 | 0x57 | 0x5b | 0x5f..=0x9f | 0xfd => {}
                _ => return Err("unexpected instruction in procedure body".into()),
            }
            pc = end;
        }
        if pc != back || code.get(back) != Some(&0x5b) {
            return Err("invalid procedure return label".into());
        }
        let mut results = 0;
        pc += 1;
        loop {
            if literal(code, pc)? != window.map_or(results * 32, |a| a.bytes) {
                return Err("invalid procedure result offset".into());
            }
            pc = next(code, pc)?;
            if let Some(array) = window {
                let ret = next(code, pc)?;
                if literal(code, pc)? != array.home || code.get(ret) != Some(&0xf3)
                    || !reads_data && ret + 1 != code.len() {
                    return Err("invalid procedure array return".into());
                }
                break;
            }
            if code[pc..] == [0x5f, 0xf3] {
                break;
            }
            if code.get(pc) != Some(&0x52) || results == 1023 {
                return Err("invalid procedure epilogue".into());
            }
            results += 1;
            pc += 1;
        }
        Ok(Self {
            code: code.to_vec(),
            sites: Vec::new(),
            heads: Vec::new(),
            locations: BTreeMap::new(),
            args,
            results,
            calldata,
            window,
        })
    }
}

// Block placement can move the continuation away from the JUMP.
// A byte of a PUSH2 operand can itself look like a PUSH1 opcode.
fn array_continuation(code: &[u8], jumps: &[usize], thin: &[usize], entry: usize) -> Option<usize> {
    let end = entry.checked_sub(1)?;
    let short = end.checked_sub(1)?;
    let target = if thin.contains(&short) {
        if code.get(short.checked_sub(1)?) != Some(&0x60) { return None; }
        usize::from(*code.get(short)?)
    } else {
        let pos = end.checked_sub(2)?;
        if !jumps.contains(&pos) { return None; }
        let (target, next) = wide::target(code, pos)?;
        if next != end { return None; }
        target
    };
    (code.get(target) == Some(&0x5b)).then_some(target)
}

impl Placement {
    /// All cuts are on the outer spine. A successful call pays for
    /// each boundary once, including expansion in the child's fresh memory.
    fn crossing(&self, data: usize) -> u128 {
        let mut suffix = Suffix::default();
        self.procedures.iter().map(|(start,p)| {
            let reuse = self.intervals.get(start).is_some_and(|&(fill,skip,steps,_)|
                suffix.advance(p, fill, skip, steps));
            let words = p.array_bytes() / 32;
            let copy = if p.calldata && !reuse { 3 + 3 * data.div_ceil(32) } else { 0 };
            let window = p.window.map_or(0, |w| (w.home + w.bytes).div_ceil(32));
            let expand = crate::codegen::ops::memory_gas(window as u64);
            (2600 + copy + 3 * words + 15 * p.args) as u128 + u128::from(expand)
        }).sum()
    }

    /// Measure heat on the fitted accounts, where indirect jumps count
    /// calls to shared bodies. Without an explicit workload, use the
    /// outliner's estimate including the moves each body requires.
    pub(in crate::codegen::structured) fn price(&self, opt: &super::super::Options,
        work: u128, cases: &[(u64, String, String)]) -> u128 {
        use super::super::{Objective, outline::THERE_AND_BACK};
        let bytes = self.root.len() + self.procedures.values().map(|p| p.code.len()).sum::<usize>();
        let objective = Objective::gas(opt).at(opt.byte_gas.min(crate::codegen::OSAKA_BYTE).into());
        let mut calls = 0u64;
        let mut gas = 0u128;
        for (weight, value, data) in cases {
            if *weight == 0 || !data.bytes().all(|b| b.is_ascii_hexdigit()) { continue; }
            let Ok(value) = value.parse::<super::U256>() else { continue };
            if value > super::U256::MAX >> 1 { continue; }
            let data = evmrun::from_hex(data);
            let mut world = evmrun::World::new(&self.root).sending(value);
            if !world.affords(&data) { continue; }
            for child in self.procedures.values() {
                let Ok(address) = child.address() else { return u128::MAX };
                world.deploy(address, &child.code);
            }
            let (out, trace) = world.profile(&data);
            if trace.starved { return u128::MAX; }
            if out.error.is_some() { continue; }
            let cost = u128::from(trace.returns) * u128::from(THERE_AND_BACK) + self.crossing(data.len());
            gas = gas.saturating_add(cost.saturating_mul((*weight).into()));
            calls = calls.saturating_add(*weight);
        }
        if calls == 0 { objective.total(bytes, 1, work.saturating_add(self.crossing(0))) }
        else { objective.total(bytes, calls, gas) / u128::from(calls) }
    }

    /// Size the stubs in the same source order as placement, including
    /// calldata suffix reuse. The success target is always a PUSH2.
    pub(in crate::codegen::structured) fn array_stub_bytes<'a>(
        calls: impl Iterator<Item = (&'a Procedure, u32, usize, usize)>,
        base: usize,
    ) -> Result<usize, String> {
        let mut suffix = Suffix::default();
        let mut bytes = 0;
        for (child, fill, skip, steps) in calls {
            let reuse = suffix.advance(child, fill, skip, steps);
            bytes += child.send(0, base, reuse)?.len();
        }
        Ok(bytes)
    }

    pub(crate) fn arrays(caller: &mut super::Structured, local: Vec<(usize, usize)>, children: Vec<(Procedure, ArrayInterval)>,
        base: usize, limit: usize) -> Result<Self,String> {
        if children.is_empty() || caller.calls.len() != children.len() {
            return Err("wrong number of array entries".into());
        }
        let mut procedures = BTreeMap::new();
        let mut locations = BTreeMap::new();
        let mut intervals = BTreeMap::new();
        let mut calls = caller.calls.clone();
        calls.sort_unstable();
        let mut suffix = Suffix::default();
        for ((at,_),(mut child,interval)) in calls.into_iter().zip(children) {
            if child.code.len() > limit { return Err("array child exceeds limit".into()); }
            let start = caller.code.len();
            wide::patch(&mut caller.code, at, start)?;
            let reuse = suffix.advance(&child, interval.0, interval.1, interval.2);
            caller.code.extend(child.send(start, base, reuse)?);
            let (_,jump) = wide::target(&caller.code, at).ok_or("invalid array call")?;
            locations.insert(start,start);
            let ret = array_continuation(&caller.code, &caller.jumps, &caller.thin, at)
                .ok_or("invalid array continuation")?;
            locations.insert(jump+1,ret);
            // Caller and extracted child binders both use source IDs.
            // A cut owns its entire loop, so their keys are disjoint.
            caller.head_stacks.append(&mut child.heads);
            intervals.insert(start,interval);
            procedures.insert(start,child);
        }
        // After the final array stub, mark the exact data extent.
        // The auditor must never decode a table word as an instruction.
        if !caller.data.is_empty() {
            let size = u16::try_from(caller.data.len()).map_err(|_| "array data exceeds PUSH2")?;
            caller.code.extend([0, 0x61]);
            caller.code.extend(size.to_be_bytes());
        }
        let root = super::super::try_link(caller.code.clone(), &[(0, caller)])?;
        if root.len() > limit { return Err(format!("array caller exceeds limit: {} bytes", root.len())); }
        depth::shared(&caller.code, &local).map_err(|e| format!("caller stack: {e:?}"))?;
        let children: Vec<_> = procedures.values().map(|p| p.code.clone()).collect();
        let prefix = Self::largest_prefix(&root, &children)?;
        if Some(prefix) != procedures.values().map(Procedure::prefix).max() {
            return Err("wrong array input prefix".into());
        }
        Ok(Self { root, procedures, scratch: base, locations, intervals, local })
    }

    /// Project the local entry labels onto the smaller root. A remote
    /// call ends a block, so only jumps to local bodies remain span hops.
    pub fn witness(&self, caller: &super::Structured, sites: &str) -> Result<(String, String), String> {
        let mut calls = BTreeMap::new();
        let mut rows = Vec::new();
        for (&start, child) in &self.procedures {
            let kind = match (child.window, self.intervals.get(&start)) {
                (Some(w), Some((fill, skip, steps, args))) if args.len() == child.args => {
                    let params = args.iter().map(|id| format!("{id} ")).collect::<String>();
                    let sites = child.sites.iter().map(|(pc, depth)| format!("{pc}:{depth} ")).collect::<String>();
                    format!("array {fill} {skip} {steps} {} {} {params}{sites}frame ", w.home, w.bytes/32)
                }
                (None,None) => String::new(),
                _ => return Err("inconsistent procedure boundary".into()),
            };
            let entry = child.locations[&0];
            let back = u16::from_be_bytes([child.code[entry - 2], child.code[entry - 1]]);
            let pc = self.locations[&start];
            rows.push(format!("{kind}{pc} {} {} {} {} {entry} {back} {} {}", self.scratch,
                evmrun::to_hex(child.address()?.as_slice()), child.args, child.results,
                child.calldata, evmrun::to_hex(&child.code)));
        }
        for &(at, _) in &caller.calls {
            let (dest, jump) = wide::target(&caller.code, at).ok_or("invalid returning call")?;
            if self.procedures.contains_key(&dest) {
                let back = *self.locations.get(&(jump+1)).ok_or("missing continuation")?;
                calls.insert(jump, back.to_string());
            }
        }
        if calls.is_empty() { return Err("missing procedure calls".into()); }
        let mut local = self.local.iter().map(|(pc, depth)| format!("{pc} {depth}\n")).collect::<String>();
        for line in sites.lines() {
            let (pc, depth) = line.split_once(' ').ok_or("missing site depth")?;
            let pc = pc.parse::<usize>().map_err(|_| "invalid site location")?;
            if calls.contains_key(&pc) || self.procedures.contains_key(&pc) { continue; }
            if let Some(moved) = self.locations.get(&pc) {
                local.push_str(&format!("{moved} {depth}\n"));
            }
        }
        rows.insert(0, calls.into_values().collect::<Vec<_>>().join(" "));
        Ok((rows.join("\n") + "\n", local))
    }

    /// Check each returning call against its deployed child, including the
    /// failure branch, scratch offsets, optional calldata copy and address.
    pub fn largest_prefix(root: &[u8], children: &[Vec<u8>]) -> Result<usize, String> {
        let mut deployed = BTreeMap::new();
        for child in children {
            let procedure = Procedure::deployed(child)?;
            let addr = procedure.address()?;
            if deployed.insert(addr, procedure).is_some() {
                return Err("duplicate deployed procedure".into());
            }
        }
        let mut largest = 0;
        let mut pc = 0;
        let mut start = None;
        let mut previous = None;
        let mut target = None;
        let mut suffix = None;
        while pc < root.len() {
            let end = next(root, pc)?;
            match root[pc] {
                0x5b => start = Some(pc),
                0x73 => target = Some((pc, previous)),
                0xfa => {
                    let (at, Some(base)) = target.ok_or("missing procedure target")? else {
                        return Err("missing procedure scratch location".into());
                    };
                    let stub = start.ok_or("missing procedure entry")?;
                    if pc != at + 23 || at < stub {
                        return Err("unexpected procedure call sequence".into());
                    }
                    let addr = Address::from_slice(&root[at + 1..at + 21]);
                    let child = deployed.remove(&addr).ok_or("missing deployed procedure")?;
                    let scratch = literal(root, base)?;
                    // The kernel additionally checks source adjacency and the
                    // preservation of this suffix through the caller's setup.
                    let key = child.window.filter(|_| child.calldata)
                        .map(|w| (scratch, w.bytes, child.input_bytes()));
                    let mut expected = child.stub(stub, scratch)?;
                    if !root[stub..].starts_with(&expected) && key.is_some() && key == suffix {
                        expected = child.send(stub, scratch, true)?;
                    }
                    suffix = key;
                    if !root[stub..].starts_with(&expected) {
                        return Err("returning call disagrees with deployed procedure".into());
                    }
                    let tail = &root[stub + expected.len()..];
                    if child.window.is_some() && tail.starts_with(&[0, 0x61]) {
                        let n = literal(tail, 1)?;
                        if n == 0 || tail.len() != n + 4 {
                            return Err("invalid array data extent".into());
                        }
                        largest = largest.max(child.prefix());
                        break;
                    }
                    largest = largest.max(child.prefix());
                }
                _ => {}
            }
            previous = Some(pc);
            pc = end;
        }
        if !deployed.is_empty() {
            return Err("unreferenced deployed procedure".into());
        }
        Ok(largest)
    }
}

/// A word satellite is checked as one arithmetic span. Copy its callees
/// into that span, preserving the stack slot of each nested return PC
/// with a dummy word. No internal address escapes the account.
fn word_closure(
    code: &[u8],
    ranges: &BTreeMap<usize, usize>,
    calls: &BTreeMap<usize, usize>,
    start: usize,
) -> Option<Vec<u8>> {
    let mut out = vec![0x5b];
    let mut pending = vec![(start + 1, *ranges.get(&start)?)];
    while let Some((mut pc, end)) = pending.pop() {
        while pc < end {
            if out.len() >= CODE_LIMIT { return None; }
            let op = code[pc];
            let after = next(code, pc).ok()?;
            if let Some(&entry) = calls.get(&(after + 1)) {
                let (target, jump) = wide::target(code, after + 1)?;
                if entry != target || code.get(jump) != Some(&0x56)
                    || literal(code, pc).ok()? != jump + 1 || code.get(jump+1) != Some(&0x5b)
                    || jump + 2 >= end || pending.len() >= 1024 { return None; }
                out.push(0x5f);
                pending.push((jump + 2, end));
                pending.push((entry + 1, *ranges.get(&entry)?));
                break;
            }
            match op {
                0x56 if after == end => out.push(if pending.is_empty() { 0x56 } else { 0x50 }),
                0x56 | 0x57 | 0x5b => return None,
                _ => out.extend_from_slice(&code[pc..after]),
            }
            pc = after;
        }
    }
    Some(out)
}

impl super::Structured {
    /// Outline whole procedures until the entry account fits. Rank the
    /// saving per call site, charging a calldata copy only when required.
    /// The resulting proposal still needs a proof of every account.
    pub fn place_procedures(&self, floor: usize, limit: usize) -> Result<Placement, String> {
        use super::super::{try_link, PlanLine};
        if self.objects || !self.external_rom.is_empty() {
            return Err("expected linked local procedures".into());
        }
        let limit = limit.min(CODE_LIMIT);
        let scratch = floor
            .max(self.caller_end)
            .max(self.memory_end)
            .max(self.top)
            .max(self.table_end)
            .checked_add(31)
            .ok_or("procedure scratch overflow")?
            / 32
            * 32;
        let linked = try_link(self.code.clone(), &[(0, self)])?;
        let mut frames: Vec<(usize, usize, usize, usize, bool)> = Vec::new();
        for line in self.plan.lines() {
            if let PlanLine::Numbered {
                head: "FN",
                id,
                rest,
            } = line
            {
                let mut fields = rest.split_whitespace();
                let mut number = || {
                    fields
                        .next()
                        .and_then(|n| n.parse::<usize>().ok())
                        .ok_or("invalid frame")
                };
                let (start, args, results) = (number()?, number()?, number()?);
                if start >= self.code.len()
                    || frames.last().is_some_and(|&(prev, ..)| prev >= start)
                {
                    return Err("unordered procedure entries".into());
                }
                let words = matches!(fields.next(), None | Some("ORDER"));
                frames.push((start, *id, args, results, words));
            }
        }
        let first = frames.first().map_or(self.code.len(), |f| f.0);
        let ranges: BTreeMap<_,_> = frames.iter().enumerate().filter(|(_,f)| f.4)
            .map(|(i,f)| (f.0,frames.get(i+1).map_or(self.code.len(),|next| next.0))).collect();
        let entries: BTreeMap<_,_> = frames.iter().map(|f| (f.1,f.0)).collect();
        let nested: BTreeMap<_,_> = self.calls.iter().filter(|c| c.0 >= first)
            .filter_map(|&(at,id)| Some((at,*entries.get(&id)?))).collect();
        let mut candidates = Vec::new();
        for (i, &(start, id, args, results, words)) in frames.iter().enumerate() {
            let end = frames.get(i + 1).map_or(self.code.len(), |f| f.0);
            let range = start..end;
            // Only calls on the outer spine can suspend the account.
            // Shared dependencies used elsewhere remain in the caller.
            if !words || nested.values().any(|&pc| pc == start) { continue; }
            let copy;
            let (body, base) = if nested.range(range.clone()).next().is_some() {
                let Some(bytes) = word_closure(&linked, &ranges, &nested, start) else { continue };
                copy = bytes;
                (copy.as_slice(), 0)
            } else { (&linked[range], start) };
            let Ok(p) = Procedure::from_frame(body, base, args, results) else {
                continue;
            };
            if p.code.len() > limit {
                continue;
            }
            // The fixed-width success jump belongs to the deployed
            // account. The unplaced entry may still be beyond PUSH2.
            let bytes = p.stub(0, scratch)?.len();
            if bytes >= end - start {
                continue;
            }
            let calls = self
                .calls
                .iter()
                .filter(|&&(_, callee)| callee == id)
                .count();
            if calls == 0 {
                continue;
            }
            let saved = end - start - bytes;
            candidates.push((saved, calls, start, end, p));
        }
        candidates.sort_by(|a, b| (a.4.calldata, b.0 * a.1).cmp(&(b.4.calldata, a.0 * b.1)));
        let mut need = linked.len().saturating_sub(limit);
        let mut chosen = BTreeMap::new();
        for (saved, _, start, end, p) in candidates {
            if need == 0 {
                break;
            }
            chosen.insert(start, (end, p));
            need = need.saturating_sub(saved);
        }
        if need > 0 {
            return Err(format!(
                "moving {} procedures leaves the caller {need} B over the {limit} B limit",
                chosen.len()
            ));
        }
        let mut root = Vec::new();
        let mut locations = BTreeMap::new();
        let mut procedures = BTreeMap::new();
        let mut pc = 0;
        while pc < self.code.len() {
            locations.insert(pc, root.len());
            if let Some((end, p)) = chosen.remove(&pc) {
                root.extend(p.stub(root.len(), scratch)?);
                procedures.insert(pc, p);
                pc = end;
            } else {
                let stop = next(&self.code, pc)?;
                root.extend(&linked[pc..stop]);
                pc = stop;
            }
        }
        let moved = |pc: usize| {
            locations
                .get(&pc)
                .copied()
                .ok_or("jump enters moved procedure")
        };
        let relocated = |at: usize| {
            at.checked_sub(1)
                .and_then(|pc| locations.get(&pc))
                .map(|pc| pc + 1)
        };
        for at in self
            .jumps
            .iter()
            .copied()
            .chain(self.calls.iter().map(|c| c.0))
        {
            let Some(site) = relocated(at) else { continue };
            let (target, _) = wide::target(&linked, at).ok_or("invalid branch relocation")?;
            wide::patch(&mut root, site, moved(target)?)?;
        }
        for &at in &self.thin {
            if let Some(site) = relocated(at) {
                root[site] = u8::try_from(moved(linked[at] as usize)?)
                    .map_err(|_| "short jump moved too far")?;
            }
        }
        let shift = self.code.len() - root.len();
        for at in self
            .refs
            .iter()
            .map(|p| p.0)
            .chain(self.rom.iter().flat_map(|p| p.1.iter().copied()))
        {
            let site = relocated(at).ok_or("procedure reads local data")?;
            let (target, _) = wide::target(&linked, at).ok_or("invalid table relocation")?;
            wide::patch(
                &mut root,
                site,
                target.checked_sub(shift).ok_or("invalid data target")?,
            )?;
        }
        root.extend(&linked[self.code.len()..]);
        if root.len() > limit {
            return Err("procedure placement exceeds limit".into());
        }
        // Verify the actual CREATE2 references and the length arithmetic
        // before proposing the largest calldata premise to the checker.
        let children: Vec<_> = procedures.values().map(|p| p.code.clone()).collect();
        if Placement::largest_prefix(&root, &children)?
            != procedures
                .values()
                .map(Procedure::prefix)
                .max()
                .unwrap_or(0)
        {
            return Err("procedure input prefix changed during placement".into());
        }
        Ok(Placement {
            root,
            procedures,
            scratch,
            locations,
            intervals: BTreeMap::new(),
            local: Vec::new(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::codegen::structured::U256;

    #[test]
    fn array_returns_use_relocated_labels_of_both_widths() {
        let short = [0x5b, 0x60, 0, 0x61, 0, 8, 0x56, 0x00, 0x5b];
        assert_eq!(array_continuation(&short, &[], &[2], 4), Some(0));
        assert_eq!(array_continuation(&short, &[], &[], 4), None);
        assert_eq!(array_continuation(&short, &[1], &[], 4), None);
        let mut wide = vec![0x61, 0x60, 0, 0x61, 0, 8, 0x56, 0x00, 0x5b];
        wide.resize(0x6001, 0);
        wide[0x6000] = 0x5b;
        assert_eq!(array_continuation(&wide, &[1], &[], 4), Some(0x6000));
        wide[0x6000] = 0x00;
        assert_eq!(array_continuation(&wide, &[1], &[], 4), None);
    }

    // Keep one word on the stack and another in memory across the call.
    fn invoke(p: &Procedure, args: &[U256], data: &[u8]) -> Vec<u8> {
        let mut code = vec![0x60, 0x42, 0x5f, 0x52, 0x60, 0x43];
        for arg in args.iter().rev() {
            code.push(0x7f);
            code.extend(arg.to_be_bytes::<32>());
        }
        let ret = code.len() + 1;
        code.extend([0x61, 0, 0, 0x61, 0, 0, 0x56, 0x5b]);
        patch(&mut code, ret, ret + 6).unwrap();
        for i in 0..=p.results {
            push(&mut code, 32 * (i + 1));
            code.push(0x52);
        }
        push(&mut code, 32 * (p.results + 2));
        code.extend([0x5f, 0xf3]);
        let stub = code.len();
        patch(&mut code, ret + 3, stub).unwrap();
        code.extend(p.stub(stub, 256).unwrap());
        let mut w = evmrun::World::new(&code);
        w.deploy(p.address().unwrap(), &p.code);
        let outcome = w.call(data);
        assert_eq!(outcome.error, None);
        assert_eq!(outcome.output[31], 0x42);
        assert_eq!(outcome.output.last(), Some(&0x43));
        outcome.output[32..32 * (p.results + 1)].to_vec()
    }

    #[test]
    fn successive_calls_require_the_same_saved_suffix() {
        let a = Procedure::from_array(&[0x5b, 0x5f, 0x35, 0x5f, 0x52, 0x56], 0, 0, 2).unwrap();
        let b = Procedure::from_array(&[0x5b, 0x5f, 0x35, 0x60, 32, 0x52, 0x56], 0, 0, 2).unwrap();
        let mut suffix = Suffix::default();
        assert!(!suffix.advance(&a, 7, 0, 2));
        assert!(suffix.advance(&b, 7, 2, 1));
        assert!(!suffix.advance(&a, 7, 4, 2));
        assert!(!suffix.advance(&b, 9, 6, 1));
        let mut code = a.stub(0, 64).unwrap();
        let short = b.send(code.len(), 64, true).unwrap();
        assert!(short.len() < b.stub(code.len(), 64).unwrap().len());
        let size = |skip| Placement::array_stub_bytes([(&a, 7, 0, 2), (&b, 7, skip, 1)].into_iter(), 64).unwrap();
        assert_eq!(size(2), code.len() + short.len());
        assert_eq!(size(3), code.len() + b.stub(0, 64).unwrap().len());
        let children = [a.code.clone(), b.code.clone()];
        let mut changed = code.clone();
        changed.extend(b.send(code.len(), 96, true).unwrap());
        assert!(Placement::largest_prefix(&changed, &children).is_err());
        assert!(Placement::largest_prefix(&a.send(0, 64, true).unwrap(), &children[..1]).is_err());
        code.extend(short);
        assert_eq!(Placement::largest_prefix(&code, &children).unwrap(), 64);
    }

    #[test]
    fn fixed_arrays_cross_in_place_with_only_the_requested_input() {
        // Local slot zero maps to byte 64 in the caller. The first
        // word in the array is a dynamic offset into original calldata.
        let body = [0x5b, 0x5f, 0x51, 0x35, 0x60, 32, 0x52, 0x56];
        let table = Procedure::from_array(&body, 0, 0, 2).unwrap();
        assert_eq!(table.prefix(), 64);
        assert!(Procedure::from_frame(&body, 0, 0, 0).is_err());
        assert!(Procedure::from_array(&body, 0, 0, 0).is_err());
        assert!(Procedure::from_array(&body, 0, 0, usize::MAX).is_err());
        let run = |p: &Procedure, index: U256, input: &[u8], first: U256| {
            let mut code = vec![0x60, 42, 0x5f, 0x52, 0x7f];
            code.extend(index.to_be_bytes::<32>());
            code.extend([0x60, 64, 0x52, 0x60, 43]);
            let jump = code.len();
            code.extend([0x61, 0, 0, 0x61, 0, 0, 0x56, 0x5b]);
            patch(&mut code, jump + 1, jump + 7).unwrap();
            code.extend([0x60, 32, 0x52, 0x60, 128, 0x5f, 0xf3]);
            let stub = code.len();
            patch(&mut code, jump + 4, stub).unwrap();
            code.extend(p.stub(stub, 64).unwrap());
            let deployed = std::slice::from_ref(&p.code);
            assert_eq!(Placement::largest_prefix(&code, deployed).unwrap(), p.prefix());
            let mut w = evmrun::World::new(&code);
            w.deploy(p.address().unwrap(), &p.code);
            let out = w.call(input);
            assert_eq!(out.error, None);
            assert!(!out.reverted);
            assert_eq!(out.output.len(), 128);
            assert_eq!(out.output[31], 42);
            assert_eq!(out.output[63], 43);
            assert_eq!(out.output[64..96], first.to_be_bytes::<32>());
            out.output[96..].to_vec()
        };
        assert_eq!(run(&table, U256::from(1), &[99, 7], U256::from(1))[0], 7);
        assert_eq!(run(&table, U256::MAX, &[99, 7], U256::MAX), [0; 32]);

        // Use the same child as ArrayBoundary.update in Remote.lean.
        let write = [0x5b, 0x60, 7, 0x60, 96, 0x52, 0x56];
        let update = Procedure::from_array(&write, 0, 96, 1).unwrap();
        assert_eq!(update.code, [
            0x60, 32, 0x5f, 0x60, 96, 0x37, 0x61, 0, 16, 0x5b, 0x60, 7, 0x60, 96,
            0x52, 0x56, 0x5b, 0x60, 32, 0x60, 96, 0xf3,
        ]);
        assert!(Procedure::from_array(&write, 0, usize::MAX, 1).is_err());
        assert_eq!(run(&update, U256::from(1), &[], U256::from(7)), [0; 32]);
        for slot in [4, 20] {
            let mut mutant = update.code.clone();
            mutant[slot] = 64;
            assert!(Procedure::deployed(&mutant).is_err());
        }

        let echo = Procedure::from_array(&[0x5b, 0x56], 0, 0, 1).unwrap();
        assert_eq!(echo.code, [
            0x60, 32, 0x5f, 0x5f, 0x37, 0x61, 0, 10, 0x5b, 0x56, 0x5b, 0x60, 32, 0x5f, 0xf3,
        ]);
        assert_eq!(echo.prefix(), 0);
        // A STATICCALL byte and a truncated PUSH are both data here.
        let mut data = echo.stub(0, 64).unwrap();
        data.extend([0, 0x61, 0, 2, 0xfa, 0x7f]);
        let children = std::slice::from_ref(&echo.code);
        assert_eq!(Placement::largest_prefix(&data, children).unwrap(), 0);
        data.pop();
        assert!(Placement::largest_prefix(&data, children).is_err());
        assert_eq!(run(&echo, U256::from(1), &[0xff; 256], U256::from(1)), [0; 32]);
        for slot in [1, 2, 3, 4, 12, 13, 14] {
            let mut mutant = echo.code.clone();
            mutant[slot] ^= 1;
            assert!(Procedure::deployed(&mutant).is_err());
        }
        for end in 0..table.code.len() {
            assert!(Procedure::deployed(&table.code[..end]).is_err());
        }
    }

    #[test]
    fn returning_calls_expose_only_the_prefix_they_copy() {
        let words = Procedure::from_frame(&[0x5b, 0x91, 0x01, 0x90, 0x56], 0, 2, 1).unwrap();
        let input = Procedure::from_frame(&[0x5b, 0x36, 0x90, 0x56], 0, 1, 2).unwrap();
        let mut code = vec![0x62, 0x5b, 0xfa, 0x35];
        code.extend(words.stub(code.len(), 128).unwrap());
        assert_eq!(
            Placement::largest_prefix(&code, std::slice::from_ref(&words.code)).unwrap(),
            0
        );
        let start = code.len();
        code.extend(input.stub(start, 128).unwrap());
        let accounts = [input.code.clone(), words.code.clone()];
        assert_eq!(Placement::largest_prefix(&code, &accounts).unwrap(), 32);
        assert!(Placement::largest_prefix(&code, &accounts[..1]).is_err());
        assert!(Placement::largest_prefix(&code[..start], &accounts).is_err());
        for op in [0x37, 0xfd, 0xfa, 0x73] {
            let mut mutant = code.clone();
            let pc = mutant[start..].iter().position(|&x| x == op).unwrap() + start;
            mutant[pc] = 0xf3;
            assert!(Placement::largest_prefix(&mutant, &accounts).is_err());
        }
        for end in 0..input.code.len() {
            assert!(Procedure::deployed(&input.code[..end]).is_err());
        }
    }

    #[test]
    fn a_word_satellite_owns_the_callees_it_executes() {
        // Double the input in a nested frame, then add one in the parent.
        let code = [0x5b,0x90,0x60,8,0x61,0,14,0x56,0x5b,0x60,1,0x01,0x90,0x56,
                    0x5b,0x90,0x80,0x01,0x90,0x56];
        let ranges = BTreeMap::from([(0,14),(14,20)]);
        let calls = BTreeMap::from([(5,14)]);
        let body = word_closure(&code,&ranges,&calls,0).unwrap();
        let p = Procedure::from_frame(&body,0,1,1).unwrap();
        assert_eq!(invoke(&p,&[U256::from(17)],&[]),U256::from(35).to_be_bytes::<32>());
        let mut bad = code;
        bad[3] = 9;
        assert!(word_closure(&bad,&ranges,&calls,0).is_none());
    }

    #[test]
    fn word_procedures_keep_the_caller_local() {
        let p = Procedure::from_frame(&[0x5b, 0x91, 0x01, 0x90, 0x56], 0, 2, 1).unwrap();
        assert!(!p.calldata);
        let xs = [U256::from(3), U256::from(8)];
        assert_eq!(
            invoke(&p, &xs, &[7; 4096]),
            U256::from(11).to_be_bytes::<32>()
        );
        let pair = Procedure::from_frame(&[0x5b, 0x61, 0x35, 0x36, 0x50, 0x56], 0, 2, 2).unwrap();
        assert!(!pair.calldata);
        assert_eq!(
            invoke(&pair, &xs, &[]),
            xs.map(|x| x.to_be_bytes::<32>()).concat()
        );
    }

    #[test]
    fn shifted_loads_do_not_expose_parameters() {
        let p = Procedure::from_frame(&[0x5b, 0x90, 0x35, 0x90, 0x56], 0, 1, 1).unwrap();
        assert_eq!(p.prefix(), 32);
        assert_eq!(invoke(&p, &[U256::from(1)], &[4, 5])[0], 5);
        assert_eq!(invoke(&p, &[U256::MAX], &[4, 5]), [0; 32]);
        let size = Procedure::from_frame(&[0x5b, 0x36, 0x90, 0x56], 0, 1, 2).unwrap();
        assert_eq!(invoke(&size, &[U256::from(7)], &[4, 5])[31], 2);
    }

    #[test]
    fn literal_loads_are_relocated_past_the_arguments() {
        for offset in [0, 1, 255] {
            let body = [0x5b, 0x90, 0x50, 0x60, offset, 0x35, 0x90, 0x56];
            let p = Procedure::from_frame(&body, 0, 1, 1).unwrap();
            let shifted = 32 + usize::from(offset);
            assert_eq!(literal(&p.code, p.locations[&3]).unwrap(), shifted);
            assert_eq!(p.code[p.locations[&5]], 0x35);
            let mut data = vec![0; usize::from(offset)];
            data.push(0x73);
            assert_eq!(invoke(&p, &[U256::MAX], &data)[0], 0x73);
            assert_eq!(invoke(&p, &[U256::MAX], &[]), [0; 32]);
        }
    }

    #[test]
    fn the_counted_child_matches_the_ordered_checker_fixture() {
        // The entry is placed at 100. Branch destinations become local
        // to the new account and both jumps keep two-byte operands.
        let body = [
            0x5b, 0x90, 0x5f, 0x5b, 0x81, 0x81, 0x10, 0x61, 0, 115, 0x57, 0x90,
            0x50, 0x90, 0x56, 0x5b, 0x60, 1, 0x01, 0x61, 0, 103, 0x56,
        ];
        let p = Procedure::from_frame(&body, 100, 1, 1).unwrap();
        assert_eq!(p.code, [
            0x5f, 0x35, 0x61, 0, 28, 0x5b, 0x90, 0x5f,
            0x5b, 0x81, 0x81, 0x10, 0x61, 0, 20, 0x57, 0x90, 0x50, 0x90, 0x56,
            0x5b, 0x60, 1, 0x01, 0x61, 0, 8, 0x56,
            0x5b, 0x5f, 0x52, 0x60, 32, 0x5f, 0xf3,
        ]);
        for n in [0, 1, 12] {
            let arg = U256::from(n);
            assert_eq!(invoke(&p, &[arg], &[]), arg.to_be_bytes::<32>());
        }
    }

    #[test]
    fn rejected_guards_do_not_resume_the_caller() {
        // A nonzero argument returns normally. Zero reverts with more
        // bytes than the single result slot reserved by the caller.
        let body = [0x5b, 0x90, 0x80, 0x60, 10, 0x57, 0x60, 47, 0x5f, 0xfd, 0x5b, 0x90, 0x56];
        let p = Procedure::from_frame(&body, 0, 1, 1).unwrap();
        assert_eq!(invoke(&p, &[U256::from(7)], &[])[31], 7);
        let mut code = vec![0x60, 42, 0x5f, 0x60, 8, 0x60, 10, 0x56, 0x5b, 0x00];
        code.extend(p.stub(code.len(), 128).unwrap());
        assert_eq!(Placement::largest_prefix(&code, std::slice::from_ref(&p.code)).unwrap(), 0);
        let mut world = evmrun::World::new(&code);
        world.deploy(p.address().unwrap(), &p.code);
        let out = world.call(&[]);
        assert!(out.reverted);
        assert_eq!(out.output, vec![0; 47]);
        let mut invalid = body;
        invalid[8] = 0x50;
        assert!(Procedure::from_frame(&invalid, 0, 1, 1).is_err());
    }

    #[test]
    fn private_back_edges_stay_in_the_procedure() {
        let body = [
            0x5b, 0x90, 0x5b, 0x80, 0x15, 0x60, 15, 0x57, 0x60, 1, 0x90, 0x03, 0x60, 2, 0x56, 0x5b,
            0x90, 0x56,
        ];
        let p = Procedure::from_frame(&body, 0, 1, 1).unwrap();
        assert_eq!(invoke(&p, &[U256::from(12)], &[]), [0; 32]);
        assert!(Procedure::from_frame(&body, 10, 1, 1).is_err());
    }

    #[test]
    fn rejects_hidden_inputs_and_nonlocal_control() {
        for op in [0x34, 0x51, 0x54, 0x50, 0x80, 0x91, 0x57, 0xfa] {
            assert!(Procedure::from_frame(&[0x5b, op, 0x56], 0, 1, 1).is_err());
        }
        assert!(Procedure::from_frame(&[0x5b, 0x56], 0, 1, 2).is_err());
        assert!(Procedure::from_frame(&[0x5b, 0x60, 0x5b, 0x60, 2, 0x56], 0, 0, 0).is_err());
    }
}
