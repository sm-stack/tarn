//! Subroutines for code that a frame holds more than once, for
//! `opt = "size"`. This pass works on the instructions of a layout that is
//! finished, whatever source they come from: a helper that was inlined at
//! several places is found where its copies were laid out alike.
//!
//! A stretch of code is entered from above and left at its end. It may hold
//! branches whose arms revert, end the call or come back to it. One copy
//! becomes the body, and each place where one stood is now
//!
//! ```text
//! PUSH back  PUSH entry  JUMP  JUMPDEST(back)
//! ```
//!
//! The body starts with the return address on top of the words that it
//! reads, and carries it along (`Carry`): a DUP or SWAP that reaches below it
//! reaches one word deeper. A SWAP brings it below what an instruction takes,
//! and back to the top at the end, in front of the JUMP.
//!
//! A stretch that ends the call has no way back. Where the checker has to
//! name words in it, its caller pushes a number in place of the address,
//! since the word tells one use of the body from another (`Layout.key` in
//! `Tx/Flow.lean`).
//!
//! No loop goes into a body and no body calls another. Nothing here is
//! trusted: the checker follows each use through the shared code.
use super::*;

/// What a call may cost over the code in place: two pushes, two jumps, their
/// JUMPDESTs and three SWAPs for the return address.
const CALL_GAS: u32 = 33;

/// The gas of a call without any SWAP, and of one that does not come back.
const THERE_AND_BACK: u32 = 24;
const THERE: u32 = 15;

/// The fewest bytes that a new body has to save.
const WORTH: isize = 12;

/// How many instructions two copies share at least.
const SEED: usize = 5;

#[derive(Clone, PartialEq, Debug)]
enum Item {
    /// An instruction, or a sequence that stays whole (`RECOVER`).
    Code(Vec<u8>),
    /// The push of a label. `narrow` finds how many bytes it takes.
    Push(usize),
    /// PUSH2 of an offset that `try_link` fills in.
    Data(Site),
    /// The JUMPDEST of a label.
    Dest(usize),
    /// A JUMP into a body or out of one.
    Hop,
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Site {
    Ref(usize),
    Rom(usize),
}

impl Item {
    fn op(&self) -> u8 {
        match self {
            Item::Code(bytes) => bytes[0],
            Item::Push(_) | Item::Data(_) => 0x61,
            Item::Dest(_) => 0x5b,
            Item::Hop => 0x56,
        }
    }

    fn size(&self) -> usize {
        match self {
            Item::Code(bytes) => bytes.len(),
            Item::Push(_) | Item::Data(_) => 3,
            Item::Dest(_) | Item::Hop => 1,
        }
    }

    /// `RECOVER`, which leaves one word and has a jump of its own.
    fn whole(&self) -> bool {
        self.size() == RECOVER.len() && self.op() == RECOVER[0]
    }

    /// How many words it takes from the stack and leaves there.
    fn words(&self) -> Option<(usize, usize)> {
        if self.whole() { Some((0, 1)) } else { depth::words(self.op()) }
    }

    /// The call ends here or goes elsewhere.
    fn ends(&self) -> bool {
        matches!(self.op(), 0x00 | 0x56 | 0xf3 | 0xfd | 0xfe | 0xff)
    }
}

/// An instruction and, in a body, how many words lie above the return address.
#[derive(Clone, PartialEq, Debug)]
struct Step {
    item: Item,
    above: Option<usize>,
}

/// A stretch from `from` on, and what lies apart of it.
#[derive(Clone)]
struct Copy {
    from: usize,
    apart: Vec<Range>,
}

type Range = std::ops::Range<usize>;

/// How far two stretches are the same. `apart` has the arms that lie
/// elsewhere, each with the place of the jump to it, and `meets` the jumps
/// forward, with how far the stretch has to go to hold their targets.
#[derive(Default)]
struct Alike {
    len: usize,
    apart: Vec<(usize, Range, Range)>,
    meets: Vec<(usize, usize)>,
}

struct Program {
    steps: Vec<Step>,
    /// Where each label is, and the pushes of it.
    dest: Vec<usize>,
    pushes: Vec<Vec<usize>>,
}

/// A program as bytes, with the places in it that are addresses.
#[derive(Default)]
struct Bytes {
    code: Vec<u8>,
    jumps: Vec<usize>,
    data: Vec<(usize, Site)>,
    relocs: Vec<RelocSite>,
    /// Each instruction of a body and each jump into one, with how many words
    /// lie above the return address.
    sites: Vec<(usize, usize)>,
}

/// What the pass did, for the trace of a build.
#[derive(Default, Debug)]
pub struct Outlined {
    pub bodies: usize,
    pub calls: usize,
    /// Of one call, at most.
    pub gas: u32,
    /// `<pc> <words above the return address>` for each instruction of a body
    /// and `<pc> 0` for each jump into one, for `Layout.sites`.
    pub sites: String,
}

impl Structured {
    /// Share what the code holds more than once. None where nothing is. With
    /// an error the code is as it was.
    pub fn outline(&mut self) -> Result<Option<Outlined>, String> {
        let mut new = self.clone();
        let done = new.share()?;
        if done.is_some() { *self = new; }
        Ok(done)
    }

    fn share(&mut self) -> Result<Option<Outlined>, String> {
        // A table of jump targets would have to move with them.
        if self.objects || !self.calls.is_empty() || self.marks.iter().any(|(_, mark)| matches!(mark, Mark::Ways(_))) {
            return Ok(None);
        }
        let mut program = Program::read(self)?;
        let mut done = Outlined::default();
        while program.round(&mut done) {}
        if done.bodies == 0 { return Ok(None); }
        let mut sites = program.write(self)?;
        narrow(self, &mut sites);
        for r in &self.relocs {
            for &(site, target) in rom::jumps(r.kind) {
                self.code[r.at + site..r.at + site + 2].copy_from_slice(&short(r.at + target)?);
            }
        }
        sites.sort_unstable();
        // `depth::frame` saw the code before a call had words of its own.
        depth::shared(&self.code, &sites)?;
        done.sites = sites.iter().map(|(pc, above)| format!("{pc} {above}\n")).collect();
        Ok(Some(done))
    }

    /// How many bytes `outline` would leave.
    pub(super) fn outlined(&self) -> usize {
        let whole = self.linked().len();
        let Ok(mut program) = Program::read(self) else { return whole };
        while program.round(&mut Outlined::default()) {}
        let Ok(bytes) = program.bytecode() else { return whole };
        whole - self.code.len() + narrowed(&bytes.code, &bytes.jumps, &bytes.relocs)
    }
}

fn short(target: usize) -> Result<[u8; 2], &'static str> {
    u16::try_from(target).map(u16::to_be_bytes).map_err(|_| "a jump exceeds PUSH2")
}

impl Program {
    fn read(built: &Structured) -> Result<Self, String> {
        let whole = built.relocs.iter().filter(|r| r.kind == RelocKind::Recover).map(|r| r.at).collect();
        let data = built.refs.iter().map(|&(at, offset)| (at, Site::Ref(offset)))
            .chain(built.rom.iter().enumerate().flat_map(|(k, (_, sites))| sites.iter().map(move |&at| (at, Site::Rom(k))))).collect();
        let jumps = built.jumps.iter().map(|&at| (at, 2)).chain(built.thin.iter().map(|&at| (at, 1))).collect();
        Program::parse(&built.code, &jumps, &whole, &data)
    }

    /// The instructions of `code`: where it pushes a label, in how many bytes,
    /// where a sequence that stays whole starts, and where the offset of data
    /// goes.
    fn parse(code: &[u8], jumps: &BTreeMap<usize, usize>, whole: &HashSet<usize>, data: &HashMap<usize, Site>) -> Result<Self, String> {
        let word = |at: usize, len: usize| code.get(at..at + len).map(|b| b.iter().fold(0, |n, &b| n << 8 | usize::from(b))).ok_or("a jump past the end");
        let mut labels: BTreeMap<usize, usize> = BTreeMap::new();
        for (&at, &len) in jumps {
            let next = labels.len();
            labels.entry(word(at, len)?).or_insert(next);
        }
        let mut steps = Vec::new();
        let mut dest = vec![usize::MAX; labels.len()];
        let mut at = 0;
        while at < code.len() {
            let len = if whole.contains(&at) { RECOVER.len() } else { 1 + usize::from(code[at].saturating_sub(0x5f).min(32) * u8::from(code[at] < 0x80)) };
            let bytes = code.get(at..at + len).ok_or("a push past the end")?;
            let item = if let Some(&len) = jumps.get(&(at + 1)) {
                Item::Push(labels[&word(at + 1, len)?])
            } else if let Some(&site) = data.get(&(at + 1)) {
                Item::Data(site)
            } else if let Some(&label) = labels.get(&at) {
                if bytes != [0x5b] { return Err(format!("no JUMPDEST at {at}")); }
                dest[label] = steps.len();
                Item::Dest(label)
            } else { Item::Code(bytes.to_vec()) };
            steps.push(Step { item, above: None });
            at += len;
        }
        if dest.contains(&usize::MAX) { return Err("a jump into an instruction".into()); }
        let mut program = Program { steps, dest, pushes: Vec::new() };
        program.index();
        Ok(program)
    }

    /// Put the code in place of what it was read from. Returns the sites.
    fn write(&self, built: &mut Structured) -> Result<Vec<(usize, usize)>, String> {
        let bytes = self.bytecode()?;
        // The model and the relocations name places of the code before.
        (built.marks, built.loops_at, built.thin) = Default::default();
        built.rom.iter_mut().for_each(|(_, sites)| sites.clear());
        built.refs.clear();
        built.methods.iter_mut().for_each(|m| m.entry = None);
        for (at, site) in bytes.data {
            match site {
                Site::Ref(offset) => built.refs.push((at, offset)),
                Site::Rom(k) => built.rom[k].1.push(at),
            }
        }
        (built.code, built.jumps, built.relocs) = (bytes.code, bytes.jumps, bytes.relocs);
        Ok(bytes.sites)
    }

    fn bytecode(&self) -> Result<Bytes, String> {
        let mut places = vec![0; self.dest.len()];
        let mut at = 0;
        for step in &self.steps {
            if let Item::Dest(label) = step.item { places[label] = at; }
            at += step.item.size();
        }
        let mut out = Bytes::default();
        for step in &self.steps {
            let from = out.code.len();
            if let Some(above) = step.above.or((step.item == Item::Hop).then_some(0)) {
                out.sites.push((from, above));
            }
            match &step.item {
                Item::Code(bytes) => {
                    out.code.extend(bytes);
                    if step.item.whole() {
                        out.relocs.push(RelocSite { at: from, len: bytes.len(), kind: RelocKind::Recover, frame: 0 });
                    }
                }
                &Item::Push(label) => {
                    out.jumps.push(from + 1);
                    out.code.push(0x61);
                    out.code.extend(short(places[label])?);
                }
                &Item::Data(site) => {
                    out.data.push((from + 1, site));
                    out.code.extend([0x61, 0, 0]);
                }
                Item::Dest(_) => out.code.push(0x5b),
                Item::Hop => out.code.push(0x56),
            }
        }
        Ok(out)
    }

    fn index(&mut self) {
        self.pushes = vec![Vec::new(); self.dest.len()];
        for (at, step) in self.steps.iter().enumerate() {
            match step.item {
                Item::Dest(label) => self.dest[label] = at,
                Item::Push(label) => self.pushes[label].push(at),
                _ => {}
            }
        }
    }

    fn item(&self, at: usize) -> Option<&Item> {
        self.steps.get(at).map(|step| &step.item)
    }

    /// Whether a jump may lie between instructions `at-1` and `at`. The
    /// checker reads a few sequences whole: a copy, and what is read of it,
    /// returned or sent on. A PUSH of a label stays with its jump.
    fn parts(&self, at: usize) -> bool {
        let op = |k: usize| self.item(k).map_or(0, Item::op);
        !(at > 0 && matches!(self.item(at - 1), Some(Item::Push(_))))
            && !(at.saturating_sub(3)..at + 4).any(|k| matches!(op(k), 0x37 | 0x39 | 0x3c | 0x3e | 0x5e))
            // The end of a frame that returns a buffer it counts.
            && !((at..at + 12).any(|k| op(k) == 0xf3) && (at.saturating_sub(12)..at + 12).any(|k| op(k) == 0x5f && op(k + 1) == 0x51))
    }

    /// Follow two stretches side by side.
    fn alike(&self, p: usize, q: usize) -> Alike {
        let mut found = Alike::default();
        let most = q - p;
        let mut i = 0;
        while i < most {
            let (Some(a), Some(b)) = (self.steps.get(p + i), self.steps.get(q + i)) else { break };
            if a.above.is_some() || b.above.is_some() { break; }
            match (&a.item, &b.item) {
                (Item::Hop, _) | (_, Item::Hop) => break,
                (&Item::Push(x), &Item::Push(y)) => {
                    let mut trial = (Vec::new(), Vec::new());
                    if !self.targets((p, q), i, (x, y), &mut trial, 0) { break; }
                    found.apart.extend(trial.0.into_iter().map(|(a, b)| (i, a, b)));
                    found.meets.extend(trial.1.into_iter().map(|to| (i, to)));
                }
                (Item::Dest(_), Item::Dest(_)) => {}
                (a, b) if a == b => {}
                _ => break,
            }
            i += 1;
            // Past an end only what a jump inside leads to goes on.
            if a.item.ends() {
                let on = matches!((self.item(p + i), self.item(q + i)), (Some(Item::Dest(_)), Some(Item::Dest(_))))
                    && found.meets.iter().any(|&(_, to)| to > i);
                if !on { break; }
            }
        }
        found.len = i;
        found
    }

    /// Whether two jumps from `i` lead to the same: a place of both copies
    /// further on, one end that both have, or arms apart that are the same.
    #[allow(clippy::type_complexity)]
    fn targets(&self, (p, q): (usize, usize), i: usize, (x, y): (usize, usize), out: &mut (Vec<(Range, Range)>, Vec<usize>), depth: usize) -> bool {
        let (a, b) = (self.dest[x], self.dest[y]);
        if a > p + i && b > q + i && a - p == b - q && a < q {
            out.1.push(a - p + 1);
            return true;
        }
        if x == y { return self.closes(a, usize::MAX, 0); }
        if out.0.iter().any(|(r, s)| r.start == a && s.start == b) { return true; }
        if depth > 8 { return false; }
        let mut n = 0;
        // Taken now, so that an arm is not followed twice.
        out.0.push((a..a, b..b));
        let slot = out.0.len() - 1;
        loop {
            let (Some(s), Some(t)) = (self.steps.get(a + n), self.steps.get(b + n)) else { return false };
            if s.above.is_some() || t.above.is_some() || s.item == Item::Hop { return false; }
            match (&s.item, &t.item) {
                (&Item::Push(x), &Item::Push(y)) => if !self.targets((p, q), i, (x, y), out, depth + 1) { return false; },
                (&Item::Dest(x), &Item::Dest(y)) => if n > 0 && (self.pushes[x].is_empty() != self.pushes[y].is_empty()) { return false; },
                (s, t) => if s != t { return false; },
            }
            n += 1;
            if s.item.ends() { break; }
        }
        out.0[slot] = (a..a + n, b..b + n);
        true
    }

    /// Whether every way from `at` ends the call, and reads no more than the
    /// `above` words on top of the stack.
    fn closes(&self, mut at: usize, above: usize, depth: usize) -> bool {
        let mut left = above;
        if depth > 8 { return false; }
        while let Some(step) = self.steps.get(at) {
            if step.above.is_some() || step.item == Item::Hop { return false; }
            if let Item::Push(label) = step.item {
                return match self.item(at + 1).map(Item::op) {
                    Some(0x56) => self.dest[label] > at && self.closes(self.dest[label], left, depth + 1),
                    Some(0x57) => left >= 1 && self.dest[label] > at && self.closes(self.dest[label], left - 1, depth + 1) && self.closes(at + 2, left - 1, depth + 1),
                    _ => false,
                };
            }
            let Some((take, give)) = step.item.words() else { return false };
            if left < take { return false; }
            left = left.saturating_sub(take).saturating_add(give);
            if step.item.ends() { return step.item.op() != 0x56; }
            at += 1;
        }
        false
    }

    /// The stretch of `len` instructions from `copy.from` on is entered only
    /// at its start, its arms only from it, and a jump may stand for it.
    fn alone(&self, copy: &Copy, len: usize) -> bool {
        let own = |at: usize| (copy.from..copy.from + len).contains(&at) || copy.apart.iter().any(|r| r.contains(&at));
        self.parts(copy.from) && self.parts(copy.from + len)
            && copy.apart.iter().all(|r| self.steps[r.start - 1].item.ends())
            && (copy.from..copy.from + len).chain(copy.apart.iter().cloned().flatten()).all(|at| match self.steps[at].item {
                Item::Dest(label) => self.pushes[label].iter().all(|&push| own(push)),
                _ => true,
            })
    }

    /// Take the stretches that save the most, none of which has a part of
    /// another. False where none is left.
    fn round(&mut self, done: &mut Outlined) -> bool {
        let mut seeds: HashMap<Vec<u8>, Vec<usize>> = HashMap::new();
        for at in 0..self.steps.len().saturating_sub(SEED) {
            if self.steps[at].above.is_some() || !self.parts(at) { continue; }
            let mut key = Vec::new();
            for step in &self.steps[at..at + SEED] {
                match &step.item {
                    Item::Code(bytes) => key.extend(bytes),
                    other => key.push(other.op()),
                }
            }
            seeds.entry(key).or_default().push(at);
        }
        let mut groups: Vec<_> = seeds.into_values().filter(|g| (2..=64).contains(&g.len())).collect();
        groups.sort();
        let mut found: Vec<(isize, usize, Vec<Copy>)> = Vec::new();
        for group in &groups {
            for (k, &p) in group.iter().enumerate() {
                let others: Vec<(usize, Alike)> = group[k + 1..].iter().map(|&q| (q, self.alike(p, q))).collect();
                let mut lens: Vec<usize> = others.iter().map(|(_, alike)| alike.len).collect();
                lens.sort();
                lens.dedup();
                let mut last = usize::MAX;
                for &most in lens.iter().rev() {
                    for len in (SEED..=most.min(last.saturating_sub(1))).rev() {
                        let Some((saved, copies)) = self.stretch(p, len, &others) else { continue };
                        last = len;
                        if saved >= WORTH { found.push((saved, len, copies)); }
                        break;
                    }
                }
            }
        }
        found.sort_by_key(|(saved, len, copies)| (std::cmp::Reverse(*saved), *len, copies[0].from));
        let mut used = vec![false; self.steps.len()];
        let mut edits: Vec<(Range, Vec<Step>)> = Vec::new();
        let mut bodies: Vec<Step> = Vec::new();
        for (_, len, copies) in found {
            let ranges = || copies.iter().flat_map(|c| c.apart.iter().cloned().chain([c.from..c.from + len]));
            if ranges().flatten().any(|at| used[at]) { continue; }
            let Some(body) = self.body(&copies[0], len) else { continue };
            // The bytes and the gas of one call, now that the SWAPs are known.
            let site = if body.back { 8 } else if body.named { 6 } else { 4 };
            let gas = 3 * body.swaps as u32 + if body.back { THERE_AND_BACK } else if body.named { THERE } else { THERE - 3 };
            let old: usize = copies[1..].iter().map(|c| self.bytes(c, len)).sum();
            let grown = 1 + usize::from(body.back) + body.bytes - self.bytes(&copies[0], len);
            let saved = old as isize - (site * copies.len() + grown) as isize;
            if saved < WORTH || gas > CALL_GAS { continue; }
            ranges().flatten().for_each(|at| used[at] = true);
            let plain = |item| Step { item, above: None };
            let entry = self.label();
            for (k, copy) in copies.iter().enumerate() {
                let mut call = Vec::new();
                let back = body.back.then(|| self.label());
                if let Some(back) = back { call.push(plain(Item::Push(back))); }
                if body.named { call.push(plain(Item::Code(push_bytes(U256::from(k))))); }
                call.extend([plain(Item::Push(entry)), plain(Item::Hop)]);
                if let Some(back) = back { call.push(plain(Item::Dest(back))); }
                edits.push((copy.from..copy.from + len, call));
            }
            bodies.push(Step { item: Item::Dest(entry), above: (body.back || body.named).then_some(0) });
            bodies.extend(body.steps);
            edits.extend(body.apart);
            done.bodies += 1;
            done.calls += copies.len();
            done.gas = done.gas.max(gas);
        }
        if edits.is_empty() { return false; }
        edits.sort_by_key(|(range, _)| range.start);
        let mut steps = Vec::with_capacity(self.steps.len());
        let mut at = 0;
        for (range, new) in edits {
            steps.extend_from_slice(&self.steps[at..range.start]);
            steps.extend(new);
            at = range.end;
        }
        steps.extend_from_slice(&self.steps[at..]);
        steps.extend(bodies);
        self.steps = steps;
        self.index();
        self.sweep();
        true
    }

    fn label(&mut self) -> usize {
        self.dest.push(usize::MAX);
        self.dest.len() - 1
    }

    fn bytes(&self, copy: &Copy, len: usize) -> usize {
        (copy.from..copy.from + len).chain(copy.apart.iter().cloned().flatten()).map(|at| self.steps[at].item.size()).sum()
    }

    /// The copies of the first `len` instructions from `p` on, and what one
    /// body for all of them saves before any SWAP.
    fn stretch(&self, p: usize, len: usize, others: &[(usize, Alike)]) -> Option<(isize, Vec<Copy>)> {
        if !self.parts(p + len) { return None; }
        let mut first: Option<Copy> = None;
        let mut copies = Vec::new();
        let mut end = p + len;
        for (q, alike) in others {
            if alike.len < len || *q < end { continue; }
            if alike.meets.iter().any(|&(i, to)| i < len && to > len) { continue; }
            let apart = |own: bool| {
                let mut ranges: Vec<Range> = alike.apart.iter().filter(|(i, ..)| *i < len).map(|(_, a, b)| if own { a.clone() } else { b.clone() }).collect();
                ranges.sort_by_key(|r| (r.start, r.end));
                ranges.dedup();
                ranges
            };
            let own = Copy { from: p, apart: apart(true) };
            // An arm of one copy cannot be an arm of the other or lie in it.
            let copy = Copy { from: *q, apart: apart(false) };
            let clash = |a: &Copy, b: &Copy| a.apart.iter().any(|r| r.start < b.from + len && b.from < r.end || b.apart.iter().any(|s| r.start < s.end && s.start < r.end));
            if clash(&own, &copy) || clash(&copy, &own) || clash(&own, &own.bare()) || copies.iter().any(|c| clash(c, &copy) || clash(&copy, c)) { continue; }
            if !self.alone(&copy, len) { continue; }
            match &first {
                None if !self.alone(&own, len) => return None,
                None => first = Some(own),
                Some(first) if first.apart != own.apart => continue,
                Some(_) => {}
            }
            end = q + len;
            copies.push(copy);
        }
        copies.insert(0, first?);
        let back = !self.steps[p + len - 1].item.ends();
        let site = if back { 8 } else { 4 };
        let saved = (copies.len() as isize - 1) * self.bytes(&copies[0], len) as isize - (site * copies.len() + 1 + usize::from(back)) as isize;
        Some((saved, copies))
    }

    /// Leave out what no jump and no instruction leads to any more.
    fn sweep(&mut self) {
        let mut seen = vec![false; self.steps.len()];
        let mut todo = vec![0];
        while let Some(mut at) = todo.pop() {
            while at < self.steps.len() && !seen[at] {
                seen[at] = true;
                if let Item::Push(label) = self.steps[at].item { todo.push(self.dest[label]); }
                if self.steps[at].item.ends() { break; }
                at += 1;
            }
        }
        let mut seen = seen.into_iter();
        self.steps.retain(|_| seen.next().expect("one for each"));
        self.index();
    }
}

impl Copy {
    /// The stretch without its arms, whose place it must not have.
    fn bare(&self) -> Copy {
        Copy { from: self.from, apart: Vec::new() }
    }
}

struct Body {
    steps: Vec<Step>,
    apart: Vec<(Range, Vec<Step>)>,
    /// It comes back to its caller.
    back: bool,
    /// It ends the call, and its caller pushes a number.
    named: bool,
    /// On the way with the most of them.
    swaps: usize,
    bytes: usize,
}

/// The way through a body with the return address on the stack.
struct Carry<'a> {
    program: &'a Program,
    copy: &'a Copy,
    len: usize,
    /// What lies above the address at a label, and the SWAPs up to there.
    known: HashMap<usize, (usize, usize)>,
    apart: Vec<(Range, Vec<Step>)>,
    swaps: usize,
}

#[derive(Clone, Copy, PartialEq)]
struct Here {
    above: usize,
    swaps: usize,
}

impl Program {
    fn body(&self, copy: &Copy, len: usize) -> Option<Body> {
        let range = copy.from..copy.from + len;
        let back = !self.steps[range.end - 1].item.ends();
        // An instruction that computes needs a witness, which goes by use.
        let moves = |op: u8| matches!(op, 0x00 | 0x50 | 0x52 | 0x56 | 0x5b | 0x5f..=0x9f | 0xf3 | 0xfd);
        let named = !back && !range.clone().chain(copy.apart.iter().cloned().flatten()).all(|at| moves(self.steps[at].item.op()) && !self.steps[at].item.whole());
        let sum = |steps: &[Step]| steps.iter().map(|s| s.item.size()).sum::<usize>();
        if !back && !named {
            let steps = self.steps[range].to_vec();
            return Some(Body { bytes: self.bytes(copy, len), steps, apart: Vec::new(), back, named, swaps: 0 });
        }
        // The address can start below some of the words that are read.
        (0..=if back { 3 } else { 1 }).filter_map(|early| {
            let mut carry = Carry { program: self, copy, len, known: HashMap::new(), apart: Vec::new(), swaps: 0 };
            let mut steps = Vec::new();
            let mut here = Here { above: 0, swaps: 0 };
            carry.lower(&mut steps, &mut here, early, false)?;
            let end = carry.block(range.clone(), here, &mut steps)?;
            if back {
                let mut here = end?;
                for k in 1..=here.above { carry.swap(&mut steps, &mut here, k)?; }
                steps.push(Step { item: Item::Hop, above: Some(0) });
            }
            let bytes = sum(&steps) - usize::from(back) + carry.apart.iter().map(|(_, s)| sum(s)).sum::<usize>();
            Some(Body { steps, apart: carry.apart, back, named, swaps: carry.swaps, bytes })
        }).min_by_key(|body| (3 * body.swaps + body.bytes, body.swaps))
    }
}

impl Carry<'_> {
    fn swap(&mut self, out: &mut Vec<Step>, here: &mut Here, k: usize) -> Option<()> {
        if !(1..=16).contains(&k) { return None; }
        out.push(Step { item: Item::Code(vec![0x8f + k as u8]), above: Some(here.above) });
        // Only the SWAP that reaches the address moves it, and only one from
        // the top moves the address.
        if here.above == k { here.above = 0; } else if here.above == 0 { here.above = k; }
        here.swaps += 1;
        self.swaps = self.swaps.max(here.swaps);
        Some(())
    }

    /// Bring the address below `by` more words, which stay in order unless
    /// they are the two of an operation that takes them in any.
    fn lower(&mut self, out: &mut Vec<Step>, here: &mut Here, by: usize, either: bool) -> Option<()> {
        for left in (0..by).rev() {
            match here.above {
                0 if either && by == 2 => return self.swap(out, here, 2),
                0 => {
                    // All at once: the address goes down and the others turn.
                    self.swap(out, here, left + 1)?;
                    for k in (1..=left).rev() { self.swap(out, here, k)?; }
                    return Some(());
                }
                1 if either && by == 1 => {
                    // Under both, in the other order.
                    self.swap(out, here, 1)?;
                    return self.swap(out, here, 2);
                }
                k => {
                    self.under(out, here, k)?;
                }
            }
        }
        Some(())
    }

    /// One word further down, from below `k` words.
    fn under(&mut self, out: &mut Vec<Step>, here: &mut Here, k: usize) -> Option<()> {
        self.swap(out, here, k)?;
        self.swap(out, here, k + 1)?;
        self.swap(out, here, k)
    }

    /// The code of `range` with the address carried along. Returns where it
    /// stands at the end, if the code comes to its end.
    fn block(&mut self, range: Range, start: Here, out: &mut Vec<Step>) -> Option<Option<Here>> {
        let mut here = Some(start);
        let mut at = range.start;
        while at < range.end {
            let item = &self.program.steps[at].item;
            if let &Item::Dest(label) = item {
                let known = self.known.get(&label).copied();
                here = Some(match (here, known) {
                    (Some(mut now), Some((above, swaps))) => {
                        let by = above.checked_sub(now.above)?;
                        self.lower(out, &mut now, by, false)?;
                        Here { above, swaps: now.swaps.max(swaps) }
                    }
                    (Some(now), None) => now,
                    (None, Some((above, swaps))) => Here { above, swaps },
                    (None, None) => return None,
                });
                out.push(Step { item: item.clone(), above: here.map(|h| h.above) });
                at += 1;
                continue;
            }
            let now = here.as_mut()?;
            if let &Item::Push(label) = item {
                let jump = &self.program.steps.get(at + 1)?.item;
                let test = match jump.op() { 0x56 => 0, 0x57 => 1, _ => return None };
                if now.above < test { self.lower(out, now, test, false)?; }
                let inside = (self.copy.from..self.copy.from + self.len).contains(&self.program.dest[label]);
                let arm = self.copy.apart.iter().find(|r| r.start == self.program.dest[label]).cloned();
                if let Some(&(above, _)) = self.known.get(&label) {
                    let by = above.checked_sub(now.above - test)?;
                    if by > 0 && test > 0 { return None; }
                    self.lower(out, now, by, false)?;
                }
                out.push(Step { item: item.clone(), above: Some(now.above) });
                out.push(Step { item: jump.clone(), above: Some(now.above + 1) });
                now.above -= test;
                let then = *now;
                let first = !self.known.contains_key(&label);
                let entry = self.known.entry(label).or_insert((then.above, then.swaps));
                entry.1 = entry.1.max(then.swaps);
                if let Some(arm) = arm {
                    if first {
                        let mut steps = Vec::new();
                        self.block(arm.clone(), then, &mut steps)?.is_none().then_some(())?;
                        self.apart.push((arm, steps));
                    }
                } else if !inside && !self.program.closes(self.program.dest[label], then.above, 0) {
                    return None;
                }
                if test == 0 { here = None; }
                at += 2;
                continue;
            }
            let op = item.op();
            let (take, give) = item.words()?;
            let mut item = item.clone();
            match op {
                0x80..=0x8f if take > now.above => {
                    if op == 0x8f { return None; }
                    item = Item::Code(vec![op + 1]);
                    out.push(Step { item, above: Some(now.above) });
                    now.above += 1;
                }
                0x90..=0x9f if take > now.above => {
                    if now.above == 0 { self.lower(out, now, 1, false)?; }
                    if take > now.above {
                        if op == 0x9f { return None; }
                        item = Item::Code(vec![op + 1]);
                    }
                    out.push(Step { item, above: Some(now.above) });
                }
                _ => {
                    if take > now.above {
                        let either = matches!(op, 0x01 | 0x02 | 0x14 | 0x16 | 0x17 | 0x18);
                        self.lower(out, now, take - now.above, either)?;
                    }
                    let ends = item.ends();
                    out.push(Step { item, above: Some(now.above) });
                    now.above = now.above - take + give;
                    if ends { here = None; }
                }
            }
            at += 1;
        }
        Some(here)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Assemble words: `x:` is a JUMPDEST, `@x` a push of its place in two
    /// bytes and `%x` in one, and anything else bytes in hex.
    fn program(text: &str) -> Program {
        let words: Vec<&str> = text.split_whitespace().collect();
        let (mut at, mut places) = (0, HashMap::new());
        for word in &words {
            if let Some(name) = word.strip_suffix(':') { places.insert(name, at); }
            at += if word.ends_with(':') { 1 } else if word.starts_with('@') { 3 } else if word.starts_with('%') { 2 } else { word.len() / 2 };
        }
        let (mut code, mut jumps) = (Vec::new(), BTreeMap::new());
        for word in words {
            if word.ends_with(':') {
                code.push(0x5b);
            } else if let Some(name) = word.strip_prefix('@') {
                jumps.insert(code.len() + 1, 2);
                code.push(0x61);
                code.extend((places[name] as u16).to_be_bytes());
            } else if let Some(name) = word.strip_prefix('%') {
                jumps.insert(code.len() + 1, 1);
                code.extend([0x60, places[name] as u8]);
            } else {
                code.extend(evmrun::from_hex(word));
            }
        }
        Program::parse(&code, &jumps, &HashSet::new(), &HashMap::new()).unwrap()
    }

    /// Outline a program, and hold it to the same output for each input, for
    /// at most `calls` times the gas of a call more.
    fn outlined(text: &str, inputs: &[Vec<u8>], calls: u64) -> (Program, Outlined) {
        let mut program = program(text);
        let before = program.bytecode().unwrap().code;
        let mut done = Outlined::default();
        while program.round(&mut done) {}
        let after = program.bytecode().unwrap().code;
        assert!(after.len() <= before.len());
        // A call has two words of its own at most, and a body one.
        let (low, high) = (depth::shared(&before, &[]).unwrap(), depth::shared(&after, &program.bytecode().unwrap().sites).unwrap());
        assert!((low..=low + 2).contains(&high), "{high} words for {low}");
        let (old, new) = (evmrun::World::new(&before), evmrun::World::new(&after));
        for input in inputs {
            let (a, b) = (old.call(input), new.call(input));
            assert_eq!((&a.output, a.error.is_some()), (&b.output, b.error.is_some()), "{input:?}");
            assert!(b.gas <= a.gas + calls * u64::from(CALL_GAS), "{} for {}", b.gas, a.gas);
        }
        (program, done)
    }

    fn words(xs: &[u64]) -> Vec<u8> {
        xs.iter().flat_map(|&x| U256::from(x).to_be_bytes::<32>()).collect()
    }

    const RETURN: &str = "5f 52 6020 5f f3";
    /// Takes two words and leaves `(a + b) * 7 + 0x1234..`, or reverts.
    const HELPER: &str = "81 81 01 90 50 90 50 6007 02 6b112233445566778899aabbcc 01";

    #[test]
    fn a_body_takes_the_place_of_its_copies() {
        let text = format!("5f35 6020 35 {HELPER} 6040 35 {HELPER} 6060 35 {HELPER} {RETURN}");

        let (program, done) = outlined(&text, &[words(&[1, 2, 3, 4]), words(&[9, 0, 7, 1 << 40])], 3);

        assert_eq!((done.bodies, done.calls), (1, 3));
        assert!(done.gas <= CALL_GAS);
        // One entry for each jump in and for each instruction of the body.
        let body = program.steps.iter().filter(|step| step.above.is_some()).count();
        assert_eq!(program.bytecode().unwrap().sites.len(), 3 + body);
    }

    #[test]
    fn a_call_that_goes_past_the_stack_limit_is_refused() {
        let deep = |n: usize| {
            let mut program = program(&format!("{} {HELPER} {HELPER} {HELPER} {RETURN}", "5f ".repeat(n)));
            let before = depth::shared(&program.bytecode().unwrap().code, &[]);
            while program.round(&mut Outlined::default()) {}
            let bytes = program.bytecode().unwrap();
            (before, depth::shared(&bytes.code, &bytes.sites))
        };

        let (before, after) = deep(1000);
        assert!(after.unwrap() > before.unwrap());
        // As many words as leave the code itself at the limit.
        let most = 1000 + 1024 - deep(1000).0.unwrap();
        let (before, after) = deep(most);
        assert_eq!(before, Ok(1024));
        assert!(after.unwrap_err().contains("exceeds 1024"));
    }

    #[test]
    fn a_wrong_return_or_label_is_refused() {
        // PUSH1 5, PUSH1 8, JUMP, JUMPDEST(5) STOP STOP, and at 8 a body.
        let code = [0x60, 5, 0x60, 8, 0x56, 0x5b, 0x00, 0x00, 0x5b, 0x56];
        let sites = [(4, 0), (8, 0), (9, 0)];

        assert_eq!(depth::shared(&code, &sites), Ok(2));
        for (at, byte, said) in [(1, 6, "no JUMPDEST for the jump at pc 9"), (3, 7, "no JUMPDEST for the jump at pc 4"), (8, 0x50, "no JUMPDEST"), (0, 0x5b, "stack underflow")] {
            let mut code = code;
            code[at] = byte;
            assert!(depth::shared(&code, &sites).unwrap_err().contains(said), "{at}");
        }
    }

    #[test]
    fn a_body_carries_the_address_past_branches() {
        // The sides of the test meet again, and another ends the call.
        let helper = |k: usize| format!("80 6003 10 @a{k} 57 6005 01 @b{k} 56 a{k}: 6b010203040506070809101112 01 b{k}: 80 6011 14 @r{k} 57");
        let revert = |k: usize| format!("r{k}: 6c01020304050607080910111213 5f 52 6020 5f fd");
        let text = format!("5f35 {} 6020 35 01 {} {RETURN} {} {}", helper(0), helper(1), revert(0), revert(1));

        let (_, done) = outlined(&text, &[words(&[1, 2]), words(&[4, 0]), words(&[12, 1]), words(&[7, 0]), words(&[7, 8])], 3);

        assert!(done.bodies >= 1 && done.calls >= 2, "{done:?}");
    }

    #[test]
    fn a_word_far_below_is_read_one_deeper() {
        let helper = "82 84 01 02 7f112233445566778899aabbcc1122334455667788990011223344556677889900 01 90 82 03 90";
        let text = format!("5f35 6020 35 6040 35 6060 35 {helper} {helper} 01 01 {RETURN}");

        let (_, done) = outlined(&text, &[words(&[5, 6, 7, 8])], 2);

        assert_eq!((done.bodies, done.calls), (1, 2));
    }

    #[test]
    fn a_label_of_one_byte_moves_with_the_code() {
        // The place that both tests jump to stands behind the copies.
        let text = format!("5f35 6020 35 {HELPER} 80 6007 11 %end 57 6040 35 {HELPER} 6060 35 {HELPER} 6060 35 %end 57 {RETURN} end: 6001 {RETURN}");

        let (_, done) = outlined(&text, &[words(&[1, 2, 3, 0]), words(&[0, 0, 5, 1])], 3);

        assert_eq!((done.bodies, done.calls), (1, 3));
    }

    #[test]
    fn an_end_that_computes_is_told_apart_by_a_number() {
        let end = "6040 35 6020 35 01 6b112233445566778899aabbcc 01 5f 52 6020 5f f3";
        let text = format!("5f35 @a 57 6001 {end} a: 5f {end}");

        let (program, done) = outlined(&text, &[words(&[0, 1, 2]), words(&[1, 1, 2])], 1);

        assert_eq!((done.bodies, done.calls), (1, 2));
        assert!(done.gas <= THERE);
        assert!(program.steps.iter().any(|step| step.above == Some(1)));
    }

    #[test]
    fn a_loop_and_a_place_entered_from_elsewhere_stay() {
        // The JUMPDEST in the middle of the second copy has another way in.
        let run = "6b112233445566778899aabbcc 01 6002 02";
        let looped = |k: usize| format!("h{k}: 6001 90 03 {run} 80 @h{k} 57 {run}");
        let text = format!("5f35 {} {} {RETURN}", looped(0), looped(1));

        let mut program = program(&text);
        let before = program.steps.iter().filter(|step| step.item.op() == 0x57).count();
        while program.round(&mut Outlined::default()) {}

        assert_eq!(program.steps.iter().filter(|step| step.item.op() == 0x57).count(), before);
        for (at, step) in program.steps.iter().enumerate() {
            if let Item::Push(label) = step.item {
                assert!(program.dest[label] > at || step.above.is_none(), "a jump back in a body");
            }
        }
    }
}
