//! Subroutines for code that a frame holds more than once. This pass works on
//! the instructions of a layout that is finished, whatever source they come
//! from: a helper that was inlined at several places is found where its copies
//! were laid out alike.
//!
//! The loop trial prices repeated code with the observed method weights
//! and trip counts. It may keep one use inline while sharing colder sites.
//! The size objective and the deployment limit can justify further calls.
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
//! `unify.rs` gives a body to copies that were laid out in different ways. A
//! build over the limit tries those first.
//!
//! A loop may move when its header is private and the return slot is
//! invariant on every back edge. The checker follows each use of the code.
use super::*;
use super::passes::{weights, Passes};
use super::unify::Shapes;

/// What a call may cost over the code in place: two pushes, two jumps, their
/// JUMPDESTs and three SWAPs for the return address.
const CALL_GAS: u32 = 33;

/// The gas of a call without any SWAP, and of one that does not come back.
pub(super) const THERE_AND_BACK: u32 = 24;
const THERE: u32 = 15;

/// The fewest bytes that a new body has to save.
const WORTH: isize = 12;

/// How many instructions two copies share at least.
const SEED: usize = 5;

#[derive(Clone, PartialEq, Debug)]
pub(super) enum Item {
    /// An instruction, or a sequence that stays whole (a closed call).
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
pub(super) enum Site {
    Ref(usize),
    Rom(usize),
    /// Where the region starts, which is a label once it is there.
    Region,
    Local(usize),
    /// An unresolved returning call, unique even for identical stubs.
    Remote(usize),
}

impl Item {
    pub(super) fn op(&self) -> u8 {
        match self {
            Item::Code(bytes) => bytes[0],
            Item::Push(_) | Item::Data(_) => 0x61,
            Item::Dest(_) => 0x5b,
            Item::Hop => 0x56,
        }
    }

    pub(super) fn size(&self) -> usize {
        match self {
            Item::Code(bytes) => bytes.len(),
            Item::Push(_) | Item::Data(_) => 3,
            Item::Dest(_) | Item::Hop => 1,
        }
    }

    /// a closed call, which leaves one word and has a jump of its own. With room
    /// after its REVERT it is longer.
    pub(super) fn whole(&self) -> bool {
        self.size() >= 27 && matches!(self.op(), 0x5f | 0x81)
    }

    /// How many words it takes from the stack and leaves there.
    pub(super) fn words(&self) -> Option<(usize, usize)> {
        if self.whole() { Some((if self.op() == 0x81 { 2 } else { 0 }, 1)) } else { depth::words(self.op()) }
    }

    /// The call ends here or goes elsewhere.
    pub(super) fn ends(&self) -> bool {
        matches!(self.op(), 0x00 | 0x56 | 0xf3 | 0xfd | 0xfe | 0xff)
    }
}

/// Added to `Step::above` in the region and at the jumps into it. It is no
/// body, so `Layout.sites` does not name its instructions.
const REGION: usize = 1 << 20;

/// An instruction and, in a body, how many words lie above the return address.
#[derive(Clone, PartialEq, Debug)]
pub(super) struct Step {
    pub item: Item,
    pub above: Option<usize>,
}

impl Step {
    pub(super) fn of(item: Item) -> Self { Step { item, above: None } }

    /// It is in a body already.
    pub(super) fn is_shared(&self) -> bool { self.above.is_some() || self.item == Item::Hop }
}

/// A stretch from `from` on, and what lies apart of it.
#[derive(Clone)]
pub(super) struct Copy {
    pub from: usize,
    pub apart: Vec<Range>,
}

pub(super) type Range = std::ops::Range<usize>;

/// How far two stretches are the same. `apart` has the arms that lie
/// elsewhere, each with the place of the jump to it, and `meets` the jumps
/// forward, with how far the stretch has to go to hold their targets.
#[derive(Default)]
struct Alike {
    len: usize,
    apart: Vec<(usize, Range, Range)>,
    meets: Vec<(usize, usize)>,
}

#[derive(Clone)]
pub(super) struct Program {
    pub steps: Vec<Step>,
    /// Where each label is, and the pushes of it.
    pub dest: Vec<usize>,
    pub pushes: Vec<Vec<usize>>,
    /// What passes each instruction, by its place in `kinds`.
    pub by: Vec<usize>,
    pub kinds: Vec<Passes>,
}

/// By what a round decides which copies to share, and what it has spent.
struct Sharing<'a> {
    objective: Objective,
    /// How many calls are expected, by the weights.
    calls: u64,
    /// What each arm of the dispatch may still pay. None is no limit.
    left: Option<Vec<u32>>,
    paid: Vec<Paid>,
    work: u128,
    /// The computations of the code that were laid out in different ways, where
    /// those get a body too. That is done before anything else.
    unify: Option<&'a Shapes>,
}

impl Sharing<'_> {
    /// All that repeats, whoever pays.
    fn all(opt: &Objective) -> Self {
        Sharing { objective: opt.at(Objective::PRICELESS), calls: 1, left: None, work: 0, paid: Vec::new(), unify: None }
    }

    /// Whether the calls of `by` can pay `gas` out of `left`. A turn has no
    /// number of times that it would pay.
    fn pays(by: &Passes, gas: u32, left: &mut Option<Vec<u32>>) -> bool {
        let Some(left) = left.as_mut().filter(|_| by.returns) else { return true };
        if by.turns || by.arms.iter().any(|&arm| left[arm] < gas) { return false; }
        by.arms.iter().for_each(|&arm| left[arm] -= gas);
        true
    }

    fn spend(&mut self, by: &Passes, gas: u32) {
        Self::pays(by, gas, &mut self.left);
        self.work = self.work.saturating_add(u128::from(by.heat) * u128::from(gas));
        for &arm in by.arms.iter().filter(|_| by.returns) {
            let Some(paid) = self.paid.get_mut(arm) else { continue };
            paid.calls += 1;
            *(if by.turns { &mut paid.turn } else { &mut paid.gas }) += gas;
        }
    }
}

/// What sharing costs a call of one method that returns, at most: where it
/// passes every shared piece that some way through the method does.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Paid {
    pub calls: usize,
    /// Once, and again in each turn of a loop.
    pub gas: u32,
    pub turn: u32,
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
    /// Separate ordered child certificates, in original source numbering.
    pub local: String,
    pub bodies: usize,
    /// Those of them for copies that were laid out in different ways.
    pub unified: usize,
    pub calls: usize,
    /// Of one call, at most.
    pub gas: u32,
    /// `<pc> <words above the return address>` for each instruction of a body
    /// and `<pc> 0` for each jump into one, for `Layout.sites`.
    pub sites: String,
    /// One entry per method, then the paths outside all methods (see passes).
    pub paid: Vec<Paid>,
}

/// Whether `fit` may give copies that were laid out in different ways one body
/// (`unify.rs`). It does so past the limit alone.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unify {
    Never,
    /// Where the code fits without them too and the calls then pay less.
    Cheaper,
    /// The same, and where nothing else fits: there is no other layout to go to.
    Last,
}

/// What `fit` came to.
#[derive(Debug)]
pub enum Fitted {
    /// Nothing is shared: the code fits as it is.
    AsItIs,
    Shared(Outlined),
    /// Still too many bytes with everything shared. The code is as it was.
    TooLarge(Least),
}

/// Why code was not shared.
#[derive(Debug)]
pub enum Unshared {
    /// The code of the region has a form that no place can enter.
    Region(&'static str),
    /// The code that was laid out does not read back, or not as what it is.
    Broken(String),
}

impl From<String> for Unshared {
    fn from(why: String) -> Self {
        Self::Broken(why)
    }
}

impl From<&str> for Unshared {
    fn from(why: &str) -> Self {
        Self::Broken(why.into())
    }
}

impl From<depth::Unfit> for Unshared {
    fn from(why: depth::Unfit) -> Self {
        let (depth::Unfit::Overflow(why) | depth::Unfit::Broken(why)) = why;
        Self::Broken(why)
    }
}

/// A code with everything shared that is over its limit.
#[derive(Clone, Copy, Debug)]
pub struct Least {
    pub bytes: usize,
    pub bodies: usize,
    pub calls: usize,
}

impl Structured {
    /// Put the code of the region that this enters after it, if there is one,
    /// and share what the code holds more than once. None where it stays as it
    /// was. With an error it does too.
    pub fn outline(&mut self, objective: &Objective, region: Option<Entered>) -> Result<Option<Outlined>, Unshared> {
        if self.fixed(region) { return Ok(None); }
        let mut program = self.program(region)?;
        let done = program.share(&mut Sharing::all(objective));
        Ok(self.take(&program, done, region)?)
    }

    /// What a caller has to know of this code, the frame of a region.
    pub fn callee(&self, args: usize) -> Result<Callee, Unshared> {
        let (_, peak) = Program::read(self)?.follow(args, 0)?;
        Ok(Callee { args, peak, gas: u32::try_from(self.gas).map_err(|_| Unshared::Region("a region costs too much"))? })
    }

    /// The code, with that of the region that it enters after it.
    fn program(&self, region: Option<Entered>) -> Result<Program, Unshared> {
        let mut program = Program::read(self)?;
        if let Some((region, callee)) = region {
            if !region.calls.is_empty() || !region.refs.is_empty() || !region.rom.is_empty() || region.relocs.iter().any(|r| !matches!(r.kind, RelocKind::Closed { .. })) {
                return Err(Unshared::Region("a region has a call or data of its own"));
            }
            program.enter(Program::read(region)?, callee.args)?;
        }
        Ok(program)
    }

    /// Recover inlined helpers in a nested loop before exploring layouts.
    /// Scheduling every copy independently can obscure the common body.
    /// Only keep a frame with a real unification, and only at a net saving
    /// under the deployment price and the estimated number of loop turns.
    /// An unavailable stack layout leaves the original frame intact.
    pub fn factor_loops(&mut self, objective: &Objective) -> Option<Outlined> {
        if self.fixed(None) || self.whole.turns.is_empty() { return None; }
        let mut program = self.program(None).ok()?;
        let weights = weights(self, objective);
        program.passed(self, &weights);
        // A failed selector lookup never reaches the loop.
        let calls = weights[..self.methods.len()].iter().sum::<u64>().max(1);
        let shapes = Shapes::of(&program);
        let done = program.share(&mut Sharing {
            objective: *objective, calls, left: None,
            work: 0, paid: vec![Paid::default(); weights.len()], unify: Some(&shapes),
        });
        if done.unified == 0 || self.linked_as(&program) >= self.linked().len() { return None; }
        self.take(&program, done, None).ok().flatten()
    }

    /// Link independent local frames while retaining the outer account's
    /// unresolved calls and argument counts in their original order.
    pub(super) fn link_effects(&mut self, local: &[(usize, usize)], frames: &[(procedure::Unit, Callee)], updates: usize)
        -> Result<Vec<(usize, usize)>, Unshared> {
        if self.objects || self.wide_offsets || self.relocs.iter().any(|r| !matches!(r.kind, RelocKind::CodeEnd(_))) {
            return Err("expected a local procedure schedule".into());
        }
        let mut program = Program::scheduled(self, local)?;
        self.calls.sort_unstable();
        let mut remote = Vec::new();
        let mut at = 0;
        for step in &mut program.steps {
            if step.item != Item::Data(Site::Region) { continue; }
            let &(_, number) = self.calls.get(at).ok_or("unexpected call")?;
            step.item = Item::Data(match region::update(number) {
                Some(i) => {
                    let (_, callee) = frames.get(i).ok_or("unknown frame")?;
                    if region::arity(number) != Some(callee.args) { return Err("wrong frame arity".into()); }
                    Site::Local(i)
                }
                None => {
                    remote.push(number);
                    Site::Remote(remote.len() - 1)
                }
            });
            at += 1;
        }
        if at != remote.len() + updates || at != self.calls.len() { return Err("missing call".into()); }
        for (i, (body, _)) in frames.iter().enumerate() {
            let mut child = Program::scheduled(&body.built, &body.sites)?;
            for step in &mut child.steps {
                if let Item::Data(Site::Ref(offset)) = &mut step.item {
                    *offset += self.data.len();
                }
            }
            self.data.extend_from_slice(&body.built.data);
            self.exact |= body.built.exact;
            program.append(Site::Local(i), child)?;
        }
        let mut sites = program.write(self)?;
        if remote.len() != self.calls.len() { return Err("missing outer call".into()); }
        for ((_, number), old) in self.calls.iter_mut().zip(remote) { *number = old; }
        // The inline certificate follows each use with its own return PC.
        // These are ordinary shared sites, without a separate region proof.
        for (_, depth) in &mut sites { *depth %= REGION; }
        Ok(sites)
    }

    /// The position of each local call is a property of final bytecode.
    /// Carry its site ordinal on the entry PUSH through label relocation.
    pub(super) fn link_local(&mut self, children: &[(&Structured, usize, usize)], targets: &[usize], quiet: &mut [usize])
        -> Result<(Vec<usize>, Vec<(usize, usize)>), Unshared> {
        // A local account has no image or immutable suffix. Only references
        // inside a frame's own table payload can move with that payload.
        for frame in std::iter::once(&*self).chain(children.iter().map(|c| c.0)) {
            if frame.refs.iter().any(|&(_, off)| off >= frame.data.len()) {
                return Err("local call references data outside its frame".into());
            }
        }
        let mut program = Program::read(self)?;
        self.calls.sort_unstable();
        let mut remote = Vec::new();
        let mut shallow = vec![usize::MAX; children.len()];
        for (&target, &depth) in targets.iter().zip(quiet.iter()) {
            shallow[target] = shallow[target].min(depth);
        }
        let mut sites = self.calls.iter();
        for at in 0..program.steps.len() {
            if program.steps[at].item != Item::Data(Site::Region) { continue; }
            let &(_, number) = sites.next().ok_or("missing local call")?;
            let Some(id) = region::update(number) else {
                program.steps[at].item = Item::Data(Site::Remote(remote.len()));
                remote.push(number);
                continue;
            };
            let child = *targets.get(id).ok_or("invalid local site")?;
            program.steps[at].item = Item::Data(Site::Local(child));
            program.steps[at].above = Some(id);
            // Postpone independent literals from the suspended tail
            // until the resume point. This costs no bytes or spills.
            let extra = quiet[id] - shallow[child];
            if extra > 0 && region::results(number) == 0
                && program.defer_tail(at, region::arity(number).ok_or("bad local arity")?, extra) {
                quiet[id] -= extra;
            }
        }
        for (i, &(child, args, results)) in children.iter().enumerate() {
            let mut body = Program::read(child)?;
            let (above, _) = body.follow(args, results)?;
            for (step, depth) in body.steps.iter_mut().zip(above) {
                step.above = depth.map(|n| REGION + n);
                if let Item::Data(Site::Ref(offset)) = &mut step.item {
                    *offset = offset.checked_add(self.data.len()).ok_or("local table offset overflow")?;
                }
            }
            self.data.extend_from_slice(&child.data);
            self.exact |= child.exact;
            program.append(Site::Local(i), body)?;
        }
        let mut pcs = vec![None; targets.len()];
        let mut sites = Vec::new();
        for (push, id) in program.write(self)? {
            if id >= REGION {
                sites.push((push, id - REGION));
                continue;
            }
            let slot = pcs.get_mut(id).ok_or("unknown local call")?;
            if slot.replace(push + 3).is_some() { return Err("duplicated local call".into()); }
        }
        if self.calls.len() != remote.len() { return Err("missing array stub".into()); }
        for ((_, number), original) in self.calls.iter_mut().zip(remote.iter().copied()) { *number = original; }
        // Child payloads can each fit PUSH2 but overflow it in combination.
        // Reject the trial before any infallible size or cost comparison.
        let bytes = try_link(self.code.clone(), &[(0, self)])?;
        if remote.is_empty() { depth::shared(&bytes, &sites)?; }
        let pcs = pcs.into_iter().collect::<Option<_>>().ok_or("missing local call")?;
        Ok((pcs, sites))
    }

    /// Outline only inside the current account. Keep remote calls in
    /// order and leave the final stack walk to the complete wrapper.
    pub(super) fn share_returning(&mut self, local: &[(usize, usize)], opt: &Options, budget: Option<usize>) -> Result<(Vec<(usize, usize)>, u128), String> {
        if self.objects || self.wide_offsets || self.relocs.iter().any(|r| !matches!(r.kind, RelocKind::CodeEnd(_))) {
            return Err("expected a local procedure schedule".into());
        }
        let mut program = Program::scheduled(self, local)?;
        let mut calls = 0;
        for step in &mut program.steps {
            // Relocation adds the child's input prefix to each fixed
            // calldata offset. Outlining the load apart from its literal
            // would turn it into a dynamic read with a different proof.
            if self.calls.is_empty() && step.item.op() == 0x35 && step.above.is_none() {
                step.above = Some(REGION);
            }
            if step.item == Item::Data(Site::Region) {
                step.item = Item::Data(Site::Remote(calls));
                step.above = Some(REGION);
                calls += 1;
            }
        }
        let objective = Objective::size(opt);
        program.passed(self, &weights(self, &objective));
        let mut sharing = Sharing::all(&objective);
        if let Some(limit) = budget {
            // Stop buying bytes as soon as the account can carry the
            // relocated frame. Count PUSH2 labels at their final width.
            loop {
                let bytes: usize = program.steps.iter().map(|s| s.item.size()).sum();
                if bytes <= limit { break; }
                if !program.round(&mut sharing, &mut Outlined::default(), Some(bytes - limit)) {
                    return Err("returning body exceeds its budget".into());
                }
            }
        } else {
            program.share(&mut sharing);
        }
        let mut sites = program.write(self)?;
        if self.calls.len() != calls { return Err("missing returning call".into()); }
        sites.retain(|&(_, depth)| depth < REGION);
        Ok((sites, sharing.work))
    }

    /// The two size probes from `fit`, without searching prices or building
    /// a witness. A scout only needs one layout inside its margin, so skip
    /// unification when sharing identical copies already gets there.
    pub fn scout_sizes(&self, objective: &Objective, cutoff: usize, unify: bool, region: Option<Entered>) -> Result<(usize, usize), Unshared> {
        let alone = self.linked().len();
        if self.fixed(region) { return Ok((alone, alone)); }
        let mut whole = self.program(region)?;
        let before = self.linked_as(&whole);
        if before <= cutoff { return Ok((before, before)); }
        let weights = weights(self, objective);
        whole.passed(self, &weights);
        let calls = weights.iter().sum::<u64>().max(1);
        let measure = |unify| {
            let mut program = whole.clone();
            program.share(&mut Sharing { calls, unify, ..Sharing::all(objective) });
            self.linked_as(&program)
        };
        let alike = measure(None);
        let least = if unify && alike > cutoff { alike.min(measure(Some(&Shapes::of(&whole)))) } else { alike };
        Ok((alike, least))
    }

    /// Share no more than it takes for the linked code to have at most `limit`
    /// bytes, 0 for no limit: what the calls expected pay the least for. Past
    /// it a byte is worth what it takes, so the least price at which the code
    /// fits is used and not that of `objective`. Within the limit a copy is
    /// shared at the given price, and only so far as `max_regress` leaves each
    /// method something to pay. A `region` is there in any case. Past the
    /// limit `others` says whether copies that were laid out in different ways
    /// get a body too.
    pub fn fit(&mut self, objective: &Objective, limit: usize, others: Unify, region: Option<Entered>) -> Result<Fitted, Unshared> {
        let alone = self.linked().len();
        if self.fixed(region) { return Ok(if limit > 0 && alone > limit { Fitted::TooLarge(Least { bytes: alone, bodies: 0, calls: 0 }) } else { Fitted::AsItIs }); }
        if region.is_none() && objective.max_regress == 0 && (limit == 0 || alone <= limit) { return Ok(Fitted::AsItIs); }
        let mut whole = self.program(region)?;
        let over = limit > 0 && self.linked_as(&whole) > limit;
        let weights = weights(self, objective);
        whole.passed(self, &weights);
        let calls = weights.iter().sum::<u64>().max(1);
        let share = |byte_gas: u128, left: Option<Vec<u32>>, unify: Option<&Shapes>| {
            let mut program = whole.clone();
            let mut sharing = Sharing { objective: objective.at(byte_gas), calls, left, work: 0, paid: vec![Paid::default(); weights.len()], unify };
            let done = program.share(&mut sharing);
            (program, done, sharing.work)
        };
        if !over {
            let left = self.methods.iter().map(|m| objective.max_regress.saturating_sub(m.paid)).chain([objective.max_regress]).collect();
            let (program, done, _) = share(objective.byte_gas, Some(left), None);
            return Ok(self.take(&program, done, region)?.map_or(Fitted::AsItIs, Fitted::Shared));
        }
        // What the calls pay for a price, if the code then fits.
        let fits = |byte_gas: u128, unify: Option<&Shapes>| {
            let (program, _, work) = share(byte_gas, None, unify);
            (self.linked_as(&program) <= limit).then_some((work, byte_gas))
        };
        let least = |unify: Option<&Shapes>| {
            let (all, done, _) = share(Objective::PRICELESS, None, unify);
            Least { bytes: self.linked_as(&all), bodies: done.bodies, calls: done.calls }
        };
        let cheapest = |unify: Option<&Shapes>| {
            let (mut low, mut high) = (0, 1);
            let mut best = fits(high, unify);
            while best.is_none() {
                (low, high) = (high, (high * 4).min(Objective::PRICELESS));
                best = fits(high, unify);
            }
            // To within a sixteenth. A price in between need not share a part of
            // what the higher one does, so the cheapest that fits is kept.
            while high - low > 1 + low / 16 {
                let middle = low + (high - low) / 2;
                match fits(middle, unify) {
                    Some(found) => { high = middle; best = best.min(Some(found)); }
                    None => low = middle,
                }
            }
            best.expect("a price at which it fits")
        };
        let alike = least(None);
        if others == Unify::Never || others == Unify::Cheaper && alike.bytes > limit {
            if alike.bytes > limit { return Ok(Fitted::TooLarge(alike)); }
            let (program, done, _) = share(cheapest(None).1, None, None);
            return Ok(self.take(&program, done, region)?.map_or(Fitted::AsItIs, Fitted::Shared));
        }
        let shapes = Shapes::of(&whole);
        let all = [(alike, None), (least(Some(&shapes)), Some(&shapes))];
        // The cheapest first, and of those that pay the same the one without.
        let mut found: Vec<_> = all.iter().filter(|(least, _)| least.bytes <= limit).map(|&(_, unify)| (cheapest(unify), unify)).collect();
        found.sort_by_key(|((paid, _), _)| *paid);
        let made: Vec<_> = found.into_iter().map(|((_, byte_gas), unify)| share(byte_gas, None, unify)).map(|(p,d,_)| (p,d)).collect();
        // Without a code to try, the fewest bytes say how far it is off. With
        // one that cannot be used, those without its bodies do.
        let least = if made.is_empty() { all.iter().map(|(least, _)| *least).min_by_key(|least| least.bytes).expect("two") } else { alike };
        Ok(self.first(made, region)?.unwrap_or(Fitted::TooLarge(least)))
    }

    /// Take the first of `made` that can be used. A body for copies laid out in
    /// different ways has its words in an order of its own, so a stack that was
    /// at its limit can be over it: such a code gives way. Any other failure is a
    /// bug, and so is that one without such a body: its copies were in place
    /// just before.
    fn first(&mut self, made: Vec<(Program, Outlined)>, region: Option<Entered>) -> Result<Option<Fitted>, Unshared> {
        for (program, done) in made {
            let unified = done.unified > 0;
            match self.take(&program, done, region) {
                Ok(done) => return Ok(Some(done.map_or(Fitted::AsItIs, Fitted::Shared))),
                Err(depth::Unfit::Overflow(_)) if unified => {}
                Err(why) => return Err(why.into()),
            }
        }
        Ok(None)
    }

    /// Nothing in it can move: a table of jump targets would have to as well.
    fn fixed(&self, region: Option<Entered>) -> bool {
        self.objects || self.wide_offsets || self.calls.is_empty() != region.is_none() || self.marks.iter().any(|(_, mark)| matches!(mark, Mark::Ways(_)))
    }

    /// Take `program` in place of the code, where it shares anything.
    fn take(&mut self, program: &Program, done: Outlined, region: Option<Entered>) -> Result<Option<Outlined>, depth::Unfit> {
        if done.bodies == 0 && region.is_none() { return Ok(None); }
        let mut new = self.clone();
        let sites = new.replace(program)?;
        *self = new;
        Ok(Some(Outlined { sites, ..done }))
    }

    pub(super) fn replace(&mut self, program: &Program) -> Result<String, depth::Unfit> {
        let mut sites = program.write(self)?;
        narrow(self, &mut sites);
        for r in &self.relocs {
            for (site, target) in rom::jumps(r.kind) {
                self.code[r.at + site..r.at + site + 2].copy_from_slice(&short(r.at + target)?);
            }
        }
        sites.sort_unstable();
        // `depth::frame` saw the code before a call had words of its own.
        let all: Vec<_> = sites.iter().map(|&(pc, above)| (pc, above % REGION)).collect();
        depth::shared(&self.code, &all)?;
        Ok(sites.iter().filter(|(_, above)| *above < REGION).map(|(pc, above)| format!("{pc} {above}\n")).collect())
    }

    /// How many bytes `outline` would leave.
    pub(super) fn outlined(&self, objective: &Objective) -> usize {
        let Ok(mut program) = Program::read(self) else { return self.linked().len() };
        program.share(&mut Sharing::all(objective));
        self.linked_as(&program)
    }

    /// How many bytes the linked code has with `program` for its own.
    fn linked_as(&self, program: &Program) -> usize {
        self.try_linked_as(program).unwrap_or_else(|_| self.linked().len())
    }

    pub(super) fn try_linked_as(&self, program: &Program) -> Result<usize, String> {
        let bytes = program.bytecode()?;
        let data = self.linked().len() - self.code.len();
        Ok(data + narrowed(&bytes.code, &bytes.jumps, &bytes.relocs))
    }
}

/// The data of a PUSH.
pub(super) fn push_len(op: u8) -> usize {
    if (0x60..=0x7f).contains(&op) { usize::from(op - 0x5f) } else { 0 }
}

const JUMP_TOO_LONG: &str = "a jump exceeds PUSH2";

impl Unshared {
    pub(super) fn address_overflow(&self) -> bool {
        matches!(self, Self::Broken(why) if why == JUMP_TOO_LONG || why == TOO_LONG)
    }
}

fn short(target: usize) -> Result<[u8; 2], &'static str> {
    u16::try_from(target).map(u16::to_be_bytes).map_err(|_| JUMP_TOO_LONG)
}

impl Program {
    pub(super) fn read(built: &Structured) -> Result<Self, String> {
        let whole = built.relocs.iter().filter(|r| matches!(r.kind, RelocKind::Closed { .. })).map(|r| (r.at, r.len)).collect();
        let data = built.refs.iter().map(|&(at, offset)| (at, Site::Ref(offset)))
            .chain(built.rom.iter().enumerate().flat_map(|(k, (_, sites))| sites.iter().map(move |&at| (at, Site::Rom(k)))))
            .chain(built.calls.iter().map(|&(at, _)| (at, Site::Region))).collect();
        let jumps = built.jumps.iter().map(|&at| (at, 2)).chain(built.thin.iter().map(|&at| (at, 1))).collect();
        Program::parse(&built.code, &jumps, &whole, &data)
    }

    // Attach return depths in the original byte numbering, before
    // narrow pushes become symbolic labels of a different width.
    fn scheduled(built: &Structured, sites: &[(usize, usize)]) -> Result<Self, String> {
        let mut program = Self::read(built)?;
        let mut depths: BTreeMap<_, _> = sites.iter().copied().collect();
        let mut pc = 0;
        for step in &mut program.steps {
            step.above = depths.remove(&pc);
            pc += if step.item.whole() { step.item.size() } else { 1 + push_len(built.code[pc]) };
        }
        if !depths.is_empty() { return Err("site inside an instruction".into()); }
        Ok(program)
    }

    /// The instructions of `code`: where it pushes a label, in how many bytes,
    /// where a sequence that stays whole starts and its length, and where the
    /// offset of data goes.
    fn parse(code: &[u8], jumps: &BTreeMap<usize, usize>, whole: &HashMap<usize, usize>, data: &HashMap<usize, Site>) -> Result<Self, String> {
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
            let len = whole.get(&at).copied().unwrap_or_else(|| 1 + push_len(code[at]));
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
        let by = vec![0; steps.len()];
        let mut program = Program { steps, dest, pushes: Vec::new(), by, kinds: vec![Passes::default()] };
        program.index();
        Ok(program)
    }

    /// Find what passes each instruction of the code just read from `built`.
    fn passed(&mut self, built: &Structured, weights: &[u64]) {
        let mut at = 0;
        let mut starts = HashMap::new();
        let mut size = built.jumps.iter().map(|&pc| (pc - 1, 3)).chain(built.thin.iter().map(|&pc| (pc - 1, 2))).collect::<HashMap<_, _>>();
        for (k, step) in self.steps.iter().enumerate() {
            starts.insert(at, k);
            at += size.remove(&at).unwrap_or(step.item.size());
        }
        let entries: Vec<_> = built.methods.iter().enumerate().filter_map(|(arm, m)| Some((arm, *starts.get(&m.entry?)?))).collect();
        let mut counts = HashMap::new();
        for (&head, lp) in &built.heat.heads {
            let trips = built.heat.trips(head);
            if let Some(&at) = starts.get(&lp.header) { counts.insert(at, (head, trips)); }
            if let Some(&at) = lp.body.and_then(|pc| starts.get(&pc)) { counts.insert(at, (head, trips)); }
        }
        (self.by, self.kinds) = self.passes(&entries, weights, &counts);
    }

    /// Put the code in place of what it was read from. Returns the sites.
    fn write(&self, built: &mut Structured) -> Result<Vec<(usize, usize)>, String> {
        let bytes = self.bytecode()?;
        // The model and the relocations name places of the code before.
        (built.marks, built.loops_at, built.thin) = Default::default();
        // Method costs keep their frequencies. Head and body PCs only
        // describe the inline layout, never the newly shared code.
        built.heat.heads.clear();
        built.heat.latches.clear();
        built.calls.clear();
        built.rom.iter_mut().for_each(|(_, sites)| sites.clear());
        built.refs.clear();
        built.methods.iter_mut().for_each(|m| m.entry = None);
        for (at, site) in bytes.data {
            match site {
                Site::Ref(offset) => built.refs.push((at, offset)),
                Site::Rom(k) => built.rom[k].1.push(at),
                Site::Region | Site::Local(_) => return Err("a jump into no region".into()),
                Site::Remote(i) if i == built.calls.len() => built.calls.push((at, i)),
                Site::Remote(_) => return Err("returning call moved out of order".into()),
            }
        }
        (built.code, built.jumps, built.relocs) = (bytes.code, bytes.jumps, bytes.relocs);
        Ok(bytes.sites)
    }

    /// Follow the frame of a region with `args` arguments. For each instruction
    /// from which it can still go back, how many words lie above the return
    /// address there, and the most words on the stack.
    fn follow(&self, args: usize, results: usize) -> Result<(Vec<Option<usize>>, usize), Unshared> {
        #[derive(Clone, Copy, PartialEq)]
        enum Word { Any, Back, Label(usize) }
        let mut above: Vec<Option<usize>> = vec![None; self.steps.len()];
        let mut from: Vec<(usize, usize)> = Vec::new();
        let mut returns: Vec<bool> = vec![false; self.steps.len()];
        let mut mixed = Vec::new();
        let mut stack = vec![Word::Any; args];
        stack.push(Word::Back);
        let (mut peak, mut todo) = (stack.len(), vec![(0, stack)]);
        while let Some((mut at, mut stack)) = todo.pop() {
            loop {
                let step = self.steps.get(at).ok_or("a region runs past its end")?;
                let here = stack.iter().rev().position(|&w| w == Word::Back).unwrap_or(REGION);
                if let Some(known) = above[at] {
                    if known != here { mixed.push(at); }
                    break;
                }
                above[at] = Some(here);
                let (take, give) = step.item.words().ok_or("unknown stack effect in a region")?;
                let below = stack.len().checked_sub(take).ok_or("stack underflow in a region")?;
                let top = stack.last().copied();
                match step.item.op() {
                    0x80..=0x8f => stack.push(stack[below]),
                    0x90..=0x9f => { let last = stack.len() - 1; stack.swap(below, last); }
                    _ => {
                        stack.truncate(below);
                        stack.resize(below + give, Word::Any);
                    }
                }
                if let Item::Push(label) = step.item { *stack.last_mut().expect("the label") = Word::Label(label); }
                peak = peak.max(stack.len());
                if matches!(step.item.op(), 0x56 | 0x57) {
                    match top {
                        Some(Word::Label(label)) => {
                            from.push((at, self.dest[label]));
                            todo.push((self.dest[label], stack.clone()));
                        }
                        Some(Word::Back) if step.item.op() == 0x56 && stack.len() == results => returns[at] = true,
                        _ => return Err(Unshared::Region("a region jumps to no label")),
                    }
                }
                if step.item.ends() { break; }
                from.push((at, at + 1));
                at += 1;
            }
        }
        let mut predecessors = vec![Vec::new(); self.steps.len()];
        for (a, b) in from { predecessors[b].push(a); }
        let mut pending: Vec<_> = (0..returns.len()).filter(|&i| returns[i]).collect();
        while let Some(b) = pending.pop() {
            for &a in &predecessors[b] {
                if !returns[a] { returns[a] = true; pending.push(a); }
            }
        }
        if returns.first() != Some(&true) { return Err(Unshared::Region("a region that never goes back")); }
        if mixed.iter().any(|&at| returns[at]) || above.iter().zip(&returns).any(|(above, back)| *back && *above == Some(REGION)) {
            return Err(Unshared::Region("a region has its return address at two depths, or nowhere"));
        }
        Ok((above.into_iter().zip(returns).map(|(above, back)| above.filter(|_| back)).collect(), peak))
    }

    /// Append the frame of a region and have each `Enter` jump there.
    fn enter(&mut self, region: Program, args: usize) -> Result<(), Unshared> {
        self.enter_at(Site::Region, region, args)
    }

    fn enter_at(&mut self, target: Site, mut region: Program, args: usize) -> Result<(), Unshared> {
        let (above, _) = region.follow(args, 0)?;
        for (step, depth) in region.steps.iter_mut().zip(above) {
            step.above = depth.map(|n| REGION + n);
        }
        self.append(target, region)
    }

    // [quiet literals, literal arguments, back, entry, jump, resume].
    // The unique incoming edge at resume must be this call's return.
    fn defer_tail(&mut self, at: usize, args: usize, extra: usize) -> bool {
        let Some(start) = at.checked_sub(1 + args + extra) else { return false };
        let Some(Item::Push(back)) = self.item(at - 1) else { return false };
        if self.item(at + 2) != Some(&Item::Dest(*back)) || self.pushes[*back].len() != 1
            || !self.steps[start..at-1].iter().all(|s| matches!(&s.item, Item::Code(v)
                if matches!(v.first(), Some(0x5f..=0x7f)) && v.len() == 1 + push_len(v[0]))) {
            return false;
        }
        self.steps[start..at + 3].rotate_left(extra);
        true
    }

    fn append(&mut self, target: Site, mut region: Program) -> Result<(), Unshared> {
        let labels = self.dest.len();
        if region.steps.first().map(|step| &step.item) == Some(&Item::Code(vec![0x5b])) {
            region.steps[0].item = Item::Dest(region.label());
        }
        let Some(&Item::Dest(entry)) = region.steps.first().map(|step| &step.item) else { return Err("a region starts with no JUMPDEST".into()) };
        for at in 0..self.steps.len() {
            if self.steps[at].item == Item::Data(target) {
                self.steps[at].item = Item::Push(labels + entry);
                self.steps[at + 1] = Step { item: Item::Hop, above: Some(REGION) };
            }
        }
        for Step {item, above} in region.steps {
            let item = match item {
                Item::Push(label) => Item::Push(labels + label),
                Item::Dest(label) => Item::Dest(labels + label),
                Item::Code(bytes) if bytes == [0x56] && above == Some(REGION) => Item::Hop,
                item => item,
            };
            self.steps.push(Step { item, above });
        }
        // `passed` finds what passes the steps of the region.
        self.by.resize(self.steps.len(), 0);
        self.dest.resize(labels + region.dest.len(), usize::MAX);
        self.index();
        Ok(())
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
                        let slice = bytes[0] == 0x81;
                        let wide = slice || bytes[1] == 0x61;
                        let room = bytes.len() - if slice { 30 } else if wide { 32 } else { 27 };
                        let kind = RelocKind::Closed { wide, room };
                        out.relocs.push(RelocSite { at: from, len: bytes.len(), kind, frame: 0 });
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

    pub(super) fn index(&mut self) {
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
    pub(super) fn parts(&self, at: usize) -> bool {
        let op = |k: usize| self.item(k).map_or(0, Item::op);
        !(at > 0 && matches!(self.item(at - 1), Some(Item::Push(_))))
            && !(at.saturating_sub(3)..at + 4).any(|k| matches!(op(k), 0x37 | 0x3c | 0x3e | 0x5e))
            // A table load can scale its index before the source offset,
            // then trim a subword after CODECOPY, PUSH0 and MLOAD.
            && !(at.saturating_sub(4)..=at + 4).any(|k| op(k) == 0x39)
            // The end of a frame that returns a buffer it counts.
            && !((at..at + 12).any(|k| op(k) == 0xf3) && (at.saturating_sub(12)..at + 12).any(|k| op(k) == 0x5f && op(k + 1) == 0x51))
    }

    /// Inside an existing procedure only straight-line fragments can
    /// become callees. They contain no labels, calls or control edges,
    /// so each extraction adds a new leaf to the call graph.
    fn leaf(&self, at: usize) -> bool {
        let step = &self.steps[at];
        matches!(step.item, Item::Code(_) | Item::Data(Site::Ref(_) | Site::Rom(_)))
            && !step.item.ends() && step.item.op() != 0x57
            && step.above.is_some_and(|n| n < REGION)
            && self.steps.get(at + 1).and_then(|s| s.above).is_some_and(|n| n < REGION)
    }

    /// Follow two stretches side by side.
    fn alike(&self, p: usize, q: usize) -> Alike {
        let mut found = Alike::default();
        let most = q - p;
        let mut i = 0;
        while i < most {
            let (Some(a), Some(b)) = (self.steps.get(p + i), self.steps.get(q + i)) else { break };
            if (a.above.is_some() && !self.leaf(p + i)) || (b.above.is_some() && !self.leaf(q + i)) { break; }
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
    /// at the same offset, one end that both have, or identical separate arms.
    #[allow(clippy::type_complexity)]
    fn targets(&self, (p, q): (usize, usize), i: usize, (x, y): (usize, usize), out: &mut (Vec<(Range, Range)>, Vec<usize>), depth: usize) -> bool {
        let (a, b) = (self.dest[x], self.dest[y]);
        // A local back edge is a reference to an already matched label.
        // The entire loop must move, including its private header (alone).
        if a >= p && b >= q && a - p == b - q && a < q {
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
    pub(super) fn closes(&self, mut at: usize, above: usize, depth: usize) -> bool {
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
    pub(super) fn alone(&self, copy: &Copy, len: usize) -> bool {
        let own = |at: usize| (copy.from..copy.from + len).contains(&at) || copy.apart.iter().any(|r| r.contains(&at));
        self.parts(copy.from) && self.parts(copy.from + len)
            && copy.apart.iter().all(|r| self.steps[r.start - 1].item.ends())
            && (copy.from..copy.from + len).chain(copy.apart.iter().cloned().flatten()).all(|at| match self.steps[at].item {
                Item::Dest(label) => self.pushes[label].iter().all(|&push| own(push)),
                _ => true,
            })
    }

    /// Share what `sharing` finds worth it, until nothing is.
    fn share(&mut self, sharing: &mut Sharing) -> Outlined {
        let mut done = Outlined::default();
        if let Some(shapes) = sharing.unify { self.unify(shapes, sharing, &mut done); }
        while self.round(sharing, &mut done, None) {}
        Outlined { paid: std::mem::take(&mut sharing.paid), ..done }
    }

    /// Of copies those to share, where the call of each leaves out so many
    /// bytes and costs so much gas (`costs`) and one body has `body` bytes: the
    /// ones that the fewest calls pass, as many as gain the most. `from` is where
    /// each starts. Returns the bytes saved.
    fn worth(&self, from: &[usize], costs: &[(isize, u32)], body: isize, sharing: &Sharing) -> Option<(isize, Vec<usize>)> {
        let by = |k: usize| &self.kinds[self.by[from[k]]];
        let mut order: Vec<usize> = (0..from.len()).collect();
        order.sort_by_key(|&k| by(k).heat);
        let (mut left, mut paid, mut saved, mut taken) = (sharing.left.clone(), 0u64, -body, Vec::new());
        let mut best: Option<(i128, isize, usize)> = None;
        for k in order {
            let (bytes, gas) = costs[k];
            if !Sharing::pays(by(k), gas, &mut left) { continue; }
            paid = paid.saturating_add(by(k).heat.saturating_mul(u64::from(gas)));
            saved += bytes;
            taken.push(k);
            let gain = sharing.objective.gain(saved, sharing.calls, paid, 1);
            if saved >= WORTH && gain > best.map_or(0, |best| best.0) { best = Some((gain, saved, taken.len())); }
        }
        let (_, saved, n) = best?;
        taken.truncate(n);
        taken.sort_unstable();
        Some((saved, taken))
    }

    /// `worth` for copies of the same `len` instructions, where one call has
    /// `site` bytes and the body `grown` more than a copy.
    fn alike_worth(&self, copies: &[Copy], len: usize, (site, grown, gas): (usize, isize, u32), sharing: &Sharing) -> Option<(isize, Vec<Copy>)> {
        let one = self.bytes(&copies[0], len) as isize;
        let from: Vec<usize> = copies.iter().map(|c| c.from).collect();
        let (saved, taken) = self.worth(&from, &vec![(one - site as isize, gas); copies.len()], one + grown, sharing)?;
        Some((saved, taken.into_iter().map(|k| copies[k].clone()).collect()))
    }

    /// Take the stretches that save the most, none of which has a part of
    /// another. False where none is left.
    fn round(&mut self, sharing: &mut Sharing, done: &mut Outlined, mut need: Option<usize>) -> bool {
        let mut seeds: HashMap<Vec<u8>, Vec<usize>> = HashMap::new();
        for at in 0..self.steps.len().saturating_sub(SEED) {
            if (self.steps[at].above.is_some() && !self.leaf(at)) || !self.parts(at) { continue; }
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
                        let Some((back, copies)) = self.stretch(p, len, &others) else { continue };
                        last = len;
                        let least = if back { (8, 2, THERE_AND_BACK) } else { (4, 1, THERE - 3) };
                        found.extend(self.alike_worth(&copies, len, least, sharing).map(|(saved, copies)| (saved, len, copies)));
                        break;
                    }
                }
            }
        }
        found.sort_by_cached_key(|(saved, len, copies)| {
            let price = need.map_or(0, |target| {
                let visits = copies.iter().map(|c| u128::from(self.kinds[self.by[c.from]].heat)).sum::<u128>();
                visits * 1024 / target.min(*saved as usize) as u128
            });
            (price, std::cmp::Reverse(*saved), *len, copies[0].from)
        });
        let mut used = vec![false; self.steps.len()];
        let mut edits: Vec<(Range, Vec<Step>, usize)> = Vec::new();
        let (mut bodies, mut bodies_by) = (Vec::new(), Vec::new());
        for (_, len, copies) in found {
            let ranges = || copies.iter().flat_map(|c| c.apart.iter().cloned().chain([c.from..c.from + len]));
            if ranges().flatten().any(|at| used[at]) { continue; }
            let Some(body) = self.body(&copies[0], len) else { continue };
            // The bytes and the gas of one call, now that the SWAPs are known.
            let site = if body.back { 8 } else if body.named { 6 } else { 4 };
            let gas = 3 * body.swaps as u32 + if body.back { THERE_AND_BACK } else if body.named { THERE } else { THERE - 3 };
            let grown = (1 + usize::from(body.back) + body.bytes) as isize - self.bytes(&copies[0], len) as isize;
            if gas > CALL_GAS { continue; }
            let Some((saving, kept)) = self.alike_worth(&copies, len, (site, grown, gas), sharing) else { continue };
            // The body is that of a copy that goes.
            let body = if kept[0].from == copies[0].from { body } else {
                let Some(body) = self.body(&kept[0], len) else { continue };
                body
            };
            let copies = kept;
            let ranges = copies.iter().flat_map(|c| c.apart.iter().cloned().chain([c.from..c.from + len]));
            ranges.flatten().for_each(|at| used[at] = true);
            let passed: Vec<Passes> = copies.iter().map(|c| self.kinds[self.by[c.from]].clone()).collect();
            passed.iter().for_each(|by| sharing.spend(by, gas));
            let by = self.kinds.len();
            self.kinds.push(passed.iter().skip(1).fold(passed[0].clone(), Passes::and));
            let plain = |item| Step { item, above: None };
            let entry = self.label();
            for (k, copy) in copies.iter().enumerate() {
                let mut call = Vec::new();
                let back = body.back.then(|| self.label());
                // A nested call changes the depth of the outer return
                // address. Restore its recorded depth at the continuation.
                let outer = self.steps[copy.from].above;
                if let Some(back) = back { call.push(Step { item: Item::Push(back), above: outer }); }
                if body.named { call.push(plain(Item::Code(push_bytes(U256::from(k))))); }
                call.push(Step { item: Item::Push(entry), above: outer.map(|n| n+1) });
                call.push(plain(Item::Hop));
                if let Some(back) = back {
                    let above = outer.and_then(|_| self.steps[copy.from + len].above);
                    call.push(Step { item: Item::Dest(back), above });
                }
                edits.push((copy.from..copy.from + len, call, self.by[copy.from]));
            }
            bodies.push(Step { item: Item::Dest(entry), above: (body.back || body.named).then_some(0) });
            bodies.extend(body.steps);
            bodies_by.resize(bodies.len(), by);
            edits.extend(body.apart.into_iter().map(|(range, steps)| (range, steps, by)));
            done.bodies += 1;
            done.calls += copies.len();
            done.gas = done.gas.max(gas);
            if let Some(left) = &mut need {
                *left = left.saturating_sub(saving as usize);
                if *left == 0 { break; }
            }
        }
        self.edit(edits, bodies, bodies_by)
    }

    /// Give computations that were laid out in different ways one body each
    /// (`unify.rs`), where that is worth it.
    fn unify(&mut self, shapes: &Shapes, sharing: &mut Sharing, done: &mut Outlined) {
        let found = shapes.unified(self, |moved| {
            let from: Vec<usize> = moved.copies.iter().map(|c| c.from).collect();
            let (_, kept) = self.worth(&from, &moved.costs, moved.bytes, sharing)?;
            kept.iter().for_each(|&k| sharing.spend(&self.kinds[self.by[from[k]]], moved.costs[k].1));
            Some(kept)
        });
        let mut edits: Vec<(Range, Vec<Step>, usize)> = Vec::new();
        let (mut bodies, mut bodies_by) = (Vec::new(), Vec::new());
        for (moved, kept) in found {
            let by = self.kinds.len();
            let passed = kept.iter().map(|&k| self.kinds[self.by[moved.copies[k].from]].clone()).reduce(|a, b| a.and(&b)).expect("two copies at least");
            self.kinds.push(passed);
            let entry = self.label();
            for &k in &kept {
                let (from, back, (before, behind)) = (moved.copies[k].from, self.label(), &moved.calls[k]);
                let call = [Item::Push(back), Item::Push(entry), Item::Hop, Item::Dest(back)].map(Step::of);
                edits.push((from..from + moved.len[k], [&before[..], &call, behind].concat(), self.by[from]));
                done.calls += 1;
                done.gas = done.gas.max(moved.costs[k].1);
            }
            // The copy that the labels are of may stay.
            let mut own: HashMap<usize, usize> = HashMap::new();
            for step in &moved.body { if let Item::Dest(label) = step.item { own.insert(label, self.label()); } }
            bodies.push(Step { item: Item::Dest(entry), above: Some(0) });
            bodies.extend(moved.body.iter().cloned().map(|step| Step { item: match step.item {
                Item::Push(label) => Item::Push(own.get(&label).copied().unwrap_or(label)),
                Item::Dest(label) => Item::Dest(own[&label]),
                item => item,
            }, ..step }));
            bodies_by.resize(bodies.len(), by);
            done.bodies += 1;
            done.unified += 1;
        }
        self.edit(edits, bodies, bodies_by);
    }

    /// Put each stretch's new code in its place and `bodies` behind all. False
    /// where there is none.
    fn edit(&mut self, mut edits: Vec<(Range, Vec<Step>, usize)>, bodies: Vec<Step>, bodies_by: Vec<usize>) -> bool {
        if edits.is_empty() { return false; }
        edits.sort_by_key(|(range, ..)| range.start);
        let (mut steps, mut by) = (Vec::with_capacity(self.steps.len()), Vec::with_capacity(self.steps.len()));
        let mut at = 0;
        for (range, new, own) in edits {
            steps.extend_from_slice(&self.steps[at..range.start]);
            by.extend_from_slice(&self.by[at..range.start]);
            steps.extend(new);
            by.resize(steps.len(), own);
            at = range.end;
        }
        steps.extend_from_slice(&self.steps[at..]);
        by.extend_from_slice(&self.by[at..]);
        steps.extend(bodies);
        by.extend(bodies_by);
        (self.steps, self.by) = (steps, by);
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

    /// The copies of the first `len` instructions from `p` on, and whether one
    /// body for them comes back to its caller.
    fn stretch(&self, p: usize, len: usize, others: &[(usize, Alike)]) -> Option<(bool, Vec<Copy>)> {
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
        Some((!self.steps[p + len - 1].item.ends(), copies))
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
        let mut kept = seen.iter();
        self.steps.retain(|_| *kept.next().expect("one for each"));
        let mut kept = seen.iter();
        self.by.retain(|_| *kept.next().expect("one for each"));
        self.index();
    }
}

impl Copy {
    /// The stretch without its arms, whose place it must not have.
    fn bare(&self) -> Copy {
        Copy { from: self.from, apart: Vec::new() }
    }
}

pub(super) struct Body {
    pub steps: Vec<Step>,
    pub apart: Vec<(Range, Vec<Step>)>,
    /// It comes back to its caller.
    pub back: bool,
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
    pub(super) fn body(&self, copy: &Copy, len: usize) -> Option<Body> {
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
                // Remember fallthrough even if the first jump to this label
                // appears later in the body.
                let state = here?;
                self.known.insert(label, (state.above, state.swaps));
                out.push(Step { item: item.clone(), above: Some(state.above) });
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
                if let Some(&(above, swaps)) = self.known.get(&label) {
                    // The call surcharge is paid once. Do not introduce
                    // stack moves on a cycle or change the header layout.
                    if self.program.dest[label] <= at && (now.above - test != above || now.swaps != swaps) {
                        return None;
                    }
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
pub(super) mod tests {
    use super::*;

    /// Assemble words: `x:` is a JUMPDEST, `@x` a push of its place in two
    /// bytes and `%x` in one, and anything else bytes in hex.
    pub fn program(text: &str) -> Program {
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
        Program::parse(&code, &jumps, &HashMap::new(), &HashMap::new()).unwrap()
    }

    /// Outline a program, and hold it to the same output for each input, for
    /// at most `calls` times the gas of a call more.
    fn outlined(text: &str, inputs: &[Vec<u8>], calls: u64) -> (Program, Outlined) { shared(text, inputs, (calls, CALL_GAS), false) }

    /// The same with bodies for copies laid out in different ways, or without.
    pub fn unified(text: &str, inputs: &[Vec<u8>], unify: bool) -> (Program, Outlined) { shared(text, inputs, (3, 60), unify) }

    fn shared(text: &str, inputs: &[Vec<u8>], (calls, gas): (u64, u32), unify: bool) -> (Program, Outlined) {
        let mut program = program(text);
        let before = program.bytecode().unwrap().code;
        let shapes = Shapes::of(&program);
        let done = program.share(&mut Sharing { unify: unify.then_some(&shapes), ..Sharing::all(&Objective::size(&Options::default())) });
        let after = program.bytecode().unwrap().code;
        assert!(after.len() <= before.len());
        // A call has two words of its own at most, and a body one. One of
        // `unify.rs` is laid out anew, and so are the moves around its calls.
        let (low, high) = (depth::shared(&before, &[]).unwrap(), depth::shared(&after, &program.bytecode().unwrap().sites).unwrap());
        assert!((low..=low + if done.unified > 0 { 4 } else { 2 }).contains(&high), "{high} words for {low}");
        let (old, new) = (evmrun::World::new(&before), evmrun::World::new(&after));
        for input in inputs {
            let (a, b) = (old.call(input), new.call(input));
            assert_eq!((&a.output, a.error.is_some()), (&b.output, b.error.is_some()), "{input:?}");
            assert!(b.gas <= a.gas + calls * u64::from(gas), "{} for {}", b.gas, a.gas);
        }
        (program, done)
    }

    pub fn words(xs: &[u64]) -> Vec<u8> {
        xs.iter().flat_map(|&x| U256::from(x).to_be_bytes::<32>()).collect()
    }

    const RETURN: &str = "5f 52 6020 5f f3";
    /// Takes two words and leaves `(a + b) * 7 + 0x1234..`, or reverts.
    const HELPER: &str = "81 81 01 90 50 90 50 6007 02 6b112233445566778899aabbcc 01";

    #[test]
    fn table_load_includes_the_scale_and_trim() {
        let p = program("6003 1b 610200 01 5f 39 5f 51 60c0 1c 00");
        assert!(p.parts(0));
        for edge in 1..10 {
            assert!(!p.parts(edge), "split table lookup at instruction {edge}");
        }
        assert!(p.parts(10));
    }

    #[test]
    fn repeated_panic_tails_are_not_a_loop_unification() {
        let (low, words) = super::super::tests::alike(3, 4);
        let opt = Options::default();
        let mut built = emit_structured(&low, &words.places, &opt, 0).unwrap();
        let panic = |code| format!("60{code} 6004 52 7f4e487b71{} 5f 52 6024 5f fd", "00".repeat(28));
        program(&format!("5f35 @bad 57 {} bad: {}", panic(11), panic(12))).write(&mut built).unwrap();
        built.whole.turns.push(1);
        let before = built.linked();
        let mut shared = built.clone();
        let done = shared.outline(&Objective::size(&opt), None).unwrap().unwrap();
        assert!(done.bodies > 0 && done.unified == 0);

        assert!(built.factor_loops(&Objective::gas(&opt)).is_none());
        assert_eq!(built.linked(), before);
    }

    #[test]
    fn sharing_charges_the_returning_arm_outside_the_method_table() {
        let (low, words) = super::super::tests::alike(3, 4);
        let opt = Options::default();
        let mut built = emit_structured(&low, &words.places, &opt, 0).unwrap();
        built.methods.clear();
        let text = format!("5f35 6020 35 {HELPER} 6040 35 {HELPER} 6060 35 {HELPER} {RETURN}");
        program(&text).write(&mut built).unwrap();
        let limit = built.linked().len() - 1;
        let Fitted::Shared(done) = built.fit(&Objective::size(&opt), limit, Unify::Never, None).unwrap()
            else { panic!("expected a shared fallback") };
        assert_eq!(done.paid.len(), 1);
        assert_eq!(done.paid[0].calls, 3);
        assert!(done.paid[0].gas > 0);
    }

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
            program.share(&mut Sharing::all(&Objective::size(&Options::default())));
            let bytes = program.bytecode().unwrap();
            (before, depth::shared(&bytes.code, &bytes.sites))
        };

        let (before, after) = deep(1000);
        assert!(after.unwrap() > before.unwrap());
        // As many words as leave the code itself at the limit.
        let most = 1000 + 1024 - deep(1000).0.unwrap();
        let (before, after) = deep(most);
        assert_eq!(before, Ok(1024));
        assert!(matches!(after, Err(depth::Unfit::Overflow(why)) if why.contains("exceeds 1024")));
    }

    #[test]
    fn a_code_with_bodies_for_other_layouts_gives_way_past_the_stack_limit_alone() {
        // Arrange: a good code, one that goes past the limit of the stack and
        // one that takes a word from an empty stack.
        let (low, words) = super::super::tests::alike(3, 4);
        let given = emit_structured(&low, &words.places, &Options::default(), 0).unwrap();
        let good = given.program(None).unwrap();
        let after = |op: u8, times: usize| {
            let mut program = good.clone();
            program.steps.splice(0..0, (0..times).map(|_| Step::of(Item::Code(vec![op]))));
            program
        };
        let (deep, bad) = (after(0x5f, 1025), after(0x50, 1));
        let first = |made: &[(&Program, usize)]| {
            let made = made.iter().map(|&(program, unified)| (program.clone(), Outlined { bodies: 1, unified, ..Outlined::default() })).collect();
            let mut built = given.clone();
            let found = built.first(made, None);
            (found, built.code == given.code)
        };
        let broken = |made: &[(&Program, usize)], said: &str| matches!(first(made), (Err(Unshared::Broken(why)), true) if why.contains(said));

        // Act and assert: with an error, or no code, it stays as it was.
        assert!(matches!(first(&[(&deep, 1)]), (Ok(None), true)));
        assert!(matches!(first(&[(&deep, 1), (&good, 0)]).0, Ok(Some(Fitted::Shared(done))) if done.unified == 0));
        assert!(broken(&[(&deep, 0)], "exceeds 1024"));
        assert!(broken(&[(&deep, 1), (&deep, 0)], "exceeds 1024"));
        // Any other failure is a bug, whatever the code has and whatever follows.
        assert!(broken(&[(&bad, 0)], "stack underflow"));
        assert!(broken(&[(&bad, 1)], "stack underflow"));
        assert!(broken(&[(&bad, 1), (&good, 0)], "stack underflow"));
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
            assert!(matches!(depth::shared(&code, &sites), Err(depth::Unfit::Broken(why)) if why.contains(said)), "{at}");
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
    fn writing_shared_code_retires_the_inline_loop_offsets_before_narrowing() {
        let (low, words) = super::super::tests::alike(3, 4);
        let mut built = emit_structured(&low, &words.places, &Options::default(), 0).unwrap();
        built.heat.heads.insert(1, LoopHeat {
            trips: Some(7), parents: vec![], fork: 1, header: built.code.len() - 1, body: None,
        });
        built.heat.latches.push(1);
        built.whole.visits = vec![7];

        let mut sites = program("@end 56 end: 00").write(&mut built).unwrap();
        narrow::apply(&mut built, &mut sites, None);

        assert!(built.heat.heads.is_empty() && built.heat.latches.is_empty());
        assert_eq!(built.whole.visits, [7]);
    }

    #[test]
    fn nested_turns_are_priced_once_per_enclosing_loop() {
        let p = program("5f outer: 6001 inner: 6002 @inner 57 @outer 57 6003 00");
        let (by, kinds) = p.passes(&[], &[1], &HashMap::new());
        let heat = |n| {
            let at = p.steps.iter().position(|s| s.item == Item::Code(vec![0x60, n])).unwrap();
            kinds[by[at]].heat
        };
        assert_eq!((heat(1), heat(2), heat(3)), (TURNS, TURNS * TURNS, 1));
        let (by, kinds) = p.passes(&[], &[5], &HashMap::from([(1, (1, 3)), (3, (3, 7))]));
        assert_eq!(kinds[by[2]].heat, 5 * 3);
        assert_eq!(kinds[by[4]].heat, 5 * 3 * 7);
        // When one latch still jumps to the head and another tests at
        // the foot, both destinations charge the same logical loop.
        let (by, kinds) = p.passes(&[], &[5], &HashMap::from([(1, (1, 3)), (3, (1, 3))]));
        assert_eq!(kinds[by[4]].heat, 5 * 3);
    }

    #[test]
    fn what_passes_an_instruction_is_read_off_the_jumps() {
        // Arrange: a dispatch to `a`, which has a loop and a test that
        // reverts, and to `b`. What names neither returns.
        let text = "5f35 80 6001 14 @a 57 80 6002 14 @b 57 6007 50 00 \
            a: 6005 h: 6001 90 03 80 @h 57 @r 57 6008 50 00 r: 6009 50 5f 5f fd b: 600a 50 00";
        let program = program(text);
        let at = |bytes: &[u8]| program.steps.iter().position(|step| step.item == Item::Code(bytes.to_vec())).unwrap();
        let entries = [(0, program.dest[pushed(&program, 0)]), (1, program.dest[pushed(&program, 1)])];

        // Act: `a` weighs 10 and `b` 3.
        let (by, kinds) = program.passes(&entries, &[10, 3, 1], &HashMap::new());

        // Assert
        let of = |bytes: &[u8]| { let by = &kinds[by[at(bytes)]]; (by.arms.clone(), by.turns, by.returns, by.heat) };
        assert_eq!(of(&[0x35]), (vec![0, 1, 2], false, true, 14));
        assert_eq!(of(&[0x60, 7]), (vec![2], false, true, 1));
        assert_eq!(of(&[0x60, 5]), (vec![0], false, true, 10));
        assert_eq!(of(&[0x03]), (vec![0], true, true, 10 * TURNS));
        assert_eq!(of(&[0x60, 8]), (vec![0], false, true, 10));
        assert_eq!(of(&[0x60, 9]), (vec![0], false, false, 0));
        assert_eq!(of(&[0x60, 10]), (vec![1], false, true, 3));
    }

    /// The label that the `k`th push of one in the code is of.
    fn pushed(program: &Program, k: usize) -> usize {
        program.steps.iter().filter_map(|step| if let Item::Push(label) = step.item { Some(label) } else { None }).nth(k).unwrap()
    }

    #[test]
    fn two_callers_share_a_leaf_inside_their_procedure() {
        // The two larger copies move first. Their common subexpression
        // can then move once more, with distinct outer continuations.
        let leaf = "7f112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00 01 6007 02 6005 01";
        let large = "7f50112233445566778899aabbccddeeff00112233445566778899aabbccddeeff";
        let pair = format!("{leaf} {large} 02 {leaf} 7f60112233445566778899aabbccddeeff00112233445566778899aabbccddeeff 01");
        let source = format!("5f35 {pair} 6010 01 {pair} {RETURN}");
        let (p, done) = outlined(&source, &[words(&[1]),words(&[42])], 6);
        assert!(done.bodies >= 2, "{:?}", p.steps);
        assert!(p.steps.windows(4).any(|w| w[2].item == Item::Hop
            && w[0].above.is_some() && w[3].above.is_some()
            && matches!(w[3].item, Item::Dest(_))));
    }

    #[test]
    fn a_returning_account_shares_only_enough_cold_copies_to_fit() {
        let run = |k| format!("7f{} 01 80 6001 02 01", format!("{k:02x}").repeat(32));
        let mut p = program(&format!("5f {} 6002 02 {} 6003 02 {} 6004 02 {} 00",
            run(1), run(1), run(2), run(2)));
        let before = p.bytecode().unwrap().code;
        p.kinds = [1, 100].map(|heat| Passes { heat, returns: true, ..Default::default() }).to_vec();
        let middle = p.steps.len() / 2;
        p.by[..middle].fill(1);
        let mut sharing = Sharing::all(&Objective::size(&Options::default()));
        let mut done = Outlined::default();
        assert!(p.round(&mut sharing, &mut done, Some(12)));
        let after = p.bytecode().unwrap().code;
        assert!(after.len() + 12 <= before.len());
        assert_eq!((done.bodies, done.calls), (1, 2));
        assert_eq!(sharing.work, 2 * u128::from(done.gas));
        assert_eq!(evmrun::World::new(&after).call(&[]).error, None);
    }

    #[test]
    fn two_cold_sites_share_while_the_hot_copy_stays_inline() {
        let mut p = program("6001 6002 6003 00");
        p.by = vec![0, 1, 2, 2];
        p.kinds = [1, 1000, 1].map(|heat| Passes { heat, returns: true, ..Default::default() }).to_vec();
        let objective = Objective::gas(&Options { runs: 100, byte_gas: 200, ..Options::default() });
        let trial = Sharing { objective, ..Sharing::all(&objective) };
        let (_, kept) = p.worth(&[0, 1, 2], &[(100, 24); 3], 108, &trial).unwrap();
        assert_eq!(kept, [0, 2]);
    }

    #[test]
    fn private_loops_can_return_to_independent_callers() {
        // Both copies count down and add the same constant once per turn.
        // The accumulated value and counter stay above the return slot.
        let body = |k| format!("6004 h{k}: 90 7f112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00 01 90 6001 90 03 80 @h{k} 57 50");
        let text = format!("5f35 {} {} {RETURN}", body(0), body(1));
        let (out, done) = outlined(&text, &[words(&[1]), words(&[255])], 2);
        assert_eq!((done.bodies, done.calls), (1, 2));
        assert_eq!(out.steps.iter().filter(|s| s.item.op() == 0x57).count(), 1);
    }

    #[test]
    fn a_loop_with_an_external_entry_cannot_move() {
        let p = program("5f35 @head 57 6004 head: 6001 90 03 80 @head 57 50 00");
        let head = p.dest[pushed(&p, 0)];
        let copy = Copy { from: head, apart: vec![] };
        assert!(!p.alone(&copy, p.steps.len() - head));
    }

    #[test]
    fn a_second_entry_to_the_loop_keeps_both_headers_in_place() {
        // The JUMPDEST in the middle of the second copy has another way in.
        let run = "6b112233445566778899aabbcc 01 6002 02";
        let looped = |k: usize| format!("h{k}: 6001 90 03 {run} 80 @h{k} 57 {run}");
        let text = format!("5f35 80 @h1 57 {} {} {RETURN}", looped(0), looped(1));

        let mut program = program(&text);
        let before = program.steps.iter().filter(|step| step.item.op() == 0x57).count();
        program.share(&mut Sharing::all(&Objective::size(&Options::default())));

        assert_eq!(program.steps.iter().filter(|step| step.item.op() == 0x57).count(), before);
        for (at, step) in program.steps.iter().enumerate() {
            if let Item::Push(label) = step.item {
                assert!(program.dest[label] > at || step.above.is_none(), "a jump back in a body");
            }
        }
    }
}
