use super::*;

pub(super) fn emit_arrays(frame: Frame<'_>, places: &Places, opt: &Options, base: usize) -> Result<Structured, LayoutError> {
    let low = frame.low;
    // A new base may change PUSH widths, the winning schedule and thus
    // scratch demand. Only advance, including when shapes are disabled.
    let probe = emit_whole(frame, places, &Options { array_base: 1 << 15, shapes: false, hot_frames: [None; 16], ..*opt }, base)?;
    let mut from = MemoryMap::array_base(&probe, opt);
    let mut attempts = 0;
    let mut built = loop {
        attempts += 1;
        let built = emit_whole(frame, places, &Options { array_base: from, ..*opt }, base)?;
        match MemoryMap::check_array(&built, opt, from) {
            Ok(()) => break built,
            Err(LayoutError::ScratchOverlap { needed, .. }) if needed > from && attempts < 4 => from = needed,
            Err(e) => return Err(e),
        }
    };
    built.grows = true;
    // Where the first array lies: the checker lays its regions from there.
    built.plan.lines_mut().insert(0, PlanLine::Raw(format!("REGIONS {from}")));
    // Its plan is followed against the copy with its arrays, whose bodies
    // keep the numbers the source gave them: the plan names them so.
    fn walk(low: &Lowered, places: &Places, source: &mut HashMap<usize, usize>) {
        for (l, lp) in low.loops.iter().enumerate() {
            source.insert(places.number[l], lp.number as usize);
            walk(&lp.body, &places.inner[l], source);
        }
    }
    let mut source = HashMap::new();
    walk(low, places, &mut source);
    if built.objects {
        for (_, id) in &mut built.calls { *id = *source.get(id).ok_or("missing source call")?; }
    }
    built.heat.counted = built.heat.counted.iter().filter_map(|(id, &n)| Some((*source.get(id)?, n))).collect();
    for line in built.plan.lines_mut() {
        if let PlanLine::Numbered { id, .. } = line {
            *id = *source.get(id).ok_or("missing source frame")?;
        }
    }
    Ok(built)
}

// Prefer the deepest counted bodies, leaving called functions to their
// own frame trials. A repeated body needs only one slot.
pub(super) fn focus_loops(body: &Lowered, slots: &mut [usize; 3]) {
    for lp in body.loops.iter().filter(|lp| lp.count.is_some()) {
        focus_loops(&lp.body, slots);
        let id = lp.number as usize;
        if !slots.contains(&id) {
            let Some(slot) = slots.iter_mut().find(|s| **s == usize::MAX) else { return };
            *slot = id;
        }
    }
}

pub(super) fn emit_whole(frame: Frame<'_>, places: &Places, opt: &Options, base: usize) -> Result<Structured, LayoutError> {
    let low = frame.low;
    let mut found = BTreeMap::new();
    gather(low, places, &mut found);
    let mut functions: BTreeMap<usize, Function> = BTreeMap::new();
    // A function writes its results where a hash takes them, and leaves
    // none on the stack, where every call of it is of that shape
    // (`fed_hashes`) and is made by code laid out once, the kernel's own
    // or another function's, and by no turn of a loop: then what many
    // calls return need not lie on the stack together.
    let units: Vec<(&Lowered, &Places)> = std::iter::once((low, places)).chain(found.values().map(|&(body, inside, _, _)| (body, inside))).collect();
    let mut into: BTreeMap<usize, Vec<u8>> = BTreeMap::new();
    let lands = |into: &BTreeMap<usize, Vec<u8>>, l: u32| into.get(&places.number[l as usize]).cloned();
    let mut wanted: BTreeMap<usize, Vec<u8>> = BTreeMap::new();
    for &number in found.keys().filter(|&&number| opt.land && !turn_calls(low, places, number, false)) {
        let sites = units.iter().flat_map(|&(unit, inside)| (0..unit.loops.len()).filter(move |&l| unit.loops[l].count.is_none() && inside.number[l] == number).map(move |l| part_lengths(unit, l as u32)));
        let lens: Vec<Option<Vec<u8>>> = sites.collect();
        if let Some(Some(first)) = lens.first().filter(|first| lens.iter().all(|other| other == *first)) {
            wanted.insert(number, first.clone());
        }
    }
    // All of them together, where that lays the bytes out: the results of
    // one function may lie beside another's in the same hash. Else one at
    // a time, each kept if the hashes still come out with it.
    let fits = |into: &BTreeMap<usize, Vec<u8>>| units.iter().all(|&(unit, inside)| fed_hashes(unit, &|l| into.get(&inside.number[l as usize]).cloned()).is_some());
    if fits(&wanted) {
        into = wanted;
    } else {
        for (number, lens) in wanted {
            into.insert(number, lens);
            if !fits(&into) {
                into.remove(&number);
            }
        }
    }
    let feeds = fed_hashes(low, &|l| lands(&into, l)).unwrap_or_default();
    let fed: Vec<usize> = feeds.iter().map(|fed| fed.hash).collect();
    // Each keeps its tables in memory of its own, after the words any of
    // them hashes or returns: a call leaves the caller's memory outside
    // what the function writes, and the checker holds it to that.
    let mut memory = MemoryMap::new(low, opt, &fed).base();
    let mut notes: Vec<String> = Vec::new();
    for (&number, &(body, inside, args, source)) in &found {
        let lens = into.get(&number).cloned().unwrap_or_default();
        // Shared helpers amortize a deeper search across all call sites.
        let hot_leaf = opt.objects && opt.bounded_joins && body.loops.is_empty() && body.ops.len() <= 64;
        let helper = if (hot_leaf || opt.hot) && body.ops.len() <= 96 {
            Options { beam: opt.beam.max(16), max_moves: opt.max_moves.max(5), max_swap: opt.max_swap.max(6), ..*opt }
        } else { *opt };
        // Sibling leaf frames never coexist. Reuse the low scratch window
        // for their streamed outputs and advertise the entire clobber range.
        let local_feed = opt.places == 0 && opt.cascade && opt.array_base == 0 && opt.rom_scratch == 0
            && body.loops.is_empty() && lens.is_empty() && !apart_hashes(body, &[], true).is_empty();
        let start = if local_feed { 0 } else { memory };
        let layout = |search: &Options| emit_unit(body.into(), inside, search, 0, Some((args, &lens)), &functions, start);
        let mut built = layout(&helper).map_err(|why| why.inside(source as usize))?;
        if (hot_leaf || opt.hot) && body.loops.is_empty() && body.ops.len() <= 96 {
            for pressure in [true, false] {
                for strict in [false, true] {
                    let trial = Options { beam: helper.beam.max(40), pressure, strict, ..helper };
                    if let Ok(other) = layout(&trial) {
                        if other.code.len() <= built.code.len() && other.gas < built.gas {
                            built = other;
                        }
                    }
                }
            }
        }
        // Compare complete functions with the same lowered graph, region
        // base and callee ABIs. Propagate only the winner's clobber set,
        // jump/data relocations and plan. Repeat on both scratch passes.
        if opt.objects && opt.hot_frames.contains(&Some(source)) {
            let mut hot = Options {
                beam: helper.beam.max(6),
                max_moves: 4,
                hot: true,
                shapes: true,
                again: 1_000_000,
                pin: true,
                immediate_offsets: true,
                entry_cost: true,
                fuse_count: true,
                align_turns: true,
                read_schedule: true,
                limit: work_done().saturating_add(6_000_000),
                ..helper
            };
            focus_loops(body, &mut hot.hot_bodies);
            let tiny = body.loops.is_empty() && built.code.len() <= 256;
            if tiny {
                hot.beam = if opt.deep_hot { 192 } else { 128 };
                hot.max_moves = if opt.deep_hot { 7 } else { 6 };
                if opt.deep_hot {
                    hot.max_swap = 12;
                    hot.lookahead = 6;
                    hot.slack = 1;
                }
            }
            let start_work = work_done();
            let price = |b: &Structured| (b.gas_at, b.gas, b.code.len());
            for strict in [false, true] {
                if strict && !tiny && work_done() - start_work > hot.again {
                    break;
                }
                if tiny {
                    hot.limit = work_done().saturating_add(8_000_000);
                }
                if let Ok(other) = layout(&Options {
                    strict,
                    pressure: strict && tiny,
                    ..hot
                }) {
                    if price(&other) < price(&built) {
                        built = other;
                    }
                }
            }
        }
        // What it may write: where it and what it calls hash, and its tables.
        let mut writes = vec![(0, MemoryMap::words(body.scratch())), (start, built.memory_end)];
        if opt.rom_scratch != 0 { writes.push((opt.rom_scratch, MemoryMap::slot(opt.rom_scratch, 1))); }
        writes.extend(body.loops.iter().zip(&inside.number).filter(|(lp, _)| lp.count.is_none()).flat_map(|(_, n)| functions.get(n).map(|f| f.writes.clone()).unwrap_or_default()));
        memory = memory.max(built.memory_end);
        notes.extend(built.notes.iter().map(|note| format!("function {number} {note}")));
        functions.insert(number, Function { args, results: if lens.is_empty() { body.outputs.len() } else { 0 }, built, into: lens, writes });
    }
    // The graph of a region is a frame that a caller enters.
    let own = region::arguments(low)?;
    let mut main = emit_unit(frame, places, opt, base, own.map(|args| (args, &[][..])), &functions, memory)?;
    // Main has no FN number. Its sentinel cannot alias a source u32.
    if opt.objects && opt.hot_frames.contains(&Some(usize::MAX)) {
        let mut hot = Options {
            hot: true, beam: opt.beam.max(4), read_schedule: true,
            limit: work_done().saturating_add(6_000_000), ..*opt
        };
        focus_loops(low, &mut hot.hot_bodies);
        if let Ok(other) = emit_unit(frame, places, &hot, base, None, &functions, memory) {
            if (other.gas_at, other.gas, other.code.len()) < (main.gas_at, main.gas, main.code.len()) {
                main = other;
            }
        }
    }
    let mut peaks = HashMap::new();
    if let Some(r) = opt.region {
        for &(_, id) in &main.calls {
            if let Some(args) = region::arity(id) {
                if args > r.args { return Err("too many arguments to region".into()); }
                peaks.insert(id, depth::Summary { inputs: args + 1, results: region::results(id), peak: r.peak });
            }
        }
    }
    for (&number, f) in &functions {
        let inputs = f.args + 1 + usize::from(!f.into.is_empty());
        let mut summary = depth::frame(&f.built, 0, inputs, f.results, &peaks)
            .map_err(|why| LayoutError::StackDepth(why).inside(found[&number].3 as usize))?;
        if opt.project && f.into.is_empty() {
            summary.include_stub(opt.array_base != 0);
        }
        peaks.insert(number, summary);
    }
    depth::frame(&main, base, own.map_or(0, |args| args + 1), own.map_or(0, |_| region::returned(low).len()), &peaks).map_err(LayoutError::StackDepth)?;
    if base == 0 && !main.wide_offsets && low.ops.iter().any(|op| matches!(op, LOp::Effect(..))) {
        narrow::apply(&mut main, &mut [], frame.analysis.map(|a| &a.jumps));
    }
    main.notes.extend(notes);
    // Decide while every FN is still an independent PC-zero unit. Even
    // the last frame of a large project has only local PUSH2 operands.
    let size = main.code.len() + functions.values().map(|f| f.built.code.len()).sum::<usize>();
    let data = main.data.len() + functions.values().map(|f| f.built.data.len()).sum::<usize>();
    main.objects = opt.project && (opt.objects
        || !opt.allow_oversize && (size > crate::pack::CODE_LIMIT || size + data > 65536));
    if !main.objects && !main.wide_offsets && base.saturating_add(size).saturating_add(data) > 65536 {
        if opt.region.is_some() && functions.is_empty() {
            rom::append_data(&mut main.data, &mut main.relocs, low)?;
            return Err(LayoutError::Unlinked { code: size, data: main.data.len() });
        }
        return Err("layout beyond PUSH2".into());
    }
    let mut entries: HashMap<usize, usize> = HashMap::new();
    for (&number, function) in &mut functions {
        if main.wide_offsets && !main.objects {
            wide::widen_frame(&mut function.built, base + main.code.len())?;
        }
        main.caller_end = main.caller_end.max(function.built.caller_end);
        let start = main.code.len();
        entries.insert(number, base + start);
        // For a function that writes at an address: the bounds it asks of
        // it, above all it writes and reads at literal offsets, and how
        // many bytes from it on it may write.
        let at = if function.into.is_empty() {
            if opt.frame_order == 0 { String::new() } else { format!(" ORDER {}", opt.frame_order) }
        } else {
            let reach = function.into.iter().map(|&len| len as usize).sum::<usize>() - *function.into.last().expect("a result") as usize + 32;
            format!(" {} {ADDRESS_BELOW} {reach}", function.built.memory_end)
        };
        main.plan.lines_mut().push(PlanLine::Numbered { head: "FN", id: number, rest: format!("{} {} {}{at}", base + start, function.args, function.results) });
        main.plan.lines_mut().extend(function.built.plan.lines().iter().cloned());
        main.relocs.extend(function.built.relocs.iter().map(|r| RelocSite { frame: start, ..r.moved(start) }));
        main.code.extend(&function.built.code);
        for &at in function.built.jumps.iter().filter(|_| !main.objects) {
            let (target, _) = wide::target(&main.code, start + at).ok_or("invalid frame jump")?;
            wide::patch(&mut main.code, start + at, base + start + target)?;
        }
        // Retain relocation sites when the finished layout is partitioned.
        main.jumps.extend(function.built.jumps.iter().map(|at| start + at));
        main.calls.extend(function.built.calls.iter().map(|&(at, called)| (start + at, called)));
        main.loops_at.extend(function.built.loops_at.iter().map(|&(at, gas)| (start + at, gas)));
        main.marks.extend(function.built.marks.iter().map(|(at, mark)| (start + at, mark.moved(start))));
        main.refs.extend(function.built.refs.iter().map(|&(at, offset)| (start + at, main.data.len() + offset)));
        main.data.extend(&function.built.data);
    }
    if main.objects { return Ok(main); }
    for &(at, number) in main.calls.iter().filter(|(_, number)| region::arity(*number).is_none()) {
        let entry = *entries.get(&number).ok_or("missing function entry")?;
        wide::patch(&mut main.code, at, entry)?;
    }
    Ok(main)
}

/// Whether a turn of a loop calls function `number`: of a loop of `low`
/// or of a body inside it, or `low` itself where it is a loop's body
/// (`turn`).
fn turn_calls(low: &Lowered, places: &Places, number: usize, turn: bool) -> bool {
    low.loops.iter().enumerate().any(|(l, lp)| (turn && lp.count.is_none() && places.number[l] == number) || turn_calls(&lp.body, &places.inner[l], number, lp.count.is_some()))
}

/// The lengths of the parts of a hash that the results of call `l` are, if
/// they are consecutive parts of one, each from its first byte.
fn part_lengths(low: &Lowered, l: u32) -> Option<Vec<u8>> {
    let first = low.ops.iter().position(|op| *op == LOp::LoopOut(l, 0))? as u32;
    let count = low.loops[l as usize].body.outputs.len();
    low.ops.iter().find_map(|op| match *op {
        LOp::HashOf(parts) => {
            let (words, cuts) = (parts.words(), parts.cuts());
            let at = words.iter().position(|&w| w == first)?;
            (at + count <= cuts.len()).then(|| cuts[at..at + count].iter().map(|&(_, len)| len).collect())
        }
        _ => None,
    })
}

/// The kernel itself, or with `function` the body of a function of so many
/// arguments, which starts with them and a return address on the stack and
/// ends by jumping there with its results in their place: on the stack,
/// or, where the lengths of the parts they are in a hash are given, in
/// memory at an address it finds under its arguments.
fn emit_unit(frame: Frame<'_>, places: &Places, opt: &Options, base: usize, function: Option<(usize, &[u8])>, functions: &BTreeMap<usize, Function>, memory: usize) -> Result<Structured, LayoutError> {
    let low = frame.low;
    let mut best = emit_unit_as(frame, places, opt, base, function, functions, memory)?;
    if function.is_some() { return Ok(best); }

    let forks = low.ops.iter().any(|op| matches!(op, LOp::Ite(..)));
    let compact = if opt.array_base != 0 {
        forks && low.ops.iter().any(|op| matches!(op, LOp::HashMem(..)))
    } else {
        low.requires.iter().any(|&(id, ref data, _)| data.is_empty() && matches!(low.ops[id as usize], LOp::IsZero(_)))
            || low.ops.iter().any(|op| matches!(op, LOp::Ite(c, ..) if matches!(low.ops[*c as usize], LOp::IsZero(_))))
    };
    let countdown = opt.array_base == 0 && !forks && low.loops.iter().any(|lp| lp.count.is_some());
    // Scouting straight turns prices them before emission. Apply their
    // comparison savings only once the loop orders have been chosen.
    let orient = opt.shapes && opt.array_base == 0 && low.loops.iter().filter(|lp| lp.count.is_some()).nth(1).is_some()
        && best.code.windows(2).any(|w| matches!(w, [0x90, 0x10 | 0x12]));
    if !compact && !countdown && !orient { return Ok(best); }

    // Keep the winning loop orders and decrement positions. Trying a
    // different stack prefix must not exhaust later searches' work budget.
    let work = work_done();
    let flag = super::UNTRIED.with(|f| f.get());
    for (enabled, hoist, dual) in [(countdown, true, false), (compact, false, false), (orient, false, true)] {
        if !enabled { continue; }
        let variant = if dual { Variant { orient_turns: true, ..best.variant } }
            else { Variant { compact, hoist, ..best.variant } };
        let trial = emit_with(low.into(), places, opt, base, &[], &best.shapes, function, functions, memory, variant, None);
        super::WORK.with(|w| w.set(work));
        super::UNTRIED.with(|f| f.set(flag));
        let Ok(mut new) = trial else { continue };
        // The price includes one turn. For a fixed layout, discounting a
        // turn must also leave the zero-turn cost no higher.
        let turns = |s: &Structured| s.turns.iter().map(|&n| u64::from(n)).sum::<u64>();
        let safe = if dual { new.gas + turns(&best) <= best.gas + turns(&new) }
            else { new.turns == best.turns };
        if safe && new.improves(&best) {
            // Empty arms and peeled tests often have no witnesses.
            for line in new.plan.lines_mut() {
                line.trim_end();
            }
            new.notes = best.notes;
            best = new;
        }
    }
    Ok(best)
}

pub(super) fn ordered_tree(low: &Lowered) -> Result<Lowered, LayoutError> {
    // Only Check/Panic on an explicit effect edge may guard this frame.
    // The independent requirement scheduler has no order relative to SSTORE.
    if !low.requires.is_empty() {
        return Err("ordered guards must be effects".into());
    }
    // Use the region planner's binary fork for control only. Keep the
    // original effect nodes in both graphs and in the fact certificates.
    let mut tree = low.clone();
    let mut forks = Vec::new();
    if low.ops.iter().any(|op| matches!(op, LOp::Effect(crate::graph::Effect::Select | crate::graph::Effect::Join, ..))) {
        super::turns::plan(&mut tree);
        super::meets::plan(&mut tree);
        for (id, op) in tree.ops.iter_mut().enumerate() {
            if let LOp::Effect(crate::graph::Effect::Select | crate::graph::Effect::Join, args, _) = *op {
                let [c, y, n] = args.words()[..] else { return Err("invalid selector".into()) };
                *op = LOp::Ite(c, y, n);
                forks.push(id);
            }
        }
    }
    super::polarity::plan(&mut tree, &forks);
    Ok(tree)
}

fn emit_unit_as(frame: Frame<'_>, places: &Places, opt: &Options, base: usize, function: Option<(usize, &[u8])>, functions: &BTreeMap<usize, Function>, memory: usize) -> Result<Structured, LayoutError> {
    let low = frame.low;
    let price = |built: &Structured| if opt.objects { u128::from(built.gas) }
        else { Objective::gas(opt).total(built.code.len(), 1, built.gas.into()) };
    // Keep the topological order of effects. Still search stack layouts
    // and reconcile branch exits with the ordinary structured scheduler.
    if low.ops.iter().any(|op| matches!(op, LOp::Effect(..))) {
        let local;
        let tree = if let Some(analysis) = frame.analysis {
            analysis.tree.get_or_init(|| ordered_tree(low)).as_ref().map_err(Clone::clone)?
        } else {
            local = ordered_tree(low)?;
            &local
        };
        return emit_shaped(Frame { low: tree, ..frame }, places, opt, base, function, functions, memory, Variant::default());
    }
    if opt.pressure {
        let mut tests = HashSet::new();
        let together = low.ops.iter().any(|op| matches!(op, LOp::Ite(c, ..) if !tests.insert(*c)));
        return emit_shaped(frame, places, opt, base, function, functions, memory, Variant { together, ..Variant::default() });
    }
    // When dispatch guards every requirement and result, separate
    // diamonds speculate sibling work and enumerate impossible paths.
    // Lay out the common fork first. Fall back if dependencies or failure
    // barriers prevent grouping.
    if let Some(&out) = low.outputs.first() {
        if let LOp::Ite(test, ..) = low.ops[out as usize] {
            let same = |&id: &u32| matches!(low.ops[id as usize], LOp::Ite(c, ..) if c == test);
            if low.requires.len() > 1 && low.requires.iter().all(|(id, _, args)| args.is_empty() && same(id)) {
                let grouped = Variant { together: true, ..Variant::default() };
                // Dynamic ABI returns include constant padding. Keep the
                // guarded status and return lanes on the same fork even
                // when that fork needs the bounded stack retry.
                if low.outputs.iter().all(|&id| same(&id) || matches!(low.ops[id as usize], LOp::Num(_) | LOp::Const(_)))
                    && low.ops.iter().any(|op| matches!(op, LOp::Pre(..))) {
                    return emit_shaped(frame, places, opt, base, function, functions, memory, grouped);
                }
                if low.outputs.iter().all(same) {
                    if let Ok(built) = emit_shaped(frame, places, opt, base, function, functions, memory, grouped) {
                        return Ok(built);
                    }
                }
            }
        }
    }
    // Large independent hash chains have a compact layout only when
    // the arms share tails. Try that form before enumerating diamonds.
    if opt.cascade && low.ops.len() > 512 && apart_hashes(low, &[], true).iter().any(|fed| {
        matches!(low.ops[fed.hash], LOp::HashOf(parts)
            if parts.words().iter().filter(|&&x| matches!(low.ops[x as usize], LOp::Ite(..))).count() > 16)
    }) {
        for late in [false, true] {
            let variant = Variant { ways: true, late, ..Variant::default() };
            if let Ok(built) = emit_shaped(frame, places, opt, base, function, functions, memory, variant) {
                if built.code.len() <= 24576 { return Ok(built); }
            }
        }
    }
    let as_written = emit_shaped(frame, places, opt, base, function, functions, memory, Variant::default());
    // With a small explicit move budget, avoid enumerating combinations
    // of speculative layouts over a large, deeply nested region graph.
    if !opt.shapes && opt.max_moves < 4 && low.ops.len() > 512 && opt.array_base > 0 {
        return as_written.or_else(|_| emit_shaped(frame, places, opt, base, function, functions, memory,
            Variant { together: true, ..Variant::default() }));
    }
    if !low.ops.iter().any(|op| matches!(op, LOp::Ite(..))) {
        // With no branch the order as written is the only one tried, until
        // no copy of the kernel is laid out (`Options::by_need`): then, where
        // it fails, each operation is run where the first that reads it
        // needs it. A value read once, long after the source computes it,
        // does not wait on the stack under what is computed between.
        if as_written.is_err() && needed_order(low).is_some() {
            if !opt.by_need {
                super::untried();
                return as_written;
            }
            let needed = needed_order(low).and_then(|_| emit_shaped(frame, places, opt, base, function, functions, memory, Variant { needed: true, ..Variant::default() }).ok()).map(|mut built| {
                built.notes = vec!["laid out with each operation where it is first needed".into()];
                built
            });
            return needed.ok_or(()).or(as_written);
        }
        return as_written;
    }
    // A kernel that branches is laid out again with what a branch reads
    // computed just before it, with the parts every hash takes stored
    // before the first branch, with each chain of tests of one node as a
    // jump by a table, and with each two and all three of these: the
    // cheapest is kept, by gas on the costlier path over `runs` calls plus
    // 200 a byte (execution alone for objects). A smaller version must not make
    // some way through dearer.
    let none_dearer = |new: &Structured, old: &Structured| new.paths.len() == old.paths.len() && new.paths.iter().zip(&old.paths).all(|(new, old)| new <= old);
    let mut best = as_written;
    let first: Option<(u64, Vec<u32>)> = best.as_ref().ok().map(|built| (built.gas, built.paths.clone()));
    let all = (1..8).map(|bits| Variant { late: bits & 1 != 0, ahead: bits & 2 != 0, ways: bits & 4 != 0, ..Variant::default() });
    for variant in all {
        let Ok(mut built) = emit_shaped(frame, places, opt, base, function, functions, memory, variant) else { continue };
        // In a reverse cascade the longest path previously paid only
        // one comparison. Let the measured candidate compete even if
        // that path got dearer. Keep the ordinary layout as a separate
        // candidate in the project search.
        let measured_ways = opt.hot && opt.cascade && variant.ways
            && built.marks.iter().any(|(_, m)| matches!(m, Mark::Ways(_)));
        if best.as_ref().map_or(true, |kept| price(&built) < price(kept)
            && (built.gas < kept.gas || none_dearer(&built, kept) || measured_ways)) {
            let said = [
                (variant.late, "each operation just before its first reader"),
                (variant.ahead, "the parts every hash takes stored before the first branch"),
                (variant.ways, "a chain of tests of one node as a jump by a table"),
            ];
            let how = said.iter().filter(|(on, _)| *on).map(|(_, what)| *what).collect::<Vec<_>>().join(", and ");
            // The ways through that this makes dearer than the kernel as written.
            let dearer: Vec<String> = match &first {
                Some((_, paths)) if paths.len() == built.paths.len() => {
                    paths.iter().zip(&built.paths).filter(|(old, new)| new > old).map(|(old, new)| format!("{old} to {new}")).collect()
                }
                _ => Vec::new(),
            };
            let was = first.as_ref().map_or(String::new(), |(gas, _)| format!(", {gas} to {}", built.gas));
            let cost = if dearer.is_empty() { String::new() } else { format!("; dearer some way through: {}", dearer.join(", ")) };
            built.notes = vec![format!("laid out with {how}{was}{cost}")];
            best = Ok(built);
        }
    }
    // Then with the choices of one test as one branch, in the order as
    // written and with the parts stored ahead or not: taken where nothing
    // else was laid out, or where it is cheaper by the same price and no
    // way through, a call that returns or one that fails a requirement,
    // costs more than in what was kept without it.
    let mut one: Option<Structured> = None;
    for ahead in [false, true] {
        let mut built = match emit_shaped(frame, places, opt, base, function, functions, memory, Variant { ahead, together: true, ..Variant::default() }) {
            Ok(built) => built,
            Err(why) => {
                if best.is_err() && matches!(why, LayoutError::StackDepth(_) | LayoutError::JoinDivergence(_)) { best = Err(why); }
                continue;
            }
        };
        let better = match &best {
            Ok(kept) => price(&built) < price(kept) && no_way_dearer(&built, kept),
            Err(_) => true,
        };
        if better && one.as_ref().is_none_or(|one| price(&built) < price(one)) {
            let was = best.as_ref().map_or(String::new(), |kept| format!(", {} to {}", kept.gas, built.gas));
            let with = if ahead { ", and the parts every hash takes stored before the first branch" } else { "" };
            built.notes = vec![format!("laid out with the choices of one test as one branch{with}{was}")];
            one = Some(built);
        }
    }
    match one {
        Some(built) => Ok(built),
        None => best,
    }
}
