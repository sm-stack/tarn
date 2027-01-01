use super::*;
use crate::verify_ir;

/// A kept call can revert even when the turn has no local requirements.
/// Its proof needs the same failure continuation as a branching turn.
pub(super) fn needs_turn_layout(body: &Lowered) -> bool {
    body.loops.iter().any(|inner| inner.count.is_some())
        || body.ops.iter().any(|op| matches!(op, LOp::Ite(..)))
        || body.stop_at.is_some()
        || !body.requires.is_empty()
        || !body.ran.is_empty()
}

// Bound permanent memory and the number of facts replayed at every
// access by the same word budget used for loop parking. Rank by bytes
// removed after paying for initialization and a PUSH2/MLOAD per use.
pub(super) fn page_constants(uses: BTreeMap<U256, usize>) -> BTreeSet<U256> {
    let mut best = BTreeSet::new();
    for (v, count) in uses {
        let width = super::remote::compact_width(v);
        let saving = count.saturating_mul(width.saturating_sub(4)).saturating_sub(width + 4);
        if saving > 0 {
            best.insert((saving, count, v));
            if best.len() > turns::MAX_PARKED { best.pop_first(); }
        }
    }
    best.into_iter().map(|(_, _, v)| v).collect()
}

pub(super) struct Regions {
    all: Vec<bool>,
    groups: Vec<Vec<usize>>,
    blocks: Vec<(usize, usize)>,
    arms: HashMap<usize, (usize, usize)>,
    region: Vec<usize>,
    members: HashMap<usize, Vec<usize>>,
    led: HashSet<usize>,
    early: Vec<bool>,
    turns: HashMap<usize, crate::codegen::builder::Turns>,
    quits: BTreeMap<usize, Vec<u32>>,
    order: Vec<usize>,
}

impl Heat {
    fn for_frame(frame: Frame<'_>, places: &Places, opt: &Options, turns: &HashMap<usize, crate::codegen::builder::Turns>,
                 region: &[usize], arms: &HashMap<usize, (usize, usize)>) -> Self {
        fn bodies(heat: &mut Heat, low: &Lowered, places: &Places) {
            for (l, lp) in low.loops.iter().enumerate() {
                if let Some(n) = lp.count.and_then(|id| Heat::known(low, id)) {
                    heat.counted.insert(places.number[l], n);
                }
                bodies(heat, &lp.body, &places.inner[l]);
            }
        }
        let low = frame.low;
        let mut heat = Heat { weights: opt.weights, ..Default::default() };
        bodies(&mut heat, low, places);
        for &head in turns.keys() {
            let Some(fork) = (head + 1..low.ops.len()).find(|&i| region[i] == region[head] && arms.contains_key(&i)) else { continue };
            let LOp::Effect(_, first, prev) = low.ops[head] else { continue };
            let LOp::Ite(test, ..) = low.ops[fork] else { continue };
            let known = match low.ops[test as usize] {
                LOp::Lt(index, count) if first.words().first() == Some(&index) => Heat::bounded(low, count, prev),
                _ => None,
            };
            let trips = known.or_else(|| frame.heat?.measured(head));
            let parents = turns.iter().filter_map(|(&other, t)| t.ops.contains(&head).then_some(other)).collect();
            heat.heads.insert(head, LoopHeat { trips, parents, fork, header: usize::MAX, body: None });
        }
        if !turns.is_empty() {
            heat.frequency.resize(low.ops.len(), 1);
            for (&head, turn) in turns {
                let n = heat.trips(head);
                for &id in &turn.ops { heat.frequency[id] = heat.frequency[id].saturating_mul(n); }
            }
        }
        heat
    }
}

pub(super) fn procedure_heat(analysis: &Analysis, places: &Places, opt: &Options) -> Option<Heat> {
    // Match emit_unit_as. Only explicit effect edges form an ordered
    // tree. A counted word frame can have independent requirements.
    let low = if analysis.low.ops.iter().any(|op| matches!(op, LOp::Effect(..))) {
        analysis.tree.get_or_init(|| variants::ordered_tree(&analysis.low)).as_ref().ok()?
    } else {
        &analysis.low
    };
    // All procedure projections ask for the same original graph. Share
    // only its region membership. The heat still uses the current profile.
    let analyze = || regions_of(low, Variant::default());
    let local;
    let r = if std::ptr::eq(low, analysis.low()) {
        local = analyze().ok()?;
        &local
    } else {
        analysis.regions[0].get_or_init(analyze).as_ref().ok()?
    };
    Some(Heat::for_frame(Frame { low, ..Frame::from(analysis) }, places, opt, &r.turns, &r.region, &r.arms))
}

fn regions_of(low: &Lowered, variant: Variant) -> Result<Regions, LayoutError> {
    let n = low.ops.len();
    // An arm is what the outputs reach only through one edge of an `Ite`,
    // or of every `Ite` laid out as one branch with it (`grouped`). A node
    // in several arms belongs to the smallest, the innermost.
    let all = reach(low, &[]);
    let alone: Vec<Vec<usize>> = (0..n).filter(|&id| all[id] && matches!(low.ops[id], LOp::Ite(..))).map(|id| vec![id]).collect();
    if alone.iter().any(|ite| matches!(low.ops[ite[0]], LOp::Ite(c, ..) if matches!(low.ops[c as usize], LOp::Const(_)))) {
        return Err("a branch on a constant".into());
    }
    let groups = match variant.together {
        true => grouped(low, &all, alone).ok_or("the choices of one test do not settle into branches")?,
        false => alone,
    };
    let blocks = if variant.shared { shared_pairs(low, &all, &groups) } else { Vec::new() };
    if variant.shared && blocks.is_empty() {
        return Err("no two tests lead to one block".into());
    }
    if variant.shared && (variant.late || variant.needed || variant.ways) {
        return Err("a block two tests lead to is laid out in the order as written, with no jump by a table".into());
    }
    let (origin, arms) = sides(low, &all, &groups, &blocks);
    regions::check_shared_guards(low, &all, &groups, &origin, &arms)?;
    let region = settled(low, &all, origin.clone(), &arms);
    if variant.outside {
        for (i, op) in low.ops.iter().enumerate() {
            if let LOp::LoopOut(l, _) = *op {
                if all[i] && region[i] != 0 && low.loops[l as usize].count.is_some() {
                    return Err(format!("outside layout would speculate guarded loop {l}").into());
                }
            }
        }
    }
    verify_ir::candidate(verify_ir::guarded(low, &all, &origin, &region))?;
    regions::check_order(low, &all, &region, &arms)?;

    if groups.iter().any(|group| group.iter().any(|&id| region[id] != region[group[0]])) {
        return Err("the choices of one branch do not lie in one region".into());
    }
    let members: HashMap<usize, Vec<usize>> = groups.iter().map(|group| (group[0], group.clone())).collect();
    let led: HashSet<usize> = groups.iter().flat_map(|group| group[1..].iter().copied()).collect();

    // An input is loaded where it is first read if every reader is a plain
    // operation of one region: then the first reader comes before the others
    // on every path. Any other input is loaded before everything.
    let mut readers: Vec<Option<usize>> = vec![None; n];
    let mut early = vec![false; n];
    let mut read = |x: u32, by: Option<usize>, early: &mut Vec<bool>| match (by, readers[x as usize]) {
        (Some(r), None) => readers[x as usize] = Some(r),
        (Some(r), Some(seen)) if r == seen => {}
        _ => early[x as usize] = true,
    };
    for id in 0..n {
        match low.ops[id] {
            LOp::Ite(c, x, y) => {
                read(c, Some(region[id]), &mut early);
                read(x, None, &mut early);
                read(y, None, &mut early);
            }
            // A call reads its arguments where it is made.
            LOp::LoopOut(l, _) if low.loops[l as usize].count.is_none() => {
                low.loops[l as usize].init.iter().for_each(|&x| read(x, Some(region[id]), &mut early));
            }
            op => op.reads(low.word[id]).into_iter().for_each(|(x, _)| read(x, Some(region[id]), &mut early)),
        }
    }
    let roots = low.outputs.iter().chain(low.requires.iter().flat_map(|q| std::iter::once(&q.0).chain(&q.2)));
    for &x in roots.chain(low.loops.iter().filter(|l| l.count.is_some()).flat_map(|l| &l.init)) {
        early[x as usize] = true;
    }

    let direct = low.ops.iter().any(|op| matches!(op, LOp::Effect(end, ..) if end.exits()));
    let turns = if direct { turns::memory(low, &region, &arms) } else { HashMap::new() };
    let quits = turns::quits(low, &region, &turns)?;
    let order = if variant.late || variant.needed { Vec::new() } else { turns::behind_heads(low, &region, (0..n).collect()) };
    Ok(Regions { all, groups, blocks, arms, region, members, led, early, turns, quits, order })
}

/// The same, with the values `spill` kept in memory.
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_with(frame: Frame<'_>, places: &Places, opt: &Options, base: usize, spill: &[u32], shapes: &[Shape], function: Option<(usize, &[u8])>, functions: &BTreeMap<usize, Function>, memory: usize, variant: Variant, scout: Option<(usize, &[Shape])>) -> Result<Structured, LayoutError> {
    // Arm widths and suffix compatibility are layout properties. A
    // failed stride trial leaves the original table variant available.
    let lay = |search: &Options| emit_laid(frame, places, search, base, spill, shapes, function, functions, memory, variant, None, scout);
    let mut result = lay(opt);
    if result.is_err() && variant.ways && opt.cascade && !opt.table_only {
        result = lay(&Options { table_only: true, ..*opt });
    }
    match result {
        Ok(Laid::Whole(built)) => Ok(built),
        Ok(Laid::Turn(_)) => unreachable!("no turn was asked for"),
        Err(why) => Err(why),
    }
}

/// The same; or, with `turn`, a turn of a loop from the layout its head has
/// to the layout its test finds, the last piece left open. With `scout`,
/// a turn of that loop is priced in each of the layouts given as well.
/// Where two tests lead to one block it is laid out so and as before,
/// and the dearer on its costlier path is left.
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_laid(frame: Frame<'_>, places: &Places, opt: &Options, base: usize, spill: &[u32], shapes: &[Shape], function: Option<(usize, &[u8])>, functions: &BTreeMap<usize, Function>, memory: usize, variant: Variant, turn: Option<&TurnFrame>, scout: Option<(usize, &[Shape])>) -> Result<Laid, LayoutError> {
    let lay = |shared: bool| emit_laid_as(frame, places, opt, base, spill, shapes, function, functions, memory, Variant { shared, settled: true, ..variant }, turn, scout, None);
    if !opt.shapes && opt.array_base > 0 && opt.max_moves < 4 { return lay(false); }
    if variant.settled {
        return lay(variant.shared);
    }
    if !meets::joins(frame.low).is_empty() { return lay(false); }
    let Ok(shared) = lay(true) else { return lay(false) };
    let price = |laid: &Laid| match laid {
        Laid::Whole(built) => (built.gas, built.code.len()),
        Laid::Turn(piece) => (piece.cost as u64, piece.code.len()),
    };
    match lay(false) {
        Ok(plain) if price(&plain).0 < price(&shared).0 => Ok(plain),
        _ => Ok(shared),
    }
}

/// `emit_laid`, with or without a block two tests lead to, as `variant`
/// says.
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_laid_as(frame: Frame<'_>, places: &Places, opt: &Options, base: usize, spill: &[u32], shapes: &[Shape], function: Option<(usize, &[u8])>, functions: &BTreeMap<usize, Function>, memory: usize, variant: Variant, turn: Option<&TurnFrame>, scout: Option<(usize, &[Shape])>, parking: Option<usize>) -> Result<Laid, LayoutError> {
    let lay = |requested: &[(usize, u32)], feedback: &mut Vec<_>| {
        attempt(frame, places, opt, base, spill, shapes, function, functions, memory, variant, turn, scout, parking, requested, feedback)
    };
    let mut feedback = Vec::new();
    let mut best = lay(&[], &mut feedback)?;
    // At most two refinements. A spill-free turn needs no second layout.
    // Keep the previous witness on failure, scratch regression or a tie.
    let mut requested = Vec::new();
    for _ in 1..3 {
        if feedback.is_empty() || parking.is_some() || turn.is_some() { break; }
        requested.append(&mut feedback);
        let arm = IN_ARM.get();
        let next = lay(&requested, &mut feedback);
        IN_ARM.set(arm);
        let Ok(Laid::Whole(mut trial)) = next else { break };
        let Laid::Whole(old) = &mut best else { break };
        if prefer_parking(&mut trial, old, opt, frame.low) {
            *old = trial;
        }
    }
    Ok(best)
}

pub(super) fn prefer_parking(trial: &mut Structured, old: &mut Structured, opt: &Options, low: &Lowered) -> bool {
    let price = |b: &mut Structured| {
        // The linker pools surviving runs with literal tables after layout.
        // Size that exact payload without consuming the winning relocations.
        // Compare the hard deployment ceiling before the optional search target.
        let hard = Options { fit: 0, ..*opt };
        let (bytes, fits) = if b.relocs.iter().any(|r| matches!(r.kind, RelocKind::RomTable(_) | RelocKind::InputRun { .. })) {
            let mut linked = b.clone();
            linked.exact |= rom::append_data(&mut linked.data, &mut linked.relocs, low).ok()?;
            linked.inline_size(&hard)?
        } else {
            b.inline_size(&hard)?
        };
        b.price_turns();
        let objective = Objective::gas(opt);
        let gas = u128::from(b.typical(&objective));
        let total = if opt.objects { gas } else { objective.total(bytes, 1, gas) };
        let over = opt.fit > 0 && bytes.saturating_add(opt.image) > opt.fit;
        Some((!fits, over, if opt.small { bytes } else { 0 }, total, bytes))
    };
    trial.under.iter().all(|r| old.under.iter().any(|o| r.buffer == o.buffer && r.base <= o.base))
        && price(trial).zip(price(old)).is_some_and(|(new, kept)| new < kept)
}

#[allow(clippy::too_many_arguments)]
fn attempt(frame: Frame<'_>, places: &Places, opt: &Options, base: usize, spill: &[u32], shapes: &[Shape], function: Option<(usize, &[u8])>, functions: &BTreeMap<usize, Function>, memory: usize, variant: Variant, turn: Option<&TurnFrame>, scout: Option<(usize, &[Shape])>, parking: Option<usize>, requested: &[(usize, u32)], feedback: &mut Vec<(usize, u32)>) -> Result<Laid, LayoutError> {
    let low = frame.low;
    let original = (opt, memory);
    let n = low.ops.len();
    let several = low.loops.iter().filter(|lp| lp.count.is_some()).count() > 1;
    // A loop of a kernel that keeps arrays starts from where each array
    // lies and how long it is besides its words: as deep, in any unit.
    let opt = &Options { deep_entry: several || opt.array_base > 0, ..*opt };
    // A turn whose stop is a choice of numbers on a test no other choice
    // takes (its words are all stored, none chosen) branches on the stop
    // itself: there is no other place to leave from.
    let branched;
    let low = match stop_alone(low).filter(|_| turn.is_some()).or(variant.late_stop.then_some(())) {
        Some(()) => {
            let mut with_stop = low.clone();
            with_stop.stop_branch = true;
            branched = with_stop;
            &branched
        }
        None => low,
    };
    let mut b = Builder::new(low, opt);
    let direct_returns = b.ordered && low.ops.iter().any(|op|
        matches!(op, LOp::Effect(end, ..) if end.exits()));
    if let Some(frame) = turn {
        // A turn pushes its own constants, and finds its tables in memory.
        b.pin = false;
        b.table_base = frame.table_base.clone();
    }
    // What a call costs is what the function does.
    let cost_of = |numbers: &[usize], loops: &[crate::lower::LoopLow]| -> HashMap<u32, u32> {
        let called = (0..loops.len()).filter(|&l| loops[l].count.is_none());
        called.filter_map(|l| functions.get(&numbers[l]).map(|f| (l as u32, f.built.gas as u32))).collect()
    };
    let writes_of = |numbers: &[usize], loops: &[crate::lower::LoopLow]| -> HashMap<u32, Vec<(usize, usize)>> {
        let called = (0..loops.len()).filter(|&l| loops[l].count.is_none());
        called.filter_map(|l| functions.get(&numbers[l]).map(|f| (l as u32, f.writes.clone()))).collect()
    };
    b.fn_gas = cost_of(&places.number, &low.loops);
    b.fn_writes = writes_of(&places.number, &low.loops);
    // The hashes that calls write into, in this code alone: the kernel's
    // own, or a function's.
    let lands = |l: u32| functions.get(&places.number[l as usize]).filter(|f| !f.into.is_empty()).map(|f| f.into.clone());
    let any_lands = (0..low.loops.len() as u32).any(|l| low.loops[l as usize].count.is_none() && lands(l).is_some());
    let feeds = match any_lands {
        false => Vec::new(),
        true => fed_hashes(low, &lands).ok_or("a function that writes its results in memory is called where no hash takes them")?,
    };
    if any_lands && function.is_some_and(|(_, lens)| !lens.is_empty()) {
        return Err("a function that writes its results in memory calls another that does".into());
    }
    // And the hashes that take the ends of several loops laid out here.
    let mut feeds = feeds;
    if turn.is_none() {
        let taken: Vec<usize> = feeds.iter().map(|fed| fed.hash).collect();
        feeds.extend(apart_hashes(low, &taken, opt.cascade));
        feeds.sort_by_key(|fed| fed.hash);
    }
    let fed: Vec<usize> = feeds.iter().map(|fed| fed.hash).collect();
    if function.is_some() {
        if low.ops.iter().any(|op| matches!(op, LOp::Turns)) {
            return Err("a function reads the turns left: it has none".into());
        }
        if !low.requires.is_empty() && opt.array_base == 0 {
            return Err("a requirement in a function".into());
        }
    }
    let mut map = MemoryMap::new(low, opt, &fed);
    // Straight lines keep transient slots. Structured control can
    // carry only dominating spills in a separate parking window.
    let straight = low.loops.is_empty() && !low.ops.iter().any(|op| matches!(op, LOp::Ite(..))) && function.is_none() && turn.is_none();
    let local = opt.places > 0 && !straight;
    let reserve = local && !low.loops.is_empty()
        && (opt.keep_spills || opt.reduce && low.ops.iter().any(|o| matches!(o, LOp::Ite(..))));
    map.allocate(&mut b, feeds, memory, spill, opt.kept_from, low);
    let fed_top = map.fed_top();
    if direct_returns && opt.array_base == 0 && b.open.is_empty() && low.loops.is_empty()
        && !low.ops.iter().any(|op| matches!(op, LOp::Effect(crate::graph::Effect::Head | crate::graph::Effect::Join, ..))) {
        map.keep_across_calls(&mut b);
    }
    // Intern large constants shared by many turns. This window is
    // initialized once, below all local parking and spill slots.
    let mut pool = turn.map_or_else(BTreeMap::new, |t| t.pool.clone());
    if opt.page_pool && direct_returns && low.loops.is_empty() && function.is_none()
        && turn.is_none() && spill.is_empty() && opt.region.is_none() {
        // An indivisible loop cannot borrow any space from another page.
        // Use the frame's permanent constant window before assigning slots
        // to parking and spills. A load needs a PUSH address and MLOAD.
        let mut uses = BTreeMap::<U256, usize>::new();
        for (op, &count) in low.ops.iter().zip(&b.uses) {
            if let LOp::Num(v) | LOp::Const(v) = *op {
                if v.byte_len() >= 8 {
                    let total = uses.entry(v).or_default();
                    *total = total.saturating_add(count as usize);
                }
            }
        }
        for v in page_constants(uses) {
            pool.insert(v, map.constant());
        }
    }
    if reserve && opt.max_moves < 4 && opt.reduce && n > 150 && turn.is_none() && function.is_none() {
        fn counts(g: &Lowered, seen: &mut BTreeMap<U256,usize>) {
            for op in &g.ops {
                if let LOp::Num(v) | LOp::Const(v) = op {
                    if push_const(*v, Some(500), false).0.len() > 12 {
                        *seen.entry(*v).or_default() += 1;
                    }
                }
            }
            for lp in &g.loops { counts(&lp.body, seen); }
        }
        let mut seen = BTreeMap::new();
        counts(low, &mut seen);
        for (v, uses) in seen {
            if uses >= 2 {
                pool.insert(v, map.constant());
            }
        }
    }
    // First measure the highest live parking slot. Replay this frame
    // with exactly that prefix so transient and nested slots follow it.
    // GenArr.inParkingWindow recognizes at most 128 new words per frame.
    // This is a ceiling for measurement, never a fixed memory charge.
    // A returning array child takes all scratch below its buffer. Do
    // not rely on a parked invariant surviving a call inside a turn.
    let local_costs = frame.analysis.map_or(&[][..], |a| a.local_costs.as_slice());
    let deep = b.ordered && local_costs.is_empty() && (local || opt.mends) && !reserve && turn.is_none();
    let capacity = if reserve || deep && local && turns::crowded(low) {
        parking.unwrap_or(n.min(turns::MAX_PARKED))
    } else if deep { parking.unwrap_or(requested.len()) } else { 0 };
    let (park_from, kept_from) = map.reserve(capacity);
    let head_slots = if deep && capacity > 0 { park_from..kept_from } else { 0..0 };
    let park_from = if reserve { park_from } else { 0 };
    let opt = &Options { kept_from, ..*opt };
    b.keep_from(kept_from);

    let analyze = || regions_of(low, variant);
    let uncached;
    let Regions { all, groups, blocks, arms, region, members, led, early, turns, quits, order } = match frame.analysis {
        Some(a) if !variant.together && !variant.outside && !variant.late && !variant.needed
            && !variant.ways && a.tree.get().is_some_and(|tree| tree.as_ref().is_ok_and(|tree| std::ptr::eq(tree, low))) => {
            a.regions[usize::from(variant.shared)].get_or_init(analyze).as_ref().map_err(Clone::clone)?
        }
        _ => { uncached = analyze()?; &uncached }
    };

    // Only the ordered root has one immutable graph and placement throughout
    // the search. Counted bodies, functions and spill replays have their own.
    let arm_cache = frame.cache.filter(|_| requested.is_empty() && direct_returns && low.loops.is_empty()
        && spill.is_empty() && function.is_none() && turn.is_none() && scout.is_none()
        && !variant.shared && opt.limit == u64::MAX && opt.array_base == 0
        && frame.analysis.is_some_and(|a| a.tree.get().is_some_and(|t|
            t.as_ref().is_ok_and(|tree| std::ptr::eq(tree, low)))));
    let heat = Heat::for_frame(frame, places, opt, turns, region, arms);
    // Everything every path needs first: p, the wide constants, those inputs.
    let mut prologue = b.pins(0..0);
    let reduces = |ops: &[LOp]| ops.iter().any(|op| matches!(op, LOp::AddMod(..) | LOp::MulMod(..) | LOp::Mod(_) | LOp::Neg(_)));
    // A turn finds p under its state.
    prologue.retain(|op| turn.is_none() || op.result != Some(b.p));
    if turn.is_none() && !reduces(&low.ops) && low.loops.iter().any(|l| reduces(&l.body.ops)) {
        // Only a loop body reduces: it still finds p where the kernel keeps it.
        prologue.insert(0, Op { req: vec![], imms: vec![], commutes: false, result: Some(b.p), tail: push_bytes(low.modulus), gas: 3, wit: None, places: vec![], more: vec![], traits: None, call: None });
    }
    // In grouped source order an input's own region dominates all its
    // readers. A load shared by nested arms need not run in sibling routes.
    let mut local_loads = Vec::new();
    for id in (0..n as u32).filter(|&id| early[id as usize]) {
        if (direct_returns || variant.together && !variant.needed && !variant.ahead) && region[id as usize] != 0 {
            b.load(id, &mut local_loads);
        } else {
            b.load(id, &mut prologue);
        }
    }
    let pins: HashSet<u32> = (0..n as u32).filter(|&id| matches!(low.ops[id as usize], LOp::Const(_) | LOp::Num(_)) && b.pinned(id)).collect();
    b.regions = region.clone();
    b.turns.clone_from(turns);
    b.hot_heads.extend(turns.keys().copied().filter(|&head| heat.trips(head) > 1));
    let quits = quits.clone();
    if opt.mends && !turns::crowded(low) {
        return Err(LayoutError::StackDepth("no loop keeps more words than a SWAP reaches".into()));
    }
    if variant.together && (variant.late || variant.ways) {
        return Err("the choices of one test as one branch are laid out in the order as written, with no jump by a table".into());
    }
    let order: Vec<usize> = match (variant.late, variant.needed) {
        (true, _) => late_order(low, region, arms).ok_or("the order as written is the only one")?,
        (false, true) => needed_order(low).ok_or("the order as written is the only one")?,
        (false, false) => order.clone(),
    };
    // Where each requirement is tested: after the operation that makes its
    // node, or inside the sides of the branch that chooses it.
    // A guarded precompile must join the status and return lanes.
    let inside = variant.together;
    let mut asking = Asking { low, region, arms, members, led, order: &order, inside, array_proof: opt.array_base != 0, asks: HashMap::new() };
    asking.lay(0, low.requires.iter().enumerate().map(|(k, &(node, _, _))| (k, node)).collect())?;
    let asks = asking.asks;
    if variant.together && groups.iter().all(|group| group.len() == 1) && asks.values().flatten().all(|ask| matches!(ask.2, Ask::Here(_))) {
        return Err("no two choices of one test, and no requirement a side of a branch asks".into());
    }
    // A choice no join gives a value: every reader of it is a requirement
    // tested inside its sides, or the side of such a choice.
    let mut loose: HashSet<usize> = HashSet::new();
    for id in (0..n).rev().filter(|&id| all[id] && matches!(low.ops[id], LOp::Ite(..))) {
        if !asks.values().flatten().any(|ask| ask.1 as usize == id && matches!(ask.2, Ask::Inside(_))) {
            continue;
        }
        let read = |by: usize| match low.ops[by] {
            LOp::Ite(c, x, y) => [c, x, y].iter().enumerate().filter(|&(i, &v)| v as usize == id && !(i > 0 && loose.contains(&by))).count(),
            LOp::LoopOut(l, _) => low.loops[l as usize].init.iter().chain(&low.loops[l as usize].count).filter(|&&v| v as usize == id).count(),
            op => op.reads(low.word[by]).iter().filter(|(v, _)| *v as usize == id).count(),
        };
        let reads: usize = (0..n).filter(|&by| all[by]).map(read).sum::<usize>() + low.outputs.iter().filter(|&&o| o as usize == id).count();
        let here = asks.values().flatten().filter(|ask| ask.1 as usize == id && matches!(ask.2, Ask::Here(_))).count();
        if reads + here == 0 {
            loose.insert(id);
        }
    }
    if variant.ahead {
        let ahead = parts_ahead(low, region, arms, &fed, opt.cascade);
        if ahead.is_empty() {
            return Err("no part is stored ahead of the branches".into());
        }
        let mut held: Vec<Option<(u32, u8)>> = Vec::new();
        for (word, to) in ahead {
            b.emit(&mut prologue, &[word], false, false, None, 0x52, 3, Some(U256::from(to)));
            held.resize(held.len().max(to + 32), None);
            (0..32).for_each(|j| held[to + j] = Some((word, j as u8)));
        }
        b.held.insert(0, held);
    }
    let mut ops: Vec<Vec<Op>> = vec![Vec::new(); n];
    // The tests of a chain laid out as a jump by a table are not computed.
    let (switches, chained, tests) = match variant.ways {
        true => find_switches(low, region, arms, &b.uses),
        false => (HashMap::new(), HashSet::new(), Vec::new()),
    };
    if variant.ways && switches.is_empty() {
        return Err("no chain of tests of one node of few values".into());
    }
    let empty = HashMap::new();
    build_ops(if opt.cascade && opt.array_base == 0 && low.loops.iter().all(|lp| lp.count.is_none()) { &switches } else { &empty }, &mut b, low, &order, region, arms, 0, &mut ops)?;
    for load in local_loads {
        let id = load.result.expect("input load") as usize;
        // A head keeps a word that its turns alone read, and comes before it.
        let head = (0..id).find(|&head| matches!(low.ops[head], LOp::Effect(crate::graph::Effect::Head, xs, _) if xs.words().contains(&(id as u32))));
        match head {
            Some(head) => ops[head].insert(0, load),
            None => ops[id].push(load),
        }
    }
    if opt.reduce || turn.is_some() && opt.immediate_offsets { reduce_offsets(low, places, &order, region, &mut ops); }
    let mut offsets = if opt.immediate_offsets || opt.static_entries { immediate_offsets(low, places, opt, turn.is_some(), &mut ops) } else { HashMap::new() };
    tests.iter().for_each(|&test| ops[test].clear());
    // A stop that is the ISZERO of a test and that nothing reads is, as a
    // choice of numbers nothing reads, a word the branches that leave
    // stand for (`leaving`): it is not computed.
    if let Some(stop) = low.stop_at.filter(|&stop| matches!(low.ops[stop as usize], LOp::IsZero(_))) {
        let read = low.ops.iter().any(|op| match *op {
            LOp::Ite(c, x, y) => [c, x, y].contains(&stop),
            LOp::LoopOut(l, _) => low.loops[l as usize].init.contains(&stop) || low.loops[l as usize].count == Some(stop),
            op => op.reads(false).iter().any(|&(x, _)| x == stop),
        });
        if !variant.late_stop && !read && !low.outputs.contains(&stop) {
            ops[stop as usize].clear();
        }
    }
    let laid = super::stack::by_region(region, order.iter().enumerate().map(|(place, &id)| (id, (place, id))));
    for entries in laid.iter().filter(|entries| !entries.is_empty()) {
        let mine: Vec<usize> = entries.iter().map(|&(_, id)| id).collect();
        let stays = |id: usize| matches!(low.ops[id], LOp::Ite(..)) || low.requires.iter().any(|&(node, _, _)| node as usize == id) || asks.values().flatten().any(|ask| ask.1 as usize == id);
        stores_early(opt.cascade, &b, &mine, &stays, &mut ops);
    }
    if b.ordered && opt.array_base == 0 {
        rom::stage_runs(low, &mut ops, opt, &heat);
    }
    if opt.cascade && variant.together && !variant.shared && !variant.ways && low.requires.is_empty() && low.stop_at.is_none() && low.loops.is_empty() {
        before_exchange(low, &order, groups, arms, region, &mut ops);
    }
    // Each call by its place among the calls, with the function's number.
    // Stack vectors are bottom first. The plan describes the top first.
    let permute = |slots: &mut [u32], kind: usize| {
        if slots.len() < 2 { return; }
        match kind % 4 {
            1 => slots.reverse(),
            2 => slots.rotate_right(1),
            3 => slots.rotate_left(1),
            _ => {}
        }
    };
    let mut sites: Vec<(usize, Vec<u32>)> = Vec::new();
    let landed = b.landed.clone();
    let mut site = |op: &mut Op, numbers: &[usize], landed: Option<&HashMap<u32, Vec<u32>>>, update| {
        if let Some(TailSite::Call(l)) = op.call {
            op.call = Some(TailSite::Call(sites.len() as u32));
            if !op.more.is_empty() {
                permute(&mut op.req, opt.frame_order);
                permute(&mut op.more, opt.frame_order / 4);
            }
            // The results: left on the stack, or in memory.
            let results = landed.and_then(|landed| landed.get(&l)).cloned().unwrap_or_else(|| op.more.iter().rev().copied().collect());
            sites.push((numbers.get(l as usize).copied().unwrap_or_else(|| region::number(op.req.len(), update, op.more.len())), results));
        }
    };
    for (id, seq) in ops.iter_mut().enumerate() {
        for op in seq {
            let update = places.updates.get(&(id as u32)).copied();
            if let Some(&gas) = update.and_then(|i| local_costs.get(i)) {
                if matches!(op.call, Some(TailSite::Call(_))) {
                    op.gas = gas.saturating_add(15);
                }
            }
            site(op, &places.number, Some(&landed), update);
        }
    }
    let mut values = b.values() as u32;
    let minus = (variant.hoist && turn.is_none()).then(|| {
        let id = values;
        values += 1;
        prologue.insert(0, Op { req: vec![], imms: vec![], commutes: false, result: Some(id),
            tail: vec![0x5f, 0x19], gas: 5, wit: None, places: vec![], more: vec![], traits: None, call: None });
        id
    });
    let mut switches = switches;
    let mut chains: Vec<usize> = switches.keys().copied().collect();
    chains.sort();
    for id in chains {
        switches.get_mut(&id).expect("a chain").table = values;
        values += 1;
    }
    // A function starts with its arguments on the stack, the first on top,
    // and the return address over them. It ends with its results in their
    // place, the first on top, under that address, and nothing else of its
    // own: a result takes a name of its own where two are one value or one
    // is a number, and else is the value where it lies.
    let mut tail = Vec::new();
    let mut frame: Option<(Vec<u32>, Vec<u32>)> = None;
    let mut under_args = 0;
    let mut leaving: Option<Exit> = None;
    if let Some((args, lens)) = function.filter(|(_, lens)| !lens.is_empty()) {
        // A function that writes its results in memory finds the address
        // under its arguments, stores each result as a whole word at its
        // place past it, the first lowest, and leaves only the return
        // address.
        let mut fresh = || {
            values += 1;
            values - 1
        };
        let given: Vec<u32> = (0..args as u32).map(|j| low.ops.iter().position(|op| *op == LOp::Var(j)).map_or_else(&mut fresh, |i| i as u32)).collect();
        let (back, address) = (fresh(), fresh());
        let mut past = 0usize;
        for (&o, &len) in low.outputs.iter().zip(lens) {
            let to = if past == 0 {
                address
            } else {
                let to = fresh();
                tail.push(Op { req: vec![address, IMM], imms: vec![U256::from(past)], commutes: true, result: Some(to), tail: vec![0x01], gas: 3, wit: None, places: vec![], more: vec![], traits: None, call: None });
                to
            };
            let (mut req, imms) = match low.ops[o as usize] {
                LOp::Const(c) | LOp::Num(c) if !b.pinned(o) => (vec![IMM], vec![c]),
                _ => (vec![o], vec![]),
            };
            req.push(to);
            tail.push(Op { req, imms, commutes: false, result: None, tail: vec![0x52], gas: 3, wit: None, places: vec![], more: vec![], traits: None, call: None });
            past += len as usize;
        }
        let start: Vec<u32> = std::iter::once(address).chain(given.iter().rev().copied()).chain([back]).collect();
        frame = Some((start, vec![back]));
    } else if let Some((args, _)) = function {
        let mut fresh = || {
            values += 1;
            values - 1
        };
        let is = |op: &LOp, j: u32| *op == LOp::Var(j) || matches!(op, LOp::Effect(crate::graph::Effect::Param(i), ..) if u32::from(*i) == j);
        let given: Vec<u32> = (0..args as u32).map(|j| low.ops.iter().position(|op| is(op, j)).map_or_else(&mut fresh, |i| i as u32)).collect();
        let back = fresh();
        // Back can leave freshly bound scalar results under the link.
        let returned = direct_returns.then(|| region::returned(low));
        let outputs = returned.as_deref().unwrap_or(&low.outputs);
        let plain = |o: u32| !matches!(low.ops[o as usize], LOp::Const(_) | LOp::Num(_)) || b.pinned(o);
        let distinct = outputs.iter().all(|&o| plain(o) && outputs.iter().filter(|&&other| other == o).count() == 1);
        let results: Vec<u32> = if distinct { outputs.to_vec() } else { outputs.iter().map(|_| fresh()).collect() };
        if !distinct {
            for (&o, &name) in outputs.iter().zip(&results).rev() {
                let (req, imms) = match low.ops[o as usize] {
                    LOp::Const(c) | LOp::Num(c) if !b.pinned(o) => (vec![IMM], vec![c]),
                    _ => (vec![o], vec![]),
                };
                tail.push(Op { req, imms, commutes: false, result: Some(name), tail: vec![], gas: 0, wit: None, places: vec![], more: vec![], traits: None, call: None });
            }
        }
        let mut given = given;
        let mut results = results;
        given.reverse();
        results.reverse();
        permute(&mut given, opt.frame_order);
        permute(&mut results, opt.frame_order / 4);
        if direct_returns && results.is_empty() && args <= 16 && !b.open.is_empty() {
            // A returning buffer may use the entire spill pool. Keep
            // its PC below the scheduled stack for the whole region.
            under_args = args;
            frame = Some((given, Vec::new()));
        } else {
            given.push(back);
            results.push(back);
            frame = Some((given, results));
        }
    } else if let Some(turn) = turn {
        // A turn starts with what lies under the state, then the state in
        // the loop's order. It ends with the counter (if present) one
        // less and each component's next value in its place: a next value
        // is the value where it lies, and takes a name of its own where it
        // is a number or another component's as well.
        let mut fresh = || {
            values += 1;
            values - 1
        };
        let size = low.outputs.len();
        let under: Vec<u32> = (0..turn.rest).map(|i| if turn.p == Some(i) { b.p } else { fresh() }).collect();
        let state: Vec<u32> = (0..size as u32).map(|j| low.ops.iter().position(|op| *op == LOp::Var(j)).map_or_else(&mut fresh, |i| i as u32)).collect();
        let less = fresh();
        if turn.guard.is_none() && turn.direct_outputs.is_none() {
            tail.push(Op { req: vec![b.ptr, IMM], imms: vec![U256::MAX], commutes: true, result: Some(less), tail: vec![0x01], gas: 3, wit: None, places: vec![], more: vec![], traits: None, call: None });
        }

        let results = turn.direct_outputs.as_ref().unwrap_or(&turn.order);
        let mut next: Vec<u32> = Vec::new();
        for (j, &o) in low.outputs.iter().enumerate() {
            if !results.contains(&j) {
                next.push(o);
                continue;
            }
            let number = matches!(low.ops[o as usize], LOp::Const(_) | LOp::Num(_));
            if !number && !low.outputs[..j].contains(&o) {
                next.push(o);
                continue;
            }
            let (req, imms) = match low.ops[o as usize] {
                LOp::Const(c) | LOp::Num(c) => (vec![IMM], vec![c]),
                _ => (vec![o], vec![]),
            };
            let name = fresh();
            tail.push(Op { req, imms, commutes: false, result: Some(name), tail: vec![], gas: 0, wit: None, places: vec![], more: vec![], traits: None, call: None });
            next.push(name);
        }
        let lay = |order: &[usize], state: &[u32], counter: u32| -> Vec<u32> { under.iter().copied().chain(order.iter().map(|&slot| if slot == size { counter } else { state[slot] })).collect() };
        frame = Some((lay(&turn.order, &state, b.ptr), lay(results, &next, less)));
        // A stop that is the number 0 is no way out: the turn of a loop
        // that only requires, as a reader of a function writes it.
        if !variant.late_stop && low.stop_at.is_some_and(|stop| !matches!(low.ops[stop as usize], LOp::Num(zero) if zero.is_zero())) {
            // A counted loop leaves 0 in its counter slot.
            let zero = fresh();
            let names: Vec<u32> = (0..size).map(|_| fresh()).collect();
            leaving = Some(Exit { label: 0, layout: lay(results, &names, zero), names, zero: turn.guard.is_none().then_some(zero) });
        }
    } else if !direct_returns {
        b.outputs(&mut tail);
    }

    for &(r, _, _) in &low.requires {
        if matches!(low.ops[r as usize], LOp::Const(_) | LOp::Num(_)) {
            return Err("a requirement on a constant".into());
        }
        if region[r as usize] != 0 {
            return Err("a requirement inside a branch".into());
        }
    }

    // Each loop body gets its own stretch of value numbers, and so do the
    // names its state takes around a turn.
    let body_opt = Options { beam: if opt.hot { opt.beam.max(3) } else { opt.beam }, runs: if opt.max_moves < 4 && local { opt.runs } else { u64::MAX }, ..*opt };
    let mut position: Vec<u32> = places.node.clone();
    let mut loops = Vec::new();
    let mut pairs = b.pairs.clone();
    let mut tables: Vec<Vec<(usize, usize)>> = Vec::new();
    let mut nested: Vec<Option<(Lowered, Vec<usize>)>> = Vec::new();
    let mut memory_top = fed_top;
    let mut first: HashMap<usize, usize> = HashMap::new();
    for (l, lp) in low.loops.iter().enumerate() {
        let Some(at) = (0..n).find(|&id| matches!(low.ops[id], LOp::LoopOut(of, _) if of as usize == l)) else {
            loops.push(LoopIds { ops: vec![], state: vec![], out: vec![], after: vec![], ctr: 0, ctr2: 0, spent: 0, loaded: 0, moved: vec![], pre: vec![], literals: vec![] });
            tables.push(Vec::new());
            nested.push(None);
            continue;
        };
        if lp.count.is_none() {
            // A function: its code is its own, and a call is one operation.
            loops.push(LoopIds { ops: vec![], state: vec![], out: vec![], after: vec![], ctr: 0, ctr2: 0, spent: 0, loaded: 0, moved: vec![], pre: vec![], literals: vec![] });
            tables.push(Vec::new());
            nested.push(None);
            continue;
        }
        first.insert(at, l);
        let branched = needs_turn_layout(&lp.body) || (places.inner[l].scalar_state && direct::boolean(&low.ops, lp.count.unwrap()));
        if branched && lp.body.ops.iter().enumerate().any(|(id, op)| matches!(op, LOp::Ite(..)) && !lp.body.word[id]) {
            return Err("a branch inside a loop's body is not laid out: there a `choose` between residues may only put in order the two words of a hash, on a comparison, an ISZERO or an AND with 1".into());
        }
        let (size, nb) = (lp.init.len(), lp.body.ops.len() as u32);
        let base = values;
        values += nb;
        let mut fresh = || {
            values += 1;
            values - 1
        };
        let state: Vec<u32> = (0..size as u32)
            .map(|j| lp.body.ops.iter().position(|op| *op == LOp::Var(j)).map_or_else(&mut fresh, |i| base + i as u32))
            .collect();
        let out: Vec<u32> = (0..size).map(|_| fresh()).collect();
        let after: Vec<u32> = (0..size as u32)
            .map(|j| (0..n).find(|&id| low.ops[id] == LOp::LoopOut(l as u32, j)).map_or_else(&mut fresh, |id| id as u32))
            .collect();
        let (ctr, ctr2, spent, loaded) = (fresh(), fresh(), fresh(), fresh());

        // The body sees p where the kernel keeps it, and pushes its own constants.
        // The parts of the body's hash that are components of the state no
        // turn changes, kept as words: (the word, where its bytes begin,
        // the first of its bytes and how many, the value it starts from).
        let hashes: Vec<Parts> = lp.body.ops.iter().filter_map(|op| match *op {
            LOp::HashOf(parts) | LOp::HashPair(parts, ..) => Some(parts),
            _ => None,
        }).collect();
        let mut seeds: Vec<(u32, usize, (u8, u8), u32)> = Vec::new();
        if let [parts] = &hashes[..] {
            let (words, cuts) = (parts.words(), parts.cuts());
            let (_, at) = window(&cuts);
            for i in 0..cuts.len() {
                if let LOp::Var(j) = lp.body.ops[words[i] as usize] {
                    let j = j as usize;
                    // A seed is a full MSTORE, including for a one-byte cut.
                    if at[i] >= cuts[i].0 as usize && cuts[i].1 > 0 && lp.words.get(j) == Some(&true) && lp.body.outputs.get(j) == Some(&words[i]) {
                        seeds.push((words[i], at[i], cuts[i], lp.init[j]));
                    }
                }
            }
        }
        let trips = heat.counted.get(&places.number[l]).copied().unwrap_or(opt.turns);
        let body_opt = Options { runs: body_opt.runs.saturating_mul(trips), ..body_opt };
        let mut inner = Builder::new(&lp.body, &body_opt);
        inner.pin = false;
        inner.fn_gas = cost_of(&places.inner[l].number, &lp.body.loops);
        inner.fn_writes = writes_of(&places.inner[l].number, &lp.body.loops);
        // Tables go in memory after the words the outputs are returned in.
        // A short address saves one byte at every read site. Put the
        // tables with the most repeated reads at the lowest addresses,
        // retaining table IDs for the proof and the CODECOPYs.
        let mut placed = vec![(0, 0); lp.body.tables.len()];
        let mut reads = vec![0u64; placed.len()];
        for op in &lp.body.ops {
            if let LOp::Pick(t, _) = *op { reads[t as usize] = reads[t as usize].saturating_add(trips); }
        }
        let mut order: Vec<_> = (0..placed.len() as u32).collect();
        order.sort_by_key(|&t| std::cmp::Reverse(reads[t as usize]));
        // Sibling loops have disjoint table lifetimes. Each entry
        // fully initializes its tables with CODECOPY, even on re-entry.
        let mut cursor = fed_top;
        for t in order {
            let mask = lp.body.ops.iter().find_map(|op| match *op {
                LOp::Pick(of, mask) if of == t => Some(mask as usize),
                _ => None,
            });
            let words = mask.map_or(0, |mask| mask + 1);
            placed[t as usize] = (cursor, words);
            cursor = MemoryMap::slot(cursor, words);
            memory_top = memory_top.max(cursor);
        }
        inner.table_base = placed.iter().map(|&(place, _)| place).collect();
        tables.push(placed);
        if branched {
            nested.push(Some((lp.body.clone(), inner.table_base.clone())));
            loops.push(LoopIds { ops: vec![], state, out, after, ctr, ctr2, spent, loaded, moved: vec![], pre: vec![], literals: vec![] });
            continue;
        }
        nested.push(None);
        // Every writer of a slot must agree. Other scratch users, nested
        // loops and calls invalidate the argument. A zero-trip path must
        // not pay for a pre-store, so require a known positive count.
        let mut literals = Vec::new();
        let mut slots = Vec::new();
        if opt.pressure && opt.array_base > 0 && lp.body.loops.is_empty()
            && matches!(low.ops[lp.count.unwrap() as usize], LOp::Num(n) if n > U256::ONE)
            && !lp.body.ops.iter().any(|op| matches!(op, LOp::HashOf(_) | LOp::HashPair(..) | LOp::HashAt(_) | LOp::Slice(..) | LOp::Rom(..))) {
            for i in 0..4 {
                let mut writers = lp.body.ops.iter().filter_map(|op| match op {
                    LOp::Hash(n, xs) if i < *n as usize => Some(xs[i]),
                    _ => None,
                });
                let Some(x) = writers.next() else { continue };
                if let LOp::Num(value) = lp.body.ops[x as usize] {
                    if writers.all(|y| y == x) {
                        slots.push((x, MemoryMap::slot(32, i)));
                        literals.push((MemoryMap::slot(32, i), value));
                    }
                }
            }
        }
        // The body is built as if memory held those parts; one that a store
        // of the turn runs over is stored in the turn after all, and is then
        // not stored before the loop.
        let mut ops: Vec<Op>;
        let mut inner_offsets = HashMap::new();
        loop {
            let mut tried = Builder::new(&lp.body, &body_opt);
            tried.pin = false;
            tried.fn_gas = inner.fn_gas.clone();
            tried.fn_writes = inner.fn_writes.clone();
            tried.table_base = inner.table_base.clone();
            if !seeds.is_empty() {
                let top = seeds.iter().map(|&(_, at, cut, _)| at + cut.1 as usize).max().unwrap_or(0);
                let mut held = vec![None; top];
                for &(word, at, cut, _) in &seeds {
                    (0..cut.1 as usize).for_each(|j| held[at + j] = Some((word, cut.0 + j as u8)));
                }
                tried.held.insert(0, held);
                tried.seeded = seeds.iter().map(|&(word, at, ..)| (word, at)).collect();
            }
            tried.seeded.extend_from_slice(&slots);
            let mut made: Vec<Vec<Op>> = vec![Vec::new(); nb as usize];
            for id in 0..nb as usize {
                tried.node(id, &mut made[id])?;
            }
            let turn: Vec<usize> = (0..nb as usize).collect();
            if opt.reduce || opt.immediate_offsets { reduce_offsets(&lp.body, &places.inner[l], &turn, &vec![0; turn.len()], &mut made); }
            if opt.immediate_offsets || opt.static_entries { inner_offsets = immediate_offsets(&lp.body, &places.inner[l], opt, true, &mut made); }
            stores_early(false, &tried, &turn, &|_| false, &mut made);
            ops = made.into_iter().flatten().collect();
            let found = seeds.iter().filter(|&&(word, at, ..)| tried.seed_used.contains(&(word, at))).count();
            if found == seeds.len() {
                inner = tried;
                break;
            }
            seeds.retain(|&(word, at, ..)| tried.seed_used.contains(&(word, at)));
        }
        seeds.sort_by_key(|&(_, at, cut, _)| at - cut.0 as usize);
        let pre: Vec<(u32, usize)> = seeds.iter().map(|&(_, at, cut, from)| (from, at - cut.0 as usize)).collect();
        let (inner_p, outer_p, inner_counter) = (inner.p, b.p, inner.ptr);
        let global = |v: u32| {
            if v & IMM != 0 {
                v
            } else if v == inner_p {
                outer_p
            } else if v == inner_counter {
                ctr
            } else {
                base + v
            }
        };
        offsets.extend(inner_offsets.into_iter().map(|(add, off)| (global(add), global(off))));
        pairs.extend(inner.pairs.iter().map(|(&first, second)| (global(first), second.iter().copied().map(global).collect())));
        for op in &mut ops {
            op.req = op.req.iter().map(|&v| global(v)).collect();
            op.result = op.result.map(global);
            op.wit = op.wit.map(global);
            op.more = op.more.iter().map(|&v| global(v)).collect();
            site(op, &places.inner[l].number, None, None);
        }
        // A straight turn can share its descending index with the next
        // countdown. The ADD produces a .pred tag. Lean checks every use
        // of that tag against a subtraction by literal one from this slot.
        let descending = if opt.fuse_count && !branched {
            ops.iter().enumerate().find_map(|(i, op)| {
                let id = op.result?.checked_sub(base)?;
                let &LOp::WSub(a, b) = lp.body.ops.get(id as usize)? else { return None };
                (lp.body.ops[a as usize] == LOp::Turns && lp.body.ops[b as usize] == LOp::Num(U256::ONE)
                    && !lp.body.outputs.contains(&id) && op.tail == [0x03]).then_some((i, base + a, base + id))
            })
        } else { None };
        let ctr2 = descending.map_or(ctr2, |(_, _, index)| index);
        let decrement = Op { req: vec![ctr, minus.unwrap_or(IMM)], imms: if minus.is_some() { vec![] } else { vec![U256::MAX] }, commutes: true, result: Some(ctr2),
            tail: vec![0x01], gas: 3, wit: None, places: vec![], more: vec![], traits: None, call: None };
        let dec = if let Some((i, alias, _)) = descending {
            ops[i] = decrement;
            // Erase the zero-instruction Turns rename if the index
            // was its last reader. Otherwise the original count stays live.
            if !ops.iter().any(|op| op.req.contains(&alias)) && !lp.body.outputs.contains(&(alias - base)) {
                ops.retain(|op| op.result != Some(alias));
            }
            ops.len()
        } else {
            ops.push(decrement);
            ops.len() - 1
        };
        for (j, &next) in lp.body.outputs.iter().enumerate() {
            if lp.omitted.contains(&j) { continue; }
            let (req, imms) = match lp.body.ops[next as usize] {
                LOp::Const(c) | LOp::Num(c) => (vec![IMM], vec![c]),
                _ => (vec![base + next], vec![]),
            };
            ops.push(Op { req, imms, commutes: false, result: Some(out[j]), tail: vec![], gas: 0, wit: None, places: vec![], more: vec![], traits: None, call: None });
        }
        position.resize(values as usize, 0);
        for (i, &node) in places.inner[l].node.iter().enumerate() {
            position[base as usize + i] = node;
        }
        // What only the next turn reads, made by one instruction from what the
        // operations that stay put have computed by then.
        let mut moved = Vec::new();
        if descending.is_none() { moved.push((dec, 0)); }
        let movable = if descending.is_some() { 0 } else { dec };
        for at in 0..movable {
            let Some(result) = ops[at].result else { continue };
            let readers: Vec<usize> = (0..ops.len()).filter(|&j| j != at && ops[j].values().any(|v| v == result)).collect();
            // A load stays where it is written: before the stores after it.
            if ops[at].tail.len() != 1 || ops[at].tail == [0x51] || readers.len() != 1 || readers[0] <= dec {
                continue;
            }
            let made = |v: u32| (0..at).rev().find(|&j| ops[j].result == Some(v));
            let makers: Vec<usize> = ops[at].values().filter_map(made).collect();
            if makers.iter().any(|j| moved.iter().any(|(m, _)| m == j)) {
                continue;
            }
            moved.push((at, makers.iter().map(|&j| j + 1).max().unwrap_or(0)));
        }
        loops.push(LoopIds { ops, state, out, after, ctr, ctr2, spent, loaded, moved, pre, literals });
    }
    // Immutable calldata can be read again at the use site. Do this
    // independently of the repair pass when a pressure-first caller
    // would otherwise spill the same inputs around every turn.
    let reload = opt.mends || opt.pressure && opt.under && turns::crowded(low);
    let reloaded = if reload { turns::reload(low, &mut ops, &mut prologue, &mut values) } else { HashSet::new() };
    position.resize(values as usize, 0);

    // Allocate witness IDs after every real and synthetic stack value.
    let mut shifts = HashMap::new();
    for &(x, k, word) in &places.shifts {
        shifts.insert((x, k), position.len() as u32);
        position.push(word);
    }
    for (i, op) in low.ops.iter().enumerate() {
        if let LOp::ShrBy(k,x) = *op {
            if let LOp::Num(n) = low.ops[k as usize] {
                if let Ok(a) = u8::try_from(n) { shifts.entry((x,a)).or_insert(i as u32); }
            }
        }
    }
    let caches = if b.ordered && b.open.is_empty() && opt.array_base == 0 && !opt.mends {
        rom::cache_tables(low, &mut ops, opt, &heat, turns)
    } else { HashMap::new() };
    let forms = crate::codegen::options::arm_options(opt);
    let mended: Vec<Options> = std::iter::once(opt).chain(forms.iter()).map(crate::codegen::options::by_memory).collect();
    let mut e = Emitter {
        arm_cache: arm_cache.map(|cache| (cache, original.0)),
        caches,
        heat,
        forms: &forms,
        mended: &mended,
        spine: (vec![0], 0),
        methods: Vec::new(),
        whole: Method::default(),
        shifts,
        low,
        opt,
        functions,
        inner: &places.inner,
        memory,
        nested,
        keeps_p: turn.is_some_and(|turn| turn.p.is_some()),
        numbers: &places.number,
        sites,
        rets: Vec::new(),
        calls: Vec::new(),
        body_opt,
        orient_turns: variant.orient_turns,
        in_body: false,
        turn: turn.is_some(),
        focused: turn.is_some_and(|t| t.focused),
        arrays: opt.array_base > 0,
        minus, delayed: HashMap::new(),
        ordered: b.ordered,
        direct_returns,
        return_slot: frame.as_ref().filter(|_| direct_returns && turn.is_none()).and_then(|(_, end)| end.last().copied()),
        here: usize::MAX,
        asides: b.asides(pool.values().copied()),
        buffers: b.open.clone(),
        least: BTreeMap::new(),
        crossed: BTreeSet::new(),
        eves: if opt.mends { b.eves() } else { HashMap::new() },
        heads: HashMap::new(),
        quits,
        reloaded,
        sweeps: opt.sweep,
        read_at: if deep || opt.sweep || opt.sweep_arms != 0 { turns::readers(low) } else { Vec::new() },
        reads_in: if deep || opt.sweep || opt.sweep_arms != 0 { turns::reads(low, &b.turns) } else { HashMap::new() },
        exits: HashMap::new(),
        joins: b.joins.clone(),
        met: Vec::new(),
        strays: Vec::new(),
        adrift: Vec::new(),
        settling: b.turns.iter().flat_map(|(&head, turn)| turn.ops.iter().copied().chain([head])).map(|id| region[id]).collect(),
        settles: false,
        compact: variant.compact && frame.is_none() && opt.array_base == 0,
        failure: None,
        stubs: Vec::new(),
        reverts: Vec::new(),
        position,
        feet: &places.feet,
        inverse: &places.inverse,
        p: b.p,
        ops,
        within: super::stack::by_region(region, (0..n).map(|id| (id, id))),
        laid,
        region,
        tables,
        data: Vec::new(),
        refs: Vec::new(),
        arms,
        pins,
        required: low.requires.iter().map(|(node, data, _)| (*node as usize, data.clone())).collect(),
        asks,
        asked: HashMap::new(),
        members,
        led,
        loose,
        together: variant.together,
        trace: vec![Vec::new()],
        turns: vec![0; loops.len()],
        offsets,
        pairs,
        paths: Vec::new(),
        shapes: shapes.to_vec(),
        loops,
        first,
        code: Vec::new(),
        relocs: Vec::new(),
        fixups: Vec::new(),
        labels: Vec::new(),
        base,
        plan: Vec::new(),
        steps: 0,
        wit: Vec::new(),
        order,
        switches,
        chained,
        placed: Vec::new(),
        apart: Vec::new(),
        aside: Vec::new(),
        ways: Vec::new(),
        loops_at: Vec::new(),
        marks: Vec::new(),
        lead: Vec::new(),
        sunk: HashMap::new(),
        exit: None,
        leaves: HashMap::new(),
        left: Vec::new(),
        shared: blocks.iter().map(|&(first, second)| (groups[first][0], groups[second][0])).collect(),
        scout: scout.map(|(l, tried)| (l, tried.to_vec())),
        scores: Vec::new(),
        mem_top: 0,
        inner_end: 0,
        pool,
        head_slots,
        requested,
        feedback: Vec::new(),
        park_from,
        park_slots: 0,
        park_under: turn.map_or(0, |t| t.rest),
        local,
        under: turn.map_or(0, |t| t.p.unwrap_or(t.rest)),
    };
    let mut initial = LiveState {
        parked: turn.map_or_else(HashMap::new, |t| t.inherited.clone()),
        ..Default::default()
    };
    let mut replay = |slots| attempt(low.into(), places, original.0, base, spill, shapes, function, functions,
        original.1, variant, turn, scout, Some(slots), requested, feedback);
    let mut prologue = if e.switches.is_empty() { prologue } else { e.lead = prologue; Vec::new() };
    e.sink(&mut prologue);
    let mut need = vec![0u32; values as usize];
    for op in prologue.iter().chain(&e.lead).chain(&tail) {
        op.values().for_each(|v| need[v as usize] += 1);
    }
    turns::unread(low).into_iter().for_each(|id| e.ops[id].clear());
    e.reads(0, &mut need)?;
    if let Some(id) = minus {
        need[id as usize] += 1;
        // Move single-use calldata loads next to the loop using them.
        // This frees stack slots and can pay for PUSH0 NOT even at zero turns.
        for (l, lp) in low.loops.iter().enumerate().filter(|(_, lp)| lp.count.is_some()) {
            prologue.retain(|op| {
                if op.tail == [0x35] && op.result.is_some_and(|v| need[v as usize] == 1 && lp.init.contains(&v)) {
                    e.delayed.entry(l).or_default().push(op.clone());
                    return false;
                }
                true
            });
        }
    }
    // A loop body reads p from under its state on every turn: p is never spent.
    let turn_reduces = e.nested.iter().flatten().any(|(body, _)| reduces(&body.ops));
    if turn_reduces || e.loops.iter().any(|l| l.ops.iter().any(|op| op.values().any(|v| v == e.p))) {
        need[e.p as usize] += 1;
    }

    // Where the memory of its own that it touches ends: its tables, and
    // the hashes its calls write into.
    let table_end = if memory_top > fed_top || !fed.is_empty() { memory_top } else { 0 };
    let (mut memory, mut highest) = (0, 0);
    if let (Some(turn), Some((start, end))) = (turn, &frame) {
        e.steps = turn.steps;
        end.iter().for_each(|&v| need[v as usize] += 1);
        // What says the turn leaves: the body's own stop.
        if turn.guard.is_some() && leaving.is_none() {
            return Err("no exit for the stop comparison".into());
        }
        if let (Some(done), Some(mut exit)) = (low.stop_at, leaving) {
            exit.label = e.label();
            e.exit = Some(exit);
            e.leaves = match e.leaving(done) {
                Err(_) if turn.guard.is_none() && !e.number(done) => {
                    return emit_laid_as(low.into(), places, original.0, base, spill, shapes, function, functions, original.1,
                        Variant { late_stop: true, ..variant }, Some(turn), scout, parking);
                }
                result => result?,
            };
            if let Some(lt) = turn.guard {
                e.take_guard(lt, &mut need, &mut initial)?;
            }
            // What a side that leaves reads is kept until its branch.
            for (_, values) in e.leaves.values() {
                values.iter().filter(|&&v| !e.number(v)).for_each(|&v| need[v as usize] += 1);
            }
        }
        let at = e.run(&prologue, LiveState { stack: start.clone(), cost: 0, ..initial }, &mut need)?;
        let at = if variant.late_stop {
            // Test the actual stop after computing all projections. The
            // continuing path has its ordinary predecessor. On the other
            // path replace it by zero before jumping to the common exit.
            let stop = low.stop_at.expect("late stop");
            let size = low.outputs.len();
            let depth = turn.order.iter().rev().position(|&j| j == size)
                .filter(|&i| i <= 16).ok_or_else(|| LayoutError::StackDepth("counter out of reach at late exit".into()))?;
            let mut finish = end.clone();
            finish.push(stop);
            need[stop as usize] += 1;
            let mut at = e.region(0, at, &mut need, tail, Some(&finish))?;
            let label = e.label();
            let jump = e.label();
            e.exit = Some(Exit { label, layout: end.clone(), names: Vec::new(), zero: None });
            e.push_label(jump);
            e.cut(&format!("LEAVE {} 1", places.node[stop as usize]));
            let mark = e.marks.len();
            e.marks.push((e.code.len(), Mark::Side(0,0)));
            e.code.push(0x57);
            at.stack.pop();
            at.cost += 13;
            e.set_apart();
            e.place(jump);
            if depth != 0 { e.code.push(0x8f + depth as u8); }
            e.code.extend([0x50, 0x5f]);
            if depth != 0 { e.code.push(0x8f + depth as u8); }
            e.steps += if depth == 0 { 2 } else { 4 };
            e.push_label(label);
            e.code.push(0x56);
            e.steps += 1;
            e.cut("OUT");
            e.left.push((mark, true, at.cost + 16 + if depth == 0 { 0 } else { 6 }));
            e.rejoin();
            at
        } else { e.region(0, at, &mut need, tail, Some(end))? };
        if !(e.ways.is_empty() && e.data.is_empty()) {
            return Err("a turn with a branch has a table of its own".into());
        }
        // A way that leaves saves a call the rest of its turn, the test
        // the head would make after it, and the turn the model counts for
        // a loop's JUMPI taken and never passed again.
        for &(mark, taken, upto) in &e.left {
            let Some(less) = (2 * (at.cost + turn.head_gas) + 1).checked_sub(upto) else {
                if turn.guard.is_none() && low.stop_at.is_some_and(|s| !e.number(s)) && !variant.late_stop {
                    return emit_laid_as(low.into(), places, original.0, base, spill, shapes, function, functions, original.1,
                        Variant { late_stop: true, ..variant }, Some(turn), scout, parking);
                }
                return Err("a way out of a turn is dearer than two turns".into());
            };
            e.marks[mark].1 = if taken { Mark::Side(less, 0) } else { Mark::Side(0, less) };
        }
        let wit = e.wit.iter().flat_map(|id| e.offsets.get(id).into_iter().chain([id]).chain(e.pairs.get(id).into_iter().flatten())).map(|&id| e.position[id as usize].to_string()).collect();
        if parking.is_none() && capacity > e.park_slots && (e.mem_top != 0 || e.inner_end != 0) { return replay(e.park_slots); }
        verify_ir::candidate(map.verify(e.mem_top as usize, memory_top))?;
        let scratch_end = e.inner_end.max(if e.mem_top > 0 { MemoryMap::slot(opt.kept_from, e.mem_top as usize) } else { 0 });
        return Ok(Laid::Turn(Piece { scratch_end, loops_at: e.loops_at, code: e.code, relocs: e.relocs, placed: e.placed, fixups: e.fixups, calls: e.calls, marks: e.marks, apart: e.apart, labels: e.labels.len(), plan: e.plan, steps: e.steps, wit, cost: at.cost, exit: e.exit.map(|exit| exit.label) }));
    }
    let gas = match &frame {
        None => {
            for (&v, &addr) in &e.pool {
                e.code.extend(push_bytes(v));
                e.code.extend(push_bytes(U256::from(addr)));
                e.code.push(0x52);
                e.inner_end = e.inner_end.max(addr+32);
                e.steps += 3;
            }
            let init = 9 * e.pool.len() as u32;
            let at = e.run(&prologue, LiveState { stack: vec![], cost: init, ..initial }, &mut need)?;
            let at = e.region(0, at, &mut need, tail, None)?;
            let end = if direct_returns {
                let end = e.return_tail(low.outputs[0] as usize).unwrap_or(0);
                if !e.strays.is_empty() {
                    let mut ways = vec![at.cost + end as u32];
                    e.stray(&mut ways);
                    e.whole.returns = ways;
                }
                end
            } else if opt.dynamic_return {
                // Tarn.Kernel.DynamicReturn.check verifies the entire suffix.
                // END_DYNAMIC counts only the preceding ordinary instructions.
                let descriptor = if opt.pair_return { 7 } else { 3 };
                let slots = low.outputs.len().checked_sub(descriptor).ok_or("missing return descriptor")?;
                e.cut(if opt.pair_return { "END_DYNAMIC_PAIR" } else { "END_DYNAMIC" });
                e.code.extend([0x5f, 0x51, 0x80]);
                e.code.extend(push_bytes(U256::from(slots + 1)));
                e.code.extend([0x90, 0x10, 0x02, 0x60, 5, 0x1b, 0x60, 32]);
                let base = (32 * descriptor) as u8;
                // DynamicReturn.suffixFor leaves the base and new size on the stack.
                let copy = |size_at| [
                    0x51, 0x60, 1, 0x60, 248, 0x1b, 0x60, size_at, 0x51, 0x06,
                    0x5f, 0x83, 0x60, base, 0x01, 0x82, 0x01, 0x52,
                    0x80, 0x82, 0x84, 0x60, base, 0x01, 0x37,
                    0x90, 0x50, 0x60, 31, 0x01, 0x60, 5, 0x1c, 0x60, 5, 0x1b,
                    0x01, 0x60, base,
                ];
                e.code.extend(copy(64));
                if opt.pair_return {
                    // Pair.bridge writes the length and advances by (present % 2) words.
                    e.code.extend([
                        0x81, 0x01, 0x60, 160, 0x51, 0x90, 0x52,
                        0x60, 2, 0x60, 192, 0x51, 0x06, 0x60, 32, 0x02, 0x01, 0x60, 96,
                    ]);
                    e.code.extend(copy(128));
                }
                e.code.push(0xf3);
                // Base opcode cost. Project selection measures copy and expansion in revm.
                if opt.pair_return { 257 } else { 121 }
            } else if let Some(bytes) = opt.raw_return {
                // Tarn.Kernel.RawReturn.check verifies what follows the cut.
                if bytes.div_ceil(32) as usize != low.outputs.len() {
                    return Err("a raw return needs the words that its bytes lie in".into());
                }
                e.cut_with("END_RAW", Some(bytes as usize), "");
                e.code.extend(push_bytes(U256::from(bytes)));
                e.code.extend([0x5f, 0xf3]);
                if bytes == 0 { 4 } else { 5 }
            } else if opt.counted_return {
                // [n, payload ...] is a bounded response buffer. Never
                // let a malformed count return unrelated scratch data.
                if low.outputs.is_empty() { return Err("counted return requires a count".into()); }
                e.code.extend([0x5f, 0x51, 0x80]); // n, n
                e.code.extend(push_bytes(U256::from(low.outputs.len())));
                e.code.extend([0x90, 0x10, 0x02, 0x60, 5, 0x1b, 0x60, 32, 0xf3]);
                e.steps += 11;
                e.cut("COUNTED_RETURN");
                31
            } else {
                // GenArr.walk consumes the forwardOk witness at JUMPDEST.
                // A short END can go straight to alastOk, which treats
                // JUMPDEST as a no-op and cannot relabel a stored word.
                if e.wit.iter().any(|&id| matches!(low.ops[id as usize], LOp::Forward(..))) {
                    e.cut("SEG");
                }
                e.code.extend(push_bytes(U256::from(MemoryMap::words(low.outputs.len()))));
                e.code.extend([0x5f, 0xf3]);
                e.steps += 3;
                e.cut("END");
                if low.outputs.is_empty() { 4 } else { 5 }
            };
            // Memory is paid for up to the highest byte the code touches:
            // the words returned, what it hashes, the values kept there,
            // the hashes calls write into, and the tables, the functions'
            // among them.
            let tables = functions.values().map(|function| function.built.table_end).max().unwrap_or(0).max(table_end);
            let top = map.high_water(low.reach_without(&fed), e.mem_top as usize, e.inner_end, tables);
            memory = memory_gas(top.div_ceil(32) as u64);
            highest = top;
            at.cost as u64 + end + memory
        }
        Some((start, end)) => {
            // The entry is a JUMPDEST; the last piece ends at the JUMP back.
            e.code.push(0x5b);
            // SWAPn .. SWAP1 rotate the PC down without permuting arguments.
            e.code.extend((0..under_args).rev().map(|i| 0x90 + i as u8));
            e.steps = 1 + under_args;
            end.iter().for_each(|&v| need[v as usize] += 1);
            let at = e.run(&prologue, LiveState { stack: start.clone(), cost: 1 + 3 * under_args as u32, ..initial }, &mut need)?;
            if direct_returns && matches!(low.ops[low.outputs[0] as usize], LOp::Ite(..)) {
                // The loop continuation emits RET at the Back instruction.
                e.region(0, at, &mut need, tail, None)?.cost as u64
            } else {
                let at = e.region(0, at, &mut need, tail, Some(end))?;
                if direct_returns {
                    let mut ways = vec![at.cost + 8];
                    e.stray(&mut ways);
                    e.whole.returns = ways;
                }
                e.cut("RET");
                e.code.push(0x56);
                at.cost as u64 + 8
            }
        }
    };

    if parking.is_none() && capacity > e.park_slots && (e.mem_top != 0 || e.inner_end != 0) { return replay(e.park_slots); }
    if let Some(label) = e.failure {
        e.place(label);
        e.code.extend([0x5f, 0x5f, 0xfd]);
    }
    e.lay_stubs();
    e.gather_apart();
    if !e.heads.is_empty() { e.fall_into_exits(); }
    // The gas at the turns expected: the mean over the counts around that
    // number, the same counts whatever the form, so that a form that takes
    // its loop several turns at a time is priced on as many steps as one
    // that does not. A loop whose count is the number shifted right takes
    // that many turns, one whose count is the number under a mask those.
    let turns_of = |l: usize, count: u32, n: u64| -> i128 {
        if let Some(&trips) = e.heat.counted.get(&places.number[l]) { return trips.into(); }
        let number = |id: u32| match low.ops[id as usize] {
            LOp::Num(c) | LOp::Const(c) => Some(c.saturating_to::<u64>()),
            _ => None,
        };
        let shifted = |by: u64| if by < 64 { n >> by } else { 0 };
        (match low.ops[count as usize] {
            LOp::Shr(by, _) => shifted(by as u64),
            LOp::ShrBy(by, _) => number(by).map_or(n, shifted),
            LOp::And(a, b) => number(a).or(number(b)).map_or(n, |mask| n & mask),
            _ => n,
        }) as i128
    };
    let half = opt.turns.min(8);
    let end = opt.turns.checked_add(half).ok_or("turn estimate exceeds u64")?;
    let counts = if half == 0 { 0..1 } else { opt.turns - half..end };
    let at = |n: u64| i128::from(gas) + low.loops.iter().enumerate().filter_map(|(l, lp)|
        lp.count.map(|count| (turns_of(l, count, n) - 1) * i128::from(e.turns[l]))).sum::<i128>();
    let samples = i128::from(counts.end - counts.start);
    let gas_at = (counts.map(at).sum::<i128>() / samples).clamp(0, i128::from(u64::MAX)) as u64;
    // The main frame addresses its tables past all procedure bodies.
    let following = if function.is_none() && !e.calls.is_empty() {
        functions.values().map(|f| f.built.code.len() + f.built.data.len()).sum()
    } else { 0 };
    let wide = wide::widen(&mut e, following)?;
    // A region call rules out PUSH3. Count the same data the linker
    // would append, even when the first jump cannot be patched.
    if !wide && opt.region.is_some() && e.fixups.iter().any(|&(_, label)| e.labels[label] > u16::MAX as usize) {
        rom::append_data(&mut e.data, &mut e.relocs, low)?;
        return Err(LayoutError::Unlinked { code: e.code.len(), data: e.data.len() });
    }
    let mut jumps = e.rets;
    for (at, label) in e.fixups {
        let target = e.labels[label];
        if wide {
            e.code[at..at+3].copy_from_slice(&(target as u32).to_be_bytes()[1..]);
        } else {
            e.code[at..at+2].copy_from_slice(&u16::try_from(target).map_err(|_| "jump exceeds PUSH2")?.to_be_bytes());
        }
        jumps.push(at);
    }
    for (at, base, to) in e.ways {
        let Some(Ok(offset)) = e.labels[to].checked_sub(e.labels[base]).map(u8::try_from) else {
            return Err("the sides of a chain of tests lie too far apart for a table of bytes".into());
        };
        e.code[at] = offset;
    }
    // The places a jump by a table leads to, within this code.
    let marks = e
        .marks
        .into_iter()
        .map(|(at, mark)| match mark {
            Mark::Ways(ways) => (at, Mark::Ways(ways.into_iter().map(|(label, less)| (e.labels[label] - e.base, less)).collect())),
            mark => (at, mark),
        })
        .collect();
    e.methods.iter_mut().filter_map(|m| m.entry.as_mut()).for_each(|at| *at = e.labels[*at] - e.base);
    verify_ir::candidate(map.verify(e.mem_top as usize, memory_top))?;
    // Words are kept where some buffer leaves room. A word in front of one that
    // serves another stays where it is, and is known there.
    let kept_end = if e.mem_top > 0 { MemoryMap::slot(opt.kept_from, e.mem_top as usize) } else { 0 };
    if kept_end > 0 && b.open.values().any(|buffer| buffer.places > 0) {
        for (id, _) in &b.reused {
            if let Some(buffer) = e.buffers.get(id) {
                let least = e.least.entry(buffer.start).or_insert(0);
                *least = (kept_end + buffer.lead).max(*least);
            }
        }
    }
    // The words in front of an earlier buffer are known when the next one opens.
    let pool_end = e.pool.values().max().map(|addr| addr + 32).filter(|_| opt.page_pool);
    let mut before = 0;
    let mut under = Vec::new();
    let opens = low.ops.iter().enumerate().filter_map(|(id, op)| match *op { LOp::Effect(crate::graph::Effect::Open(base), ..) => Some((id, usize::from(base))), _ => None });
    for (k, (id, base)) in opens.enumerate() {
        let lead = e.buffers.get(&id).map_or(0, |buffer| buffer.lead);
        let known = if e.crossed.contains(&id) { before + lead } else { 0 };
        let permanent = pool_end.map_or(0, |end| end + lead);
        let needed = MemoryMap::aligned(e.least.get(&id).copied().unwrap_or(0).max(known).max(permanent));
        if lead > 0 { before = before.max(needed.max(base)); }
        if needed <= base { continue; }
        if !opt.under { return Err(LayoutError::UnderBuffer { buffer: k, needed, base }); }
        under.push(Raise { buffer: k, base: needed, words: (needed - base) / 32 });
    }
    if opt.places > 0 || opt.mends {
        memory_top = memory_top.max(e.inner_end);
        if e.mem_top > 0 { memory_top = memory_top.max(MemoryMap::slot(opt.kept_from, e.mem_top as usize)); }
    }
    let table_end = if (opt.places > 0 || opt.mends) && (e.mem_top > 0 || e.inner_end > 0) { table_end.max(memory_top) } else { table_end };
    // Include the pool even if there were no transient spills. park()
    // records the actual occupied prefix of the reserved window.
    let caller_end = if opt.project {
        highest.max(map.caller_end(e.mem_top as usize, e.inner_end, memory_top))
    } else { 0 };
    e.heat.heads.retain(|head, lp| {
        let Some(turn) = e.heads.get(head) else { return false };
        lp.header = turn.label;
        lp.body = lp.body.filter(|&label| e.labels[label] != usize::MAX);
        true
    });
    e.heat.relocate(|label| e.labels[label] - e.base);
    let foot_tests = e.heads.values().any(turns::Turn::tests_at_foot);
    let mut head_stacks: Vec<_> = e.heads.iter().filter_map(|(&id, turn)| turn.hint(&e.low.ops[id], &e.position)).collect();
    head_stacks.sort_unstable();
    if deep { *feedback = e.feedback; }
    Ok(Laid::Whole(Structured { heat: e.heat, wide_offsets: wide, head_stacks, early: None, foot_tests, under, caller_end, variant, shapes: shapes.to_vec(), objects: false, rom: Vec::new(), external_rom: Vec::new(), notes: Vec::new(), gas_at, code: e.code, relocs: e.relocs, gas, child_gas: 0, plan: e.plan.into(), data: e.data, exact: false, refs: e.refs, turns: e.turns, places: e.loops.iter().map(|ids| ids.ranges()).collect(), paths: e.paths, methods: e.methods, whole: e.whole, jumps, calls: e.calls, memory_end: memory_top, table_end, loops_at: e.loops_at, marks, memory, trace: e.trace.pop().expect("the kernel's steps"), top: highest, grows: false, scores: e.scores, thin: Vec::new() }))
}
