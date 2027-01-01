//! Place cold source runs behind the existing returning-array ABI.
//! The caller still owns the hottest copies. A remote cut never bisects
//! a local call and cannot export a scalar through the array ABI.
use super::*;
use array::{ArrayBody, Compiled};

// A tentative cut can survive several more cuts before the next full
// assembly. Its reads must already be private, in every search mode.
pub(super) fn closed_cut(
    g: &FGraph,
    root: u32,
    path: &[steps::Step],
    span: &array::Candidate,
) -> Option<ArrayBody> {
    ArrayBody::extract(g, path, span).filter(|body| body.closed(g, root))
}

pub(super) fn split(
    cache: &CutCache<'_>,
    caller: Caller<'_>,
    children: &[Arc<Child>],
    room: &mut [usize],
) -> Option<(Structured, Outlined, Placement)> {
    let (text, opt) = (cache.text, cache.opt);
    let Caller {
        source: g, root, ..
    } = caller;
    let window = children.first()?.group.window;
    let path = steps::spine(g, root)?;
    let mut spans = array::candidates(g, &path, text);
    let sites = children
        .iter()
        .flat_map(|c| c.group.body.sites.iter().zip(&c.group.intervals));
    let extent = |span: &array::Candidate| (path[span.start].id, path[span.end - 1].end(g));
    spans.retain(|s| {
        if path[s.fill].id != window.fill {
            return false;
        }
        let (a, b) = extent(s);
        sites
            .clone()
            .all(|(site, _)| site.end < a || site.first > b || (site.first >= a && site.end <= b))
    });
    // Charge lost local uses per byte released. Prefer a cut that
    // preserves every use over one that scatters a shared helper.
    spans.sort_by_cached_key(|s| {
        let (a, b) = extent(s);
        let lost = sites
            .clone()
            .filter(|(site, _)| (a..=b).contains(&site.first))
            .map(|(_, i)| u128::from(i.weight))
            .sum::<u128>();
        (
            lost * (1 << 32) / u128::from(s.weight.max(1)),
            std::cmp::Reverse(s.weight),
        )
    });
    let words = WordSite::read(text);
    let mut kept = Vec::<Arc<Compiled>>::new();
    let mut tried = BTreeSet::new();
    let limit = opt
        .witness_limit
        .min(crate::pack::CODE_LIMIT)
        .saturating_sub(opt.image);
    let mut pending = None;
    let mut left = 0usize;
    let mut prior_stubs = 0usize;
    for s in spans {
        let (a, b) = extent(&s);
        if kept.iter().any(|r| r.body.before < b && a <= r.body.last) || tried.contains(&b) {
            continue;
        }
        let Some(body) = closed_cut(g, root, &path, &s) else {
            continue;
        };
        let available =
            |site: &Site| !body.contains(site) && !kept.iter().any(|r| r.body.contains(site));
        let picked: Vec<_> = children
            .iter()
            .map(Arc::as_ref)
            .filter(|child| {
                child
                    .group
                    .body
                    .sites
                    .iter()
                    .filter(|x| available(x))
                    .nth(1)
                    .is_some()
            })
            .collect();
        if picked.is_empty() {
            continue;
        }
        let cut = match cache.compile(body, &words) {
            Ok(cut) => cut,
            Err(why) => {
                for (buffer, needed) in why.requests() {
                    if let Some(base) = room.get_mut(buffer) {
                        *base = (*base).max(needed);
                    }
                }
                continue;
            }
        };
        if kept.iter().any(|r| r.child.code == cut.child.code) {
            continue;
        }
        // Price one ready child per endpoint in a fast trial. A scratch
        // refusal above must leave shorter alternatives eligible.
        if opt.fast {
            tried.insert(b);
        }
        let mut calls: Vec<_> = kept.iter().chain([&cut]).map(Arc::as_ref).collect();
        calls.sort_unstable_by_key(|r| r.body.skip);
        let stubs = Placement::array_stub_bytes(
            calls
                .iter()
                .map(|r| (&r.child, r.body.fill, r.body.skip, r.body.steps)),
            window.base as usize,
        )
        .ok()?;
        // Estimate savings from the code and tables in the isolated frame.
        // Only a complete linked caller decides whether deployment fits.
        let stub = stubs.saturating_sub(prior_stubs);
        let saving = (cut.wide + cut.body.table_bytes()).saturating_sub(stub);
        left = left.saturating_sub(saving);
        if left > 0 {
            pending = Some(picked);
            prior_stubs = stubs;
            tried.insert(b);
            kept.push(cut);
            continue;
        }
        let mut over = None;
        if let Some(fit) = probe(caller, &picked, &calls, opt, room, stubs, limit, &mut over) {
            return Some(fit);
        }
        if let Some(excess) = over {
            left = excess;
            prior_stubs = stubs;
            tried.insert(b);
            kept.push(cut);
            pending = None;
        }
    }
    // Stack traffic can shrink by more than the isolated child size.
    // Always measure the last unprobed set before giving it up.
    let picked = pending?;
    let mut calls: Vec<_> = kept.iter().map(Arc::as_ref).collect();
    calls.sort_unstable_by_key(|r| r.body.skip);
    probe(
        caller,
        &picked,
        &calls,
        opt,
        room,
        prior_stubs,
        limit,
        &mut None,
    )
}

fn probe(
    caller: Caller<'_>,
    picked: &[&Child],
    calls: &[&Compiled],
    opt: &Options,
    room: &mut [usize],
    stubs: usize,
    limit: usize,
    over: &mut Option<usize>,
) -> Option<(Structured, Outlined, Placement)> {
    let window = picked.first()?.group.window;
    let mut unlinked = None;
    let Some(mut linked) = assemble(caller, picked, calls, |_, _| true, opt, &mut unlinked) else {
        *over = unlinked.map(|bytes| (bytes + stubs).saturating_sub(limit));
        return None;
    };
    if linked.code.calls.len() != calls.len() {
        return None;
    }

    let bytes =
        linked.code.linked().len() + stubs + if linked.code.data.is_empty() { 0 } else { 4 };
    if bytes > limit {
        *over = Some(bytes - limit);
        return None;
    }
    let local = linked.witness(picked)?;
    let frames = calls
        .iter()
        .map(|r| {
            (
                r.child.clone(),
                (r.body.fill, r.body.skip, r.body.steps, r.body.args.clone()),
            )
        })
        .collect();
    let Ok(plan) = Placement::arrays(
        &mut linked.code,
        linked.sites,
        frames,
        window.base as usize,
        opt.witness_limit,
    ) else {
        return None;
    };
    if !linked.code.under.is_empty() {
        remember(room, &linked.code.under);
        return None;
    }
    Some((
        linked.code,
        Outlined {
            local,
            bodies: picked.len() + calls.len(),
            calls: linked.calls.len() + calls.len(),
            ..Default::default()
        },
        plan,
    ))
}
