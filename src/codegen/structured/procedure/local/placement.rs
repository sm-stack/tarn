//! Place cold source runs behind the existing returning-array ABI.
//! The caller still owns the hottest copies. A remote cut never bisects
//! a local call and cannot export a scalar through the array ABI.
use super::*;
use array::{ArrayBody, Compiled};

pub(super) fn split(
    caller: Caller<'_>,
    text: &str,
    children: &[Child],
    opt: &Options,
    room: &mut [usize],
) -> Option<(Structured, Outlined, Placement)> {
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
    let mut kept = Vec::<Compiled>::new();
    let mut tried = BTreeSet::new();
    for s in spans {
        let (a, b) = extent(&s);
        if kept.iter().any(|r| r.body.before < b && a <= r.body.last) || tried.contains(&b) {
            continue;
        }
        let Some(body) = ArrayBody::extract(g, &path, &s) else {
            continue;
        };
        let available =
            |site: &Site| !body.contains(site) && !kept.iter().any(|r| r.body.contains(site));
        let picked: Vec<_> = children
            .iter()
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
        // As in try_fill, reject escaping words before scheduling.
        if opt.fast && !body.closed(g, root) {
            continue;
        }
        let cut = match body.compile_with(opt, &words) {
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
        let mut calls: Vec<_> = kept.iter().chain([&cut]).collect();
        calls.sort_unstable_by_key(|r| r.body.skip);
        let mut unlinked = None;
        let Some(mut linked) = assemble(caller, &picked, &calls, |_, _| true, opt, &mut unlinked)
        else {
            // One cut may leave the caller beyond PUSH2. Keep the child
            // pending, but only a fully linked caller can be deployed.
            if unlinked.is_some() {
                tried.insert(b);
                kept.push(cut);
            }
            continue;
        };
        if linked.code.calls.len() != calls.len() {
            continue;
        }
        let Some(local) = linked.witness(&picked) else {
            continue;
        };
        let stubs = Placement::array_stub_bytes(
            calls
                .iter()
                .map(|r| (&r.child, r.body.fill, r.body.skip, r.body.steps)),
            window.base as usize,
        )
        .ok()?;
        let bytes =
            linked.code.linked().len() + stubs + if linked.code.data.is_empty() { 0 } else { 4 };
        if bytes + opt.image > opt.witness_limit.min(crate::pack::CODE_LIMIT) {
            tried.insert(b);
            kept.push(cut);
            continue;
        }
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
            continue;
        };
        if !linked.code.under.is_empty() {
            remember(room, &linked.code.under);
            continue;
        }
        return Some((
            linked.code,
            Outlined {
                local,
                bodies: picked.len() + calls.len(),
                calls: linked.calls.len() + calls.len(),
                ..Default::default()
            },
            plan,
        ));
    }
    None
}
