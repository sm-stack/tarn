//! Which methods of a stateful contract leave its router for a facet, where
//! the code is over the limit of a deployed code however much it shares.
//!
//! The costliest methods go first unless the project gives call weights. Those with
//! one body go together, since it is laid out once for all of them. Bytes are
//! guessed from the steps of a method until a layout says how many there are:
//! TxSplit.lean asks again with what it measured. Once the router fits, small
//! methods come back into the bytes that it has left. Nothing here is trusted. A
//! wrong choice costs gas or a build, and `Split.split_ok` checks the cut.

use super::{remote::{self, Region, Transfer}, Result};
use serde::{Deserialize, Serialize};
use std::cmp::Reverse;
use std::fs;
use std::path::Path;

/// The bytes that `EVM.mark` puts after the code of a facet.
pub const STUB: usize = 12;

/// The facets of the last build, if it had to make any.
pub const BUILT: &str = "../out/facets.json";

/// What a deployed code may have. A test gives less, so that a small contract
/// is over it.
pub fn limit() -> usize {
    let given = std::env::var("TARN_SPLIT_LIMIT").ok().and_then(|n| n.parse().ok());
    given.map_or(super::CODE_LIMIT, |n: usize| n.min(super::CODE_LIMIT))
}

/// What stands between the size of a code and why it is not split.
pub const NO_SPLIT: &str = ". No split into facets: ";

/// What is wrong with a code of `size` bytes, its immutable words included, that
/// is over the limit and that no split helps, since `why`.
pub fn no_split(size: usize, limit: usize, why: &str) -> String {
    let over = super::deployable(size).err().map_or_else(|| format!("the runtime has {size} B, and a code may have {limit}"), |e| e.to_string());
    format!("{over}{NO_SPLIT}{why}")
}

/// Expected refusals from the planner and TxSplit's router and facet
/// size checks. The planner runs as a child and prints a CLI diagnostic.
pub(super) fn refused(why: &str) -> bool {
    let line = why.lines().next().unwrap_or_default();
    let line = line.strip_prefix("tarn: ").unwrap_or(line);
    if let Some(layout) = line.strip_prefix("the optimizer exited with 1, asked for ") {
        let name = layout.split_once(':').map_or(layout, |(name, _)| name);
        return name == "Witness" || name.strip_prefix("Facet").is_some_and(|n| n.parse::<usize>().is_ok());
    }
    matches!(line, CHANGED | "no router within the limit" | "the router shares code with the addresses of its facets"
        | "the length of the router does not settle with the addresses of its facets"
        | "a test of the table compares nothing" | "a test of the table compares otherwise"
        | "a test of the table names no selector" | "the table has fewer methods"
        | "no receive" | "receive is another choice")
        || line.starts_with("the router has ") && (line.contains(" B with no method left to move,")
            || line.contains(" B with the addresses of its facets,"))
        || line.starts_with("a facet of one method has ")
        || line.starts_with("no place for the marks of Facet")
        || line.starts_with("marked Facet") && line.ends_with(" exceeds the runtime limit")
}

/// Whether the last build is a router and facets.
pub fn built() -> bool {
    Path::new(BUILT).exists()
}

/// For `--ethlib`, which knows a theorem about one code. `found` is whether the
/// last build has more.
pub fn refuse(found: bool) -> Result<()> {
    if found {
        return Err("--ethlib does not take a contract that is a router and facets: the bridge has no rule for a router's DELEGATECALL yet. 'tarn audit' without --ethlib checks and replays the proof of all its codes".into());
    }
    Ok(())
}

/// The facets that the last build says it has, if it had to make any: the
/// address of each and its code.
pub fn read() -> Result<Option<Vec<(String, Vec<u8>)>>> {
    if !built() { return Ok(None); }
    let list: Vec<Facet> = serde_json::from_str(&fs::read_to_string(BUILT)?).map_err(|e| format!("{BUILT}: {e}"))?;
    list.into_iter().enumerate().map(|(i, facet)| {
        if facet.code != format!("Facet{i}.hex") { return Err(format!("{BUILT} names {} for facet {i}", facet.code).into()); }
        Ok((facet.address, super::audit::input(&format!("../out/{}", facet.code))?))
    }).collect::<Result<_>>().map(Some)
}

/// Forget the facets of the build before, whose modules are in the module
/// `bundled` and below it. A file that no build wrote stays.
pub fn remove(bundled: &str) -> Result<()> {
    if built() { fs::remove_file(BUILT)?; }
    super::parts::remove(bundled)
}

/// A facet as it is deployed: `out/Facet<i>.hex` in the order of the list.
#[derive(Debug, PartialEq, Serialize, Deserialize)]
pub struct Facet {
    pub address: String,
    pub code: String,
    pub selectors: Vec<String>,
}

impl Facet {
    /// The trace of TxSplit.lean and the facets that its last lines name:
    /// `facet <address> <file> <selector> ...`.
    pub fn read(said: &str) -> Result<(String, Vec<Facet>)> {
        let (lines, rest): (Vec<_>, Vec<_>) = said.lines().partition(|line| line.starts_with("facet "));
        let facets = lines.iter().map(|line| {
            let mut words = line.split(' ').skip(1).map(str::to_owned);
            Some(Facet { address: words.next()?, code: words.next()?, selectors: words.collect() })
        }).collect::<Option<Vec<_>>>().filter(|facets| !facets.is_empty()).ok_or("the split named no facet")?;
        Ok((rest.join("\n"), facets))
    }
}

/// A method of the table, in the order of the source.
#[derive(Clone, Debug)]
pub struct Method {
    pub selector: u32,
    pub steps: usize,
    /// Estimated gas of the source arm, or zero when the manifest supplies weights.
    cost: u64,
    /// The first method with the same body: itself if no other has it.
    pub like: u32,
    /// Why no facet can have it.
    pub stays: Option<String>,
}

/// What the last layout of the router was: how many methods had left it and
/// its bytes.
#[derive(Clone, Copy)]
pub struct Tried {
    pub gone: usize,
    pub size: usize,
}

/// The methods that may leave, those with one body together, in the order in
/// which they do.
struct Bodies<'a> {
    order: Vec<Vec<&'a Method>>,
    /// Of every body, those that stay too.
    steps: usize,
    whole: usize,
}

impl<'a> Bodies<'a> {
    fn new(methods: &'a [Method], weight: &impl Fn(u32) -> u64, whole: usize) -> Self {
        let mut order: Vec<Vec<&Method>> = Vec::new();
        for m in methods {
            match order.iter_mut().find(|of| of[0].selector == m.like) {
                Some(of) => of.push(m),
                None => order.push(vec![m]),
            }
        }
        let steps = order.iter().map(|of| of[0].steps).sum::<usize>().max(1);
        order.retain(|of| Region::Method { movable: of.iter().all(|m| m.stays.is_none()) }.transfer() == Transfer::DelegateCall);
        // A stable sort leaves exact ties in the source table's order.
        order.sort_by_key(|of| (calls(of, weight), Reverse(of[0].steps)));
        Bodies { order, steps, whole }
    }

    fn bytes(&self, of: &[&Method]) -> usize {
        (of[0].steps * self.whole).div_ceil(self.steps)
    }

    /// How many bodies `methods` of them are.
    fn first(&self, methods: usize) -> usize {
        let mut left = methods;
        self.order.iter().take_while(|of| { let more = left > 0; left = left.saturating_sub(of.len()); more }).count()
    }

    /// The selectors of each facet, where `gone` is what leaves.
    fn facets(&self, mut gone: Vec<&Vec<&Method>>, limit: usize) -> Vec<Vec<u32>> {
        // A tenth is left for what the guess does not see.
        let room = remote::room(limit - limit / 10, Transfer::DelegateCall);
        let mut facets: Vec<(usize, Vec<u32>)> = Vec::new();
        // By their selectors, so that one test of the router can tell facets apart.
        gone.sort_by_key(|of| of.iter().map(|m| m.selector).min());
        for of in gone {
            let size = self.bytes(of);
            let selectors = of.iter().map(|m| m.selector);
            match facets.last_mut() {
                Some((held, takes)) if *held + size <= room => {
                    *held += size;
                    takes.extend(selectors);
                }
                _ => facets.push((size, selectors.collect())),
            }
        }
        facets.into_iter().map(|(_, takes)| takes).collect()
    }
}

/// A fixed forwarding charge costs a larger fraction of a cheap call.
/// Use reciprocal gas as its weight for both eviction and refill. Scale to
/// the range of manifest weights and count each selector of a shared body.
fn calls(of: &[&Method], weight: &impl Fn(u32) -> u64) -> u64 {
    of.iter().map(|m| match m.cost {
        0 => weight(m.selector),
        gas => (u64::from(u32::MAX) / gas).max(1),
    }).sum()
}

/// The selectors of each facet for the next layout. `whole` is the size with
/// every method in one code and `limit` what a code may have.
pub fn plan(methods: &[Method], weight: impl Fn(u32) -> u64, whole: usize, tried: Tried, limit: usize) -> std::result::Result<Vec<Vec<u32>>, String> {
    let bodies = Bodies::new(methods, &weight, whole);
    let mut gone = bodies.first(tried.gone);
    let mut over = tried.size.saturating_sub(limit);
    while over > 0 {
        let Some(of) = bodies.order.get(gone) else {
            let stay: Vec<_> = methods.iter()
                .filter_map(|m| m.stays.as_ref().map(|why| format!("\n    0x{:08x}: {why}", m.selector))).collect();
            return Err(format!("the router has {} B with no method left to move, and a code may have {limit}{}", tried.size,
                if stay.is_empty() { String::new() } else { format!(". These stay in it:{}", stay.concat()) }));
        };
        over = over.saturating_sub(bodies.bytes(of));
        gone += 1;
    }
    Ok(bodies.facets(bodies.order[..gone].iter().collect(), limit))
}

/// The same once a router fits with the methods `gone` in facets and has `spare`
/// bytes left: those with the most calls for a byte come back, as far as the
/// bytes go. One that is never called has nothing to gain there. The last body
/// in a facet stays, since all of them in one code were too much.
pub fn refill(methods: &[Method], weight: impl Fn(u32) -> u64, whole: usize, gone: &[u32], spare: usize, limit: usize) -> Vec<Vec<u32>> {
    let bodies = Bodies::new(methods, &weight, whole);
    let mut gone: Vec<_> = bodies.order.iter().filter(|of| gone.contains(&of[0].selector)).collect();
    let mut by_worth: Vec<_> = gone.iter().map(|of| (calls(of, &weight), bodies.bytes(of), of[0].selector)).filter(|of| of.0 > 0).collect();
    by_worth.sort_by(|a, b| (u128::from(b.0) * a.1 as u128).cmp(&(u128::from(a.0) * b.1 as u128)).then(a.2.cmp(&b.2)));
    let mut left = spare;
    for (_, size, selector) in by_worth {
        if size <= left && gone.len() > 1 {
            left -= size;
            gone.retain(|of| of[0].selector != selector);
        }
    }
    bodies.facets(gone, limit)
}

/// A method as the script writes it: `<selector>:<steps>:<like>:<cost>:<why it stays>`.
pub fn method(said: &str) -> std::result::Result<Method, String> {
    let wrong = || format!("a method: {said}");
    let mut parts = said.splitn(5, ':');
    let selector = parts.next().and_then(|s| s.parse().ok()).ok_or_else(wrong)?;
    let steps = parts.next().and_then(|s| s.parse().ok()).ok_or_else(wrong)?;
    let like = parts.next().and_then(|s| s.parse().ok()).ok_or_else(wrong)?;
    let cost = parts.next().and_then(|s| s.parse().ok()).ok_or_else(wrong)?;
    let stays = parts.next().filter(|why| !why.is_empty()).map(str::to_owned);
    Ok(Method { selector, steps, like, cost, stays })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_refinement_for_ethlib_is_refused_for_a_router() {
        assert!(refuse(false).is_ok());
        let why = refuse(true).unwrap_err().to_string();
        assert!(why.contains("--ethlib does not take a contract that is a router and facets") && why.contains("'tarn audit' without --ethlib"), "{why}");
    }

    fn methods(steps: &[usize]) -> Vec<Method> {
        steps.iter().enumerate().map(|(i, &steps)| Method { selector: i as u32, steps, cost: 0, like: i as u32, stays: None }).collect()
    }

    #[test]
    fn expensive_calls_and_writes_leave_before_views_and_come_back_last() {
        // A pure method, a warm SLOAD, a cold CALL and a nonzero SSTORE.
        // Give them the same size to isolate the cost of the effects.
        let mut all = methods(&[10; 4]);
        for (m, cost) in all.iter_mut().zip([30, 127, 2627, 2927]) { m.cost = cost; }
        let next = |size| plan(&all, |_| 1, 4000, Tried { gone: 0, size }, 3000).unwrap();
        assert_eq!(next(3001), [[3]]);
        assert_eq!(next(4001), [[2, 3]]);
        assert_eq!(refill(&all, |_| 1, 4000, &[1, 2, 3], 1000, 3000), [[2, 3]]);
    }

    #[test]
    fn a_partial_weight_table_keeps_the_default_of_one_for_unlisted_methods() {
        let all = methods(&[10; 4]);
        let weight = |id| if id == 3 { 100 } else { 1 };
        assert_eq!(plan(&all, weight, 4000, Tried { gone: 0, size: 4001 }, 3000).unwrap(), [[0, 1]]);
        assert_eq!(refill(&all, weight, 4000, &[0, 1, 3], 1000, 3000), [[0, 1]]);
    }

    #[test]
    fn equal_cost_and_size_leave_in_source_order_across_router_retries() {
        let mut all = methods(&[10; 4]);
        all.reverse();
        for m in &mut all { m.cost = 100; }
        let next = |gone| plan(&all, |_| 1, 4000, Tried { gone, size: 3001 }, 3000).unwrap();
        assert_eq!(next(0), [[3]]);
        assert_eq!(next(1), [[2, 3]]);
        assert_eq!(next(0), [[3]]);
    }

    #[test]
    fn the_methods_with_the_lowest_weights_leave_first_and_no_more_than_it_takes() {
        // Arrange: 100 B a step.
        let all = methods(&[10, 10, 10, 10]);
        let weight = |id| [90, 1, 50, 2][id as usize];
        let next = |gone, size| plan(&all, weight, 4000, Tried { gone, size }, 3000).unwrap();

        // Act and assert
        assert_eq!(next(0, 3001), [[1]]);
        assert_eq!(next(0, 4001), [vec![1, 3]]);
        assert_eq!(next(1, 3001), [vec![1, 3]], "one more than the last time");
        assert_eq!(next(1, 3000), [[1]], "a router that fits keeps the rest");
        assert_eq!(plan(&all, |id| 9 - u64::from(id), 4000, Tried { gone: 0, size: 5000 }, 3000).unwrap(), [vec![2, 3]], "in the order of their selectors");
    }

    #[test]
    fn of_two_that_are_called_alike_the_larger_leaves_first() {
        let all = methods(&[1, 9, 3]);
        assert_eq!(plan(&all, |_| 1, 1300, Tried { gone: 0, size: 1300 }, 1000).unwrap(), [[1]]);
    }

    #[test]
    fn methods_with_one_body_leave_together_and_count_once() {
        // Arrange: 0 and 2 have one body, so there are three of 100 B a step.
        let mut all = methods(&[10, 10, 10, 10]);
        all[2].like = 0;
        let weight = |id| [2, 4, 1, 90][id as usize];
        let next = |gone, size| plan(&all, weight, 3000, Tried { gone, size }, 2500).unwrap();

        // Act and assert
        assert_eq!(next(0, 2501), [[0, 2]], "3 calls of the one body against 4 of the next");
        assert_eq!(next(2, 2501), [vec![0, 2, 1]]);
        assert_eq!(next(2, 2500), [[0, 2]]);
    }

    #[test]
    fn a_local_alias_keeps_the_entire_body_in_the_router() {
        let mut all = methods(&[10, 10, 10]);
        all[1].like = 0;
        all[1].stays = Some("caller data".into());
        let tried = Tried { gone: 0, size: 1500 };
        assert_eq!(plan(&all, |id| id.into(), 2000, tried, 1000).unwrap(), [[2]]);
    }

    #[test]
    fn a_method_that_has_to_stay_is_never_moved_and_is_named_where_nothing_else_is_left() {
        let mut all = methods(&[10, 10]);
        all[0].stays = Some("it can end in SELFDESTRUCT".into());
        let next = |gone| plan(&all, |id| id.into(), 2000, Tried { gone, size: 1500 }, 1000);

        assert_eq!(next(0).unwrap(), [[1]]);
        let why = next(1).unwrap_err();
        assert!(why.contains("1500 B") && why.contains("0x00000000: it can end in SELFDESTRUCT"), "{why}");
    }

    #[test]
    fn a_facet_that_would_be_over_the_limit_is_two() {
        let all = methods(&[10, 10, 10, 10]);
        let cut = plan(&all, |id| id.into(), 4000, Tried { gone: 0, size: 6000 }, 2300).unwrap();
        assert_eq!(cut, [vec![0, 1], vec![2, 3]]);
        // One method alone is a facet, also over the limit: the layout says.
        assert_eq!(plan(&all[..1], |_| 1, 4000, Tried { gone: 0, size: 4000 }, 2000).unwrap(), [[0]]);
    }

    /// 100 B a step: a large method that is called most, a large one and three
    /// views that are called alike.
    fn pool() -> Vec<Method> {
        methods(&[150, 100, 1, 2, 1])
    }

    fn often(id: u32) -> u64 {
        [100, 1, 1, 1, 1][id as usize]
    }

    #[test]
    fn small_views_come_back_into_the_bytes_that_the_router_has_left() {
        // Arrange: all but the first had to leave, for a limit of 20,000.
        let all = pool();
        let gone = plan(&all, often, 25_400, Tried { gone: 4, size: 15_000 }, 20_000).unwrap();
        assert_eq!(gone, [[1, 2, 3, 4]], "without the bytes that are left the views stay out");

        // Act
        let after = |spare| refill(&all, often, 25_400, &[1, 2, 3, 4], spare, 20_000);

        // Assert
        assert_eq!(after(4800), [[1]], "the views are back, and what is too large stays");
        assert_eq!(after(0), gone);
    }

    #[test]
    fn those_with_the_most_calls_for_a_byte_come_back_first() {
        let all = pool();
        let after = |weights: [u64; 5], spare| refill(&all, |id| weights[id as usize], 25_400, &[1, 2, 3, 4], spare, 20_000);

        assert_eq!(after([100, 1, 1, 1, 1], 200), [[1, 3]], "two of 100 B before one of 200 B");
        assert_eq!(after([100, 1, 1, 9, 1], 200), [[1, 2, 4]], "9 calls for 200 B before one for 100 B");
        assert_eq!(after([100, 1, 1, 9, 1], 100), [[1, 3, 4]], "and what fits where the first does not");
    }

    #[test]
    fn a_method_that_is_never_called_does_not_come_back() {
        assert_eq!(refill(&pool(), |id| [100, 1, 0, 1, 1][id as usize], 25_400, &[1, 2, 3, 4], 4800, 20_000), [[1, 2]]);
    }

    #[test]
    fn methods_with_one_body_come_back_together_and_count_once() {
        let mut all = pool();
        all[4].like = 2;
        assert_eq!(refill(&all, often, 25_300, &[1, 2, 3, 4], 100, 20_000), [[1, 3]]);
        assert_eq!(refill(&all, often, 25_300, &[1, 2, 3, 4], 99, 20_000), [[1, 2, 4, 3]]);
    }

    #[test]
    fn one_method_is_left_in_a_facet_and_none_that_did_not_leave_is_touched() {
        let all = methods(&[10, 10, 10]);
        assert_eq!(refill(&all, |id| id.into(), 3000, &[0], 9000, 2500), [[0]], "the last one");
        assert_eq!(refill(&all, |id| 9 - u64::from(id), 3000, &[1, 2], 9000, 2500), [[2]]);
    }

    #[test]
    fn a_code_that_no_split_helps_is_still_one_over_the_size_limit() {
        // Act
        let real = no_split(25794, 24576, "the words are too many");
        let made_up = no_split(780, 520, "the words are too many");

        // Assert: the limit of a test is not that of EIP-170.
        assert_eq!(real, "the runtime has 25794 B and exceeds EIP-170 (24576 B). No split into facets: the words are too many");
        assert_eq!(made_up, "the runtime has 780 B, and a code may have 520. No split into facets: the words are too many");
    }

    #[test]
    fn a_method_is_read_as_the_script_writes_it() {
        let read = |s| method(s).map(|m| (m.selector, m.steps, m.like, m.cost, m.stays));
        assert_eq!(read("7:3:5:103:"), Ok((7, 3, 5, 103, None)));
        assert_eq!(read("7:3:7:0:it stays: here"), Ok((7, 3, 7, 0, Some("it stays: here".into()))));
        for wrong in ["", "7", "7:3:", "7:3:7:x:", "x:3:7:0:", "7:y:7:0:", "4294967296:1:7:0:"] {
            assert!(read(wrong).is_err(), "{wrong}");
        }
    }
}

const CHANGED: &str = "the kept facets no longer fit";
const RECORD: &str = "TARN_FACETS_RECORD";
const WARM: &str = "TARN_FACETS_WARM";

/// Capture the table at the planner boundary. Only TxSplit knows aliases
/// and the fallback flag. Its first route is always the router.
#[derive(Serialize, Deserialize)]
struct Partition {
    version: u8,
    epoch: String,
    key: String,
    graph: String,
    table: String,
    fallback: bool,
    facets: Vec<Vec<u32>>,
}

fn digest(bytes: impl AsRef<[u8]>) -> String {
    use sha2::Digest;
    format!("{:x}",sha2::Sha256::digest(bytes))
}

fn table(methods: &[Method]) -> String {
    let entries: Vec<_> = methods.iter().map(|m|(m.selector,m.like,&m.stays)).collect();
    digest(format!("{entries:?}"))
}

impl Partition {
    fn valid(&self, methods: &[Method]) -> bool {
        let mut seen = std::collections::BTreeSet::new();
        self.table == table(methods) && !self.facets.is_empty() && self.facets.iter().all(|group|
            !group.is_empty() && group.iter().all(|&id| seen.insert(id) &&
                methods.iter().any(|m| m.selector == id && m.stays.is_none())))
    }
}

fn recording() -> Option<std::path::PathBuf> {
    std::env::var_os(RECORD).map(Into::into)
}

fn kept() -> std::result::Result<Option<Partition>, &'static str> {
    let Some(path) = std::env::var_os(WARM) else { return Ok(None) };
    fs::read(path).ok().and_then(|b|serde_json::from_slice(&b).ok()).map(Some).ok_or(CHANGED)
}

pub fn route(fallback: bool) -> std::result::Result<(), &'static str> {
    if let Some(dir) = recording() {
        let path = dir.join("fallback");
        if !path.exists() {
            if kept()?.is_some_and(|p|p.fallback != fallback) { return Err(CHANGED); }
            let _ = fs::write(path, fallback.to_string());
        }
    }
    Ok(())
}

pub fn partition(methods:&[Method], gone:usize, refill:Option<&[Vec<u32>]>) -> std::result::Result<Option<Vec<Vec<u32>>>, &'static str> {
    if gone == 0 && refill.is_none() {
        if let Some(dir) = recording() { let _ = fs::write(dir.join("table"), table(methods)); }
    }
    let Some(old) = kept()? else {return Ok(None)};
    if !old.valid(methods) || refill.is_none() && gone != 0 { return Err(CHANGED); }
    if let (Some(cold),Some(dir)) = (refill, recording()) {
        let returns = old.facets.iter().flatten().count().saturating_sub(cold.iter().flatten().count());
        if returns > 0 { let _ = fs::write(dir.join("returns"), returns.to_string()); }
    }
    Ok(Some(old.facets))
}

fn selectors(facets: &[Facet]) -> Option<Vec<Vec<u32>>> {
    facets.iter().map(|f|f.selectors.iter().map(|s|u32::from_str_radix(s.trim_start_matches("0x"),16).ok()).collect()).collect()
}

pub(super) struct Warm {
    dir: tempfile::TempDir,
    file: std::path::PathBuf,
    next: Partition,
    prior: Option<Partition>,
}

impl Warm {
    pub fn start(cache:&super::cache::Cache, options:&str, command:&mut std::process::Command) -> Option<Self> {
        let epoch = cache.epoch.file_name()?.to_str()?.to_owned();
        let file = cache.epoch.parent()?.join("facets.json");
        let graph = digest(fs::read("../out/Witness.graph").ok()?);
        let key = digest(options);
        let dir = tempfile::tempdir_in(".lake").ok()?;
        let prior = cache.warm.then(||fs::read(&file).ok()).flatten()
            .and_then(|b|serde_json::from_slice::<Partition>(&b).ok())
            .filter(|p|p.version == 1 && p.epoch == epoch && p.graph != graph);
        let prior = prior.filter(|p| {
            if p.key == key { return true; }
            println!("  [facets] the kept partition no longer fits: searching again");
            false
        });
        if let Some(p) = &prior {
            let snapshot = dir.path().join("kept");
            fs::write(&snapshot,serde_json::to_vec(p).ok()?).ok()?;
            command.env(WARM, snapshot);
        }
        command.env(RECORD,dir.path());
        let next = Partition {version:1,epoch,key,graph,table:String::new(),fallback:false,facets:vec![]};
        Some(Self {dir,file,next,prior})
    }

    pub fn trying(&self) -> bool {self.prior.is_some()}

    pub fn matches(&self, facets:&[Facet]) -> bool {
        self.prior.as_ref().is_none_or(|old| selectors(facets).as_ref() == Some(&old.facets))
    }

    pub fn retry(&mut self, command:&mut std::process::Command) {
        println!("  [facets] the kept partition no longer fits: searching again");
        self.prior = None;
        command.env_remove(WARM);
        for file in ["fallback","returns","table"] { let _ = fs::remove_file(self.dir.path().join(file)); }
    }

    pub fn finish(mut self, facets:&[Facet]) -> Option<()> {
        if self.trying() {
            println!("  [facets] kept the partition of the last build ({} facets)",facets.len());
            if let Ok(n) = fs::read_to_string(self.dir.path().join("returns")) {
                println!("  [facets] {n} methods would return to the router: 'tarn test --rebalance-facets' searches again");
            }
        }
        self.next.facets = selectors(facets)?;
        self.next.table = fs::read_to_string(self.dir.path().join("table")).ok()?;
        self.next.fallback = fs::read_to_string(self.dir.path().join("fallback")).ok()?.parse().ok()?;
        let tmp = tempfile::NamedTempFile::new_in(self.file.parent()?).ok()?;
        serde_json::to_writer(tmp.as_file(), &self.next).ok()?;
        tmp.persist(&self.file).ok()?;
        Some(())
    }
}

pub(super) fn discard_attempt(out: &Path) -> Result<()> {
    for entry in fs::read_dir(out)? {
        let entry = entry?;
        let name = entry.file_name();
        let Some((id,ext)) = name.to_str().and_then(|s|s.strip_prefix("Facet")).and_then(|s|s.split_once('.')) else {continue};
        if id.parse::<usize>().is_ok_and(|i|i.to_string() == id) && matches!(ext,
            "graph"|"runtime.hex"|"hex"|"low"|"ir"|"facts"|"gas"|"plan"|"price"|"rewrite"|"sites"|"unified"|"under"|"schedule"|"lean") {
            fs::remove_file(entry.path())?;
        }
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn only_the_same_table_and_final_lists_accept_a_warm_split() {
    let methods = vec![method("1:10:1:20:").unwrap(),method("2:10:2:30:").unwrap()];
    let old = Partition{version:1,epoch:String::new(),graph:String::new(),key:String::new(),
        table:table(&methods),fallback:false,facets:vec![vec![1,2]]};
    let mut edited = methods.clone();
    edited[0].steps *= 2;
    assert!(old.valid(&edited));
    edited[0].selector = 9;
    assert!(!old.valid(&edited));
    assert!(!old.valid(&methods[..1]));
    edited.push(method("3:20:3:40:").unwrap());
    assert!(!old.valid(&edited));
    edited = methods.clone();
    edited[0].stays = Some("local".into());
    assert!(!old.valid(&edited));
    let warm = Warm{dir:tempfile::tempdir().unwrap(),file:Default::default(),
        next:serde_json::from_slice(&serde_json::to_vec(&old).unwrap()).unwrap(),prior:Some(old)};
    let read = |s| Facet::read(s).unwrap().1;
    assert!(warm.matches(&read("facet a Facet0.hex 0x00000001 0x00000002")));
    assert!(!warm.matches(&read("facet a Facet0.hex 0x00000001\nfacet b Facet1.hex 0x00000002")));
    assert!(refused(CHANGED));
    assert!(refused("the router has 600 B with the addresses of its facets, and may have 520"));
}
