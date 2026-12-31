//! What layouts of one contract are compared by. Every choice that sets bytes
//! against gas asks an `Objective`:
//!
//! ```text
//! TotalCost = byte_gas * bytes + runs * sum(w_i * gas_i)
//! ```
//!
//! where `gas_i` is a way through the code that returns and `w_i` the share of
//! the calls that take it. A price alone would let a call pay for bytes, so an
//! objective also bounds what one way may cost more (`max_regress`).
//!
//! `opt = "gas"` and `opt = "size"` are two values of it. A pass that shares
//! code asks `gain` of each group of copies, whatever form the shared code has.
//! Nothing here is trusted.
use super::Options;
use crate::lower::{LOp, Lowered};
use ruint::aliases::U256;
use std::collections::BTreeMap;

/// What a call that reverts may cost more in a layout that is cheaper.
pub const REVERT_ALLOWANCE: u32 = 16;

/// What a call that returns may cost more for `opt = "size"`, before anything
/// is shared.
pub const SIZE_GAS: u32 = 35;

/// Frequency estimates are layout hints only. Neither the gas model nor the
/// per-path regression limits depend on them. A zero count is evidence too.
#[derive(Clone, Debug, Default)]
pub(super) struct Heat {
    pub weights: &'static [(u32, u32)],
    /// Selector of the method currently being laid out, if any.
    pub active: Option<u32>,
    /// Ordered loops, indexed by the lowered Head, not by emitted PC.
    pub heads: BTreeMap<usize, LoopHeat>,
    /// Counted bodies, indexed by the number on the LOOP record.
    pub counted: BTreeMap<usize, u64>,
    /// Expected reads at each operation, relative to one method entry.
    pub frequency: Vec<u64>,
    /// One head per turn cost, including early exits.
    pub latches: Vec<usize>,
}

#[derive(Clone, Debug)]
pub(super) struct LoopHeat {
    pub trips: Option<u64>,
    pub parents: Vec<usize>,
    pub fork: usize,
    /// Labels while emitting, byte offsets after linking.
    pub header: usize,
    pub body: Option<usize>,
}

impl Heat {
    pub fn weight(weights: &[(u32, u32)], selector: Option<u32>) -> u64 {
        selector.and_then(|id| weights.iter().find(|w| w.0 == id)).map_or(1, |w| w.1.into())
    }

    /// Compare deployment once against work paid by the active method.
    /// Before the dispatch and in a single-entry frame every call pays.
    pub fn price(&self, objective: &Objective, bytes: usize, gas: u128) -> u128 {
        let calls = self.weights.iter().map(|w| u64::from(w.1)).sum::<u64>().max(1);
        let share = self.active.map_or(calls, |id| Self::weight(self.weights, Some(id)));
        objective.total(bytes, calls, gas.saturating_mul(share.into()))
    }

    /// Amortize a local choice over this method's share of calls and
    /// the enclosing turns. Counted bodies already scale their runs.
    pub fn runs(&self, runs: u64, at: usize) -> u64 {
        let visits = u128::from(runs) * u128::from(self.at(at));
        let Some(id) = self.active else { return visits.min(u64::MAX.into()) as u64 };
        let calls = self.weights.iter().map(|w| u128::from(w.1)).sum::<u128>().max(1);
        let share = u128::from(Self::weight(self.weights, Some(id)));
        visits.saturating_mul(share).div_ceil(calls).min(u64::MAX.into()) as u64
    }

    pub fn trips(&self, head: usize) -> u64 {
        self.heads.get(&head).and_then(|lp| lp.trips).unwrap_or(TURNS)
    }

    pub fn visits(&self, head: usize) -> u64 {
        self.heads.get(&head).map_or(TURNS, |lp| {
            lp.parents.iter().fold(self.trips(head), |n, &outer| n.saturating_mul(self.trips(outer)))
        })
    }

    pub fn at(&self, id: usize) -> u64 {
        self.frequency.get(id).copied().unwrap_or(1)
    }

    pub fn relocate(&mut self, moved: impl Fn(usize) -> usize) {
        for lp in self.heads.values_mut() {
            lp.header = moved(lp.header);
            lp.body = lp.body.map(&moved);
        }
    }

    /// Use the lowerer's inclusive bound and the word operations of Tx.Bounds.
    /// The checker deliberately keeps no field bound for computed words. These
    /// estimates are separate, and never justify a reduction or remove a test.
    pub fn known(low: &Lowered, count: u32) -> Option<u64> {
        Self::bounded(low, count, None)
    }

    /// Earlier checks on this effect chain dominate the loop. A sibling's
    /// check does not. Keep these bounds local even for a shared count.
    pub fn bounded(low: &Lowered, count: u32, mut prev: Option<u32>) -> Option<u64> {
        use crate::graph::Effect::{Check, Panic, Refuse};
        use LOp::*;
        if let Num(n) | Const(n) = low.ops[count as usize] { return Some(n.saturating_to()); }
        let mut limits = BTreeMap::<u32, U256>::new();
        while let Some(id) = prev {
            let Effect(op, args, before) = low.ops[id as usize] else { break };
            prev = before;
            if !matches!(op, Check | Panic(_) | Refuse(_)) { continue; }
            let Some(&test) = args.words().first() else { continue };
            let (test, positive) = match low.ops[test as usize] {
                IsZero(x) => (x, matches!(op, Refuse(_))),
                _ => (test, !matches!(op, Refuse(_))),
            };
            let (word, limit, strict) = match low.ops[test as usize] {
                Lt(x, y) if positive => (x, y, true),
                Lt(x, y) => (y, x, false),
                Eq(x, y) if positive => (x, y, false),
                _ => continue,
            };
            let limit = low.bound[limit as usize].saturating_sub(U256::from(strict));
            limits.entry(word).and_modify(|hi| *hi = (*hi).min(limit)).or_insert(limit);
        }
        let mut hi = Vec::<U256>::with_capacity(count as usize + 1);
        for (id, op) in low.ops[..=count as usize].iter().enumerate() {
            let at = |v: u32| hi[v as usize];
            let literal = |v: u32| match low.ops[v as usize] { Num(n) | Const(n) => Some(n), _ => None };
            let bound = match *op {
                And(a,b) => at(a).min(at(b)),
                Xor(a,b) | Or(a,b) => U256::MAX >> at(a).max(at(b)).leading_zeros(),
                WShl(k,a) => at(a).checked_shl(k as usize).unwrap_or(U256::MAX),
                ShlBy(k,a) => literal(k).and_then(|k| at(a).checked_shl(k.saturating_to())).unwrap_or(U256::MAX),
                WMod(a,b) => at(a).min(at(b).saturating_sub(U256::ONE)),
                WDiv(a,b) => at(a) / literal(b).unwrap_or_default().max(U256::ONE),
                WAdd(a,b) => at(a).saturating_add(at(b)),
                WMul(a,b) => at(a).saturating_mul(at(b)),
                Shr(k,a) => at(a) >> k as usize,
                ShrBy(k,a) => at(a) >> literal(k).unwrap_or_default().saturating_to::<usize>(),
                Eq(..) | Lt(..) | IsZero(_) => U256::ONE,
                Clz(_) => U256::from(256),
                Byte(..) => U256::from(255),
                Ite(t,a,b) if matches!(low.ops[t as usize], Lt(x,y) if (x,y) == (a,b)) => at(a).min(at(b)),
                Ite(_,a,b) => at(a).max(at(b)),
                _ => U256::MAX,
            };
            let upper = limits.get(&(id as u32)).copied().unwrap_or(U256::MAX);
            hi.push(bound.min(low.bound[id]).min(upper));
        }
        // A nonliteral range covering every representable trip count
        // (notably the ABI length check) supplies no frequency estimate.
        // Keep the bound during propagation: a derived count may be tighter.
        u64::try_from(hi[count as usize]).ok().filter(|&n| n < u64::MAX)
    }
}

/// Cost of keeping a word available for this stretch. The emitter has
/// scaled runs by Heat. The frame accounts separately for the maximum
/// memory expansion, which is paid once even in a loop.
pub(super) struct Residency<'a>(pub &'a Options);

impl Residency<'_> {
    pub fn price(&self, bytes: usize, gas: u64) -> u128 {
        let opt = self.0;
        if opt.small { return bytes as u128; }
        (bytes as u128 * u128::from(opt.byte_gas)).saturating_add(u128::from(gas) * u128::from(opt.runs))
    }

    /// A store or load includes the address. A slot already containing
    /// the word costs no store, and DUP needs no address.
    pub fn memory(&self, addr: usize) -> u128 {
        self.price(1 + super::push_bytes(U256::from(addr)).len(), if addr == 0 { 5 } else { 6 })
    }

    /// Cost to make another copy from its operands, including the
    /// instruction tail (also for a relocated code-table read). The
    /// scheduler separately checks whether replay is legal.
    pub fn make(&self, op: &super::Op) -> u128 {
        op.req.iter().fold(self.price(op.tail.len(), op.gas.into()), |total, &v| {
            let input = if v & super::IMM == 0 { self.price(1, 3) } else {
                let k = (v & !super::IMM) as usize;
                match op.places.get(k).copied().flatten() {
                    Some(at) => self.memory(at),
                    None => self.immediate(op.imms[k]),
                }
            };
            total.saturating_add(input)
        })
    }

    /// Extra cost of storing this live word instead of leaving it on the
    /// stack. Its last stack use can consume it without a DUP.
    pub fn spill(&self, addr: usize, reads: u32) -> u128 {
        self.memory(addr).saturating_mul(u128::from(reads) + 1)
            .saturating_sub(self.price(1, 3).saturating_mul(u128::from(reads.saturating_sub(1))))
    }

    pub fn immediate(&self, value: U256) -> u128 {
        let (bytes, gas) = super::push_const(value, (!self.0.objects).then_some(self.0.runs), self.0.small);
        self.price(bytes.len(), gas.into())
    }
}

/// Default for an ordered loop without static or measured counts.
pub const TURNS: u64 = 4;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Objective {
    /// Gas to deploy a byte.
    pub byte_gas: u128,
    /// Over how many calls that is spread.
    pub runs: u128,
    /// The weight of each method by its selector. A method that is not listed
    /// has 1, and so has a way that is no method's.
    pub weights: &'static [(u32, u32)],
    /// What a way that returns, or a turn of a loop, may cost more than in the
    /// layout that gas alone chose. With 0 it may not either cost more than in
    /// any layout that was kept since.
    pub max_regress: u32,
    /// The same for a way that reverts. None is no limit.
    pub reverts: Option<u32>,
    /// Whether to include the repeated work in the price.
    pub price_turns: bool,
    /// Whether bytes are counted as they are once repeated code is shared.
    pub shared: bool,
}

impl Objective {
    /// A byte that no gas of a call is worth: fewer bytes come first, and gas
    /// is between layouts of as many.
    pub const PRICELESS: u128 = 1 << 64;

    /// `opt = "gas"`, with what the manifest says of weights and regress.
    pub fn gas(opt: &Options) -> Self {
        let plain = opt.weights.is_empty() && opt.max_regress == 0;
        Objective {
            byte_gas: opt.byte_gas.into(), runs: opt.runs.into(), weights: opt.weights, max_regress: opt.max_regress,
            reverts: Some(REVERT_ALLOWANCE.max(opt.max_regress)), price_turns: !plain, shared: false,
        }
    }

    /// `opt = "size"`.
    pub fn size(opt: &Options) -> Self {
        Objective { byte_gas: Self::PRICELESS, runs: 1, max_regress: SIZE_GAS, reverts: None, price_turns: false, shared: true, ..Objective::gas(opt) }
    }

    /// The same calls with another price of a byte.
    pub fn at(self, byte_gas: u128) -> Self {
        Objective { byte_gas, ..self }
    }

    pub fn weight(&self, selector: Option<u32>) -> u64 {
        Heat::weight(self.weights, selector)
    }

    /// The price of `bytes` of code over `calls` calls, which together cost
    /// `gas`: the sum of `w_i * gas_i` where `calls` is that of `w_i`.
    pub fn total(&self, bytes: usize, calls: u64, gas: u128) -> u128 {
        let deployed = self.byte_gas.saturating_mul(bytes as u128).saturating_mul(calls.into());
        deployed.saturating_add(self.runs.saturating_mul(gas))
    }

    /// Whether a way that costs `new` may take the place of one that costs
    /// `kept` in the layout before and `first` in the one gas alone chose.
    pub fn allows(&self, new: u32, kept: u32, first: u32, reverts: bool) -> bool {
        let Some(more) = (if reverts { self.reverts } else { Some(self.max_regress) }) else { return true };
        let within = |old: u32| new <= old.saturating_add(more);
        within(first) && (self.max_regress > 0 || within(kept))
    }

    /// Maximum extra bytes a literal turn can buy by dropping its
    /// counter increment, comparison and back edge. Before source linking
    /// the method owning each loop is unknown. Use the coldest method.
    pub fn turn_bytes(&self, weights: &[(u32, u32)]) -> usize {
        let calls = weights.iter().map(|&(_, n)| u64::from(n)).sum::<u64>().max(1);
        let heat = weights.iter().map(|&(id, _)| Heat::weight(weights, Some(id))).min().unwrap_or(1);
        let mut lo = 0;
        let mut hi = crate::pack::CODE_LIMIT as isize;
        while lo < hi {
            let mid = (lo + hi + 1) / 2;
            if self.gain(mid, calls, heat, 20) < 0 { lo = mid; } else { hi = mid - 1; }
        }
        lo as usize
    }

    /// What is gained where `saved` bytes go and `heat` of `calls` calls each
    /// pay `gas` more. Above 0 it is worth it.
    pub fn gain(&self, saved: isize, calls: u64, heat: u64, gas: u32) -> i128 {
        let price = |bytes: usize| i128::try_from(self.total(bytes, calls, 0)).unwrap_or(i128::MAX);
        let paid = i128::try_from(self.total(0, calls, u128::from(heat) * u128::from(gas))).unwrap_or(i128::MAX);
        let bytes = price(saved.unsigned_abs());
        (if saved < 0 { -bytes } else { bytes }).saturating_sub(paid)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn turn_growth_is_bought_by_the_coldest_method() {
        let opt = Options { runs: 1000, byte_gas: 200, ..Options::default() };
        let obj = Objective::gas(&opt);
        assert_eq!(obj.turn_bytes(&[]), 99);
        assert_eq!(obj.turn_bytes(&[(1, 3), (2, 1)]), 24);
        assert_eq!(obj.turn_bytes(&[(1, 1), (2, 0)]), 0);
        assert_eq!(Objective::size(&opt).turn_bytes(&[]), 0);
    }

    fn by(runs: u64, byte_gas: u64) -> Options {
        Options { runs, byte_gas, ..Options::default() }
    }

    #[test]
    fn a_price_is_the_bytes_once_and_the_gas_of_each_call() {
        let plain = Objective::gas(&by(200, 1530));
        // Two calls of 100 and 50 gas, the first three times as often.
        assert_eq!(plain.total(1000, 4, 3 * 100 + 50), 4 * 1000 * 1530 + 200 * 350);
        assert_eq!(plain.total(0, 1, 7), 1400);
    }

    #[test]
    fn a_method_without_a_weight_has_one() {
        let opt = Options { weights: &[(0xa9059cbb, 90), (0x8da5cb5b, 0)], ..by(200, 200) };
        let objective = Objective::gas(&opt);
        let weights = [Some(0xa9059cbb), Some(0x8da5cb5b), Some(1), None].map(|id| objective.weight(id));
        assert_eq!(weights, [90, 0, 1, 1]);
    }

    #[test]
    fn regress_is_counted_from_the_first_layout_and_not_again() {
        let none = Objective::gas(&by(200, 200));
        let some = Objective::gas(&Options { max_regress: 10, ..by(200, 200) });
        let size = Objective::size(&by(200, 200));
        for (objective, new, kept, first, reverts, said) in [
            (none, 100, 100, 100, false, true),
            (none, 101, 101, 100, false, false),
            // What a layout has saved is not given back.
            (none, 100, 99, 100, false, false),
            (none, 116, 100, 100, true, true),
            (none, 117, 116, 100, true, false),
            (some, 110, 90, 100, false, true),
            (some, 111, 110, 100, false, false),
            (some, 117, 100, 100, true, false),
            (size, 135, 100, 100, false, true),
            (size, 136, 135, 100, false, false),
            (size, 900, 100, 100, true, true),
        ] {
            assert_eq!(objective.allows(new, kept, first, reverts), said, "{new} for {kept} and {first} of {objective:?}");
        }
    }

    #[test]
    fn a_byte_for_size_is_worth_more_than_any_gas() {
        let size = Objective::size(&by(1 << 40, 200));
        assert!(size.total(99, 7, u128::from(u32::MAX)) < size.total(100, 7, 0));
        assert!(size.total(100, 7, 5) < size.total(100, 7, 6));
        assert!(size.gain(1, 1, 1 << 40, 33) > 0);
    }

    #[test]
    fn sharing_pays_where_few_calls_pass() {
        // 40 bytes at 1530 gas against 33 gas in each of 200 runs: worth it
        // up to 9 passes.
        let gas = Objective::gas(&by(200, 1530));
        assert!(gas.gain(40, 1, 9, 33) > 0 && gas.gain(40, 1, 10, 33) < 0);
        assert!(gas.at(3060).gain(40, 1, 10, 33) > 0);
        assert!(gas.gain(-1, 1, 0, 33) < 0);
    }

    #[test]
    fn residency_compares_the_same_word_in_a_cold_arm_and_a_hot_loop() {
        let heat = Heat { weights: &[(1, 1), (2, 9)], active: Some(1), frequency: vec![1, 200], ..Default::default() };
        let cold = by(heat.runs(200, 0), 200);
        let hot = by(heat.runs(200, 1), 200);
        let word = U256::from_be_bytes([0x45; 32]);
        assert!(Residency(&cold).memory(32) < Residency(&cold).immediate(word));
        assert!(Residency(&hot).memory(32) > Residency(&hot).immediate(word));
        assert!(Residency(&hot).spill(32, 1) < Residency(&hot).spill(32, 4));
    }
}
