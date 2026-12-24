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

/// What a call that reverts may cost more in a layout that is cheaper.
pub const REVERT_ALLOWANCE: u32 = 16;

/// What a call that returns may cost more for `opt = "size"`, before anything
/// is shared.
pub const SIZE_GAS: u32 = 35;

/// How many turns a loop is taken to have where its turns are priced.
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
    /// How many turns of each loop are in the price. 0 where no turn may cost
    /// more and nothing says which method matters.
    pub turns: u64,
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
            reverts: Some(REVERT_ALLOWANCE.max(opt.max_regress)), turns: if plain { 0 } else { TURNS }, shared: false,
        }
    }

    /// `opt = "size"`.
    pub fn size(opt: &Options) -> Self {
        Objective { byte_gas: Self::PRICELESS, runs: 1, max_regress: SIZE_GAS, reverts: None, turns: 0, shared: true, ..Objective::gas(opt) }
    }

    /// The same calls with another price of a byte.
    pub fn at(self, byte_gas: u128) -> Self {
        Objective { byte_gas, ..self }
    }

    pub fn weight(&self, selector: Option<u32>) -> u64 {
        selector.and_then(|id| self.weights.iter().find(|w| w.0 == id)).map_or(1, |w| w.1.into())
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
}
