//! In what order the table of a stateful entry asks for its methods. A small
//! table keeps that of the source. The build finds a method of a large one by
//! halves of the selectors, and with `[weights]` it asks for the heavy ones
//! first. TxExport.lean puts the entry in this order and the kernel checks
//! that it does the same (`Tx/Asking`), so nothing here is trusted.
//!
//! The choice is by a model of the table alone, since a second build of a
//! large contract would take minutes: a test costs 22 gas wherever it is, and
//! a fork is a test that no method needs.
use tarn::codegen::{Objective, Options};
use std::{cmp::Reverse, fmt};

/// Gas of a test, and of a fork on either side: DUP, PUSH4, EQ or LT, PUSH2 and
/// JUMPI. `evmrun/tests/hybrid.rs` holds the count to what calls pay.
const TEST: u64 = 22;

/// Bytes of a fork in tenths, the mean over 22 tables of 6 to 32 methods.
const FORK: u64 = 95;

/// A leaf of at most so many methods is asked for one after another.
const LEAF: usize = 3;

/// Tables of so few methods stay as the source has them if no method has
/// more weight than another.
const SMALL: usize = 5;

/// From so many methods on, halves whatever a byte costs. The order of a
/// source would let its last methods pay for that of the first.
const LARGE: usize = 14;

/// An order. Methods go by their place in the source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ask {
    /// No method is left.
    Miss,
    First(usize, Box<Ask>),
    /// Selectors below the number, and the others.
    Fork(u32, Box<Ask>, Box<Ask>),
}

/// As TxExport.lean reads it.
impl fmt::Display for Ask {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Ask::Miss => write!(f, "miss"),
            Ask::First(m, rest) => write!(f, "first {m} {rest}"),
            Ask::Fork(pivot, low, high) => write!(f, "fork {pivot} {low} {high}"),
        }
    }
}

/// One method: its place in the source, its selector and its weight.
#[derive(Clone, Copy)]
struct Method {
    place: usize,
    selector: u32,
    weight: u64,
}

/// `rest` after the tests of `methods`.
fn one_by_one(methods: &[Method], rest: Ask) -> Ask {
    methods.iter().rev().fold(rest, |rest, m| Ask::First(m.place, Box::new(rest)))
}

/// Halves down to leaves. A leaf keeps the order that it is given. The pivot
/// is one past the last selector of the low half. Where the next selector is
/// just that number the pivot is a selector too, of the least method of the
/// high half: only what is below the pivot goes to the low one.
fn halves(methods: &[Method]) -> Ask {
    if methods.len() <= LEAF {
        return one_by_one(methods, Ask::Miss);
    }
    let mut sorted: Vec<u32> = methods.iter().map(|m| m.selector).collect();
    sorted.sort_unstable();
    let pivot = sorted[methods.len() / 2 - 1] + 1;
    let (low, high): (Vec<_>, Vec<_>) = methods.iter().partition(|m| m.selector < pivot);
    Ask::Fork(pivot, Box::new(halves(&low)), Box::new(halves(&high)))
}

/// What the model says of an order: its forks and, over one call of each
/// method as often as its weight says, the gas until the method is found.
fn price(ask: &Ask, methods: &[Method], before: u64) -> (u64, u128) {
    match ask {
        Ask::Miss => (0, 0),
        Ask::First(place, rest) => {
            let weight = methods.iter().find(|m| m.place == *place).map_or(0, |m| m.weight);
            let (forks, gas) = price(rest, methods, before + TEST);
            (forks, gas + u128::from(weight) * u128::from(before + TEST))
        }
        Ask::Fork(_, low, high) => {
            let (low, high) = (price(low, methods, before + TEST), price(high, methods, before + TEST));
            (1 + low.0 + high.0, low.1 + high.1)
        }
    }
}

/// The order for the methods with these selectors, or None for that of the
/// source, which stays where no other is cheaper. Two methods with one selector
/// keep it as well: the first is the one that runs.
pub fn order(selectors: &[u32], opt: &Options) -> Option<Ask> {
    let n = selectors.len();
    let twice = (1..n).any(|i| selectors[..i].contains(&selectors[i]));
    if n < 2 || twice || selectors.contains(&u32::MAX) {
        return None;
    }
    let by = Objective::gas(opt);
    let methods: Vec<Method> = selectors.iter().enumerate()
        .map(|(place, &selector)| Method { place, selector, weight: by.weight(Some(selector)) }).collect();
    let mut heavy = methods.clone();
    heavy.sort_by_key(|m| Reverse(m.weight));
    // The first `k` by weight and the others by halves. Equal weights give no
    // reason to ask for one before another.
    let equal = heavy[0].weight == heavy[n - 1].weight;
    if equal && n <= SMALL {
        return None;
    }
    let split = |k: usize| one_by_one(&heavy[..k], halves(&heavy[k..]));
    let halved: Vec<Ask> = (0..if equal { 1 } else { n.saturating_sub(LEAF) }).map(split).collect();
    let source = one_by_one(&methods, Ask::Miss);
    let calls: u64 = methods.iter().map(|m| m.weight).sum();
    // No byte is lost where only the order of the tests changes.
    let total = |ask: &Ask| {
        let (forks, gas) = price(ask, &methods, 0);
        if n >= LARGE {
            return (gas, u128::from(forks));
        }
        if opt.small {
            return (u128::from(forks), gas);
        }
        // In tenths of a byte, and so ten times the gas.
        (by.total((forks * FORK) as usize, calls, 10 * gas), u128::from(forks))
    };
    let candidates = if n >= LARGE { halved } else {
        let sorted = one_by_one(&heavy, Ask::Miss);
        [source.clone(), sorted].into_iter().chain(halved).collect()
    };
    candidates.into_iter().min_by_key(total).filter(|ask| *ask != source)
}

#[cfg(test)]
mod tests {
    use super::*;
    use tarn::codegen::SIZE_GAS;

    fn by(runs: u64, byte_gas: u64) -> Options {
        Options { runs, byte_gas, ..Options::default() }
    }

    /// Selectors in no order.
    fn selectors(n: u32) -> Vec<u32> {
        (1..=n).map(|i| i.wrapping_mul(0x9e37_79b9)).collect()
    }

    /// The methods in the order that a call with `selector` meets their tests.
    fn way(ask: &Ask, selector: u32) -> (usize, Vec<usize>) {
        match ask {
            Ask::Miss => (0, vec![]),
            Ask::First(m, rest) => {
                let (forks, mut met) = way(rest, selector);
                met.insert(0, *m);
                (forks, met)
            }
            Ask::Fork(pivot, low, high) => {
                let (forks, met) = way(if selector < *pivot { low } else { high }, selector);
                (forks + 1, met)
            }
        }
    }

    #[test]
    fn every_method_is_found_on_its_own_way() {
        for n in 2..=40 {
            let selectors = selectors(n);
            let weights: Vec<(u32, u32)> = selectors.iter().enumerate().map(|(i, &s)| (s, [1, 90, 0, 7][i % 4])).collect();
            for opt in [by(200, 1530), by(1_000_000, 200), Options { small: true, ..by(200, 1530) }] {
                for weights in [&[][..], weights.clone().leak()] {
                    let Some(ask) = order(&selectors, &Options { weights, ..opt }) else { continue };
                    for (place, &selector) in selectors.iter().enumerate() {
                        assert!(way(&ask, selector).1.contains(&place), "{n} methods, the {place}th in {ask}");
                    }
                }
            }
        }
    }

    #[test]
    fn a_small_table_of_equal_weights_stays_as_it_is_written() {
        for n in 0..=5 {
            let selectors = selectors(n);
            let weights = selectors.iter().map(|&s| (s, 7)).collect::<Vec<_>>().leak();
            assert_eq!(order(&selectors, &by(1_000_000, 200)), None);
            assert_eq!(order(&selectors, &Options { weights, ..by(1_000_000, 200) }), None);
        }
    }

    #[test]
    fn a_small_table_follows_the_weights() {
        for n in 2..=5 {
            let selectors = selectors(n);
            let last = n as usize - 1;
            let heavy = |place: usize| &*vec![(selectors[place], 50)].leak();
            for opt in [by(1, 1530), by(1_000_000, 200), Options { small: true, ..by(200, 1530) }] {
                let ask = order(&selectors, &Options { weights: heavy(last), ..opt }).unwrap();

                assert!(matches!(ask, Ask::First(m, _) if m == last), "{n} methods: {ask}");
            }
            // The source has it first already, and no byte is worth a fork.
            assert_eq!(order(&selectors, &Options { weights: heavy(0), ..by(200, 1530) }), None);
        }
    }

    #[test]
    fn between_them_the_price_of_a_byte_decides() {
        for n in 6..14 {
            let selectors = selectors(n);

            let [default, often, cheap, size] = [by(200, 1530), by(2000, 1530), by(300, 200), Options { small: true, ..by(2000, 200) }]
                .map(|opt| order(&selectors, &opt).is_some());

            assert_eq!([default, often, cheap, size], [false, true, true, false], "{n} methods");
        }
    }

    #[test]
    fn a_large_table_is_found_by_halves_whatever_a_byte_costs() {
        for n in 14..=60 {
            let selectors = selectors(n);
            let source: u64 = (1..=u64::from(n)).map(|i| i * TEST).sum();
            for opt in [by(1, 1530), Options { small: true, ..by(200, 1530) }] {
                let ask = order(&selectors, &opt).unwrap();
                assert!(matches!(ask, Ask::Fork(..)), "{n} methods: {ask}");
                let gas: u64 = selectors.iter().enumerate().map(|(place, &s)| {
                    let (forks, met) = way(&ask, s);
                    TEST * (forks + 1 + met.iter().position(|&m| m == place).unwrap()) as u64
                }).sum();
                // More than opt = "size" lets a call pay for bytes.
                assert!(source - gas > u64::from(n) * u64::from(SIZE_GAS), "{n} methods");
            }
        }
    }

    #[test]
    fn a_heavy_method_is_asked_for_first() {
        let selectors = selectors(20);
        let weights = vec![(selectors[17], 1000), (selectors[4], 90)].leak();

        let ask = order(&selectors, &Options { weights, ..by(200, 1530) }).unwrap();

        let Ask::First(17, rest) = &ask else { panic!("{ask}") };
        assert!(matches!(&**rest, Ask::First(4, rest) if matches!(**rest, Ask::Fork(..))), "{ask}");
    }

    #[test]
    fn weights_move_a_test_where_no_byte_is_paid_for() {
        let selectors = selectors(8);
        let weights = vec![(selectors[6], 50)].leak();

        let ask = order(&selectors, &Options { weights, small: true, ..by(200, 1530) }).unwrap();

        assert_eq!(ask.to_string(), "first 6 first 0 first 1 first 2 first 3 first 4 first 5 first 7 miss");
    }

    #[test]
    fn a_selector_that_two_methods_have_keeps_the_source() {
        let mut selectors = selectors(20);
        selectors[19] = selectors[3];
        assert_eq!(order(&selectors, &by(2000, 200)), None);
    }

    #[test]
    fn a_pivot_may_be_the_least_selector_of_the_high_half() {
        assert_eq!(order(&[4, 3, 2, 1, 6, 5], &by(2000, 200)).unwrap().to_string(),
            "fork 4 first 1 first 2 first 3 miss first 0 first 4 first 5 miss");
    }
}
