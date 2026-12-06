//! A Poseidon hash with its partial rounds written another way, as a graph:
//! a second graph of the same function, for the optimizer to lay out where
//! it can show the code computes the Lean source. Nothing rests on what
//! this writes: a graph that is not the hash is refused there.
//!
//! A partial round raises lane 0 alone to the fifth power, and the other
//! lanes go through the matrix as they are: `t * t` products with a
//! constant a round. Here those lanes are kept as `y`, with the state the
//! source has being `x[0] = y[0] + o[0]` and `x[1..] = B * y[1..] + o[1..]`
//! for a matrix `B` and numbers `o` that change with the round and are
//! worked out here. A round is then `u = (y[0] + c)^5`, `y[0] = n0 * u +
//! n[1..] . y[1..]` and `y[j] = w[j] * u + y[j]`: `2 * t - 1` products with
//! a constant. After the last partial round `B` is applied once, and `o`
//! goes into the constants of the round that follows.

use crate::generate::Parameters;
use adder::field::P;
use adder::graph::FGraph;
use ruint::aliases::U256;

type Matrix = Vec<Vec<U256>>;

fn dot(row: &[U256], column: impl Iterator<Item = U256>) -> U256 {
    row.iter().zip(column).fold(U256::ZERO, |sum, (&a, b)| sum.add_mod(a.mul_mod(b, P), P))
}

/// The inverse of a square matrix modulo P, by elimination.
fn inverse(matrix: &Matrix) -> Matrix {
    let n = matrix.len();
    let one = |i: usize, j: usize| U256::from((i == j) as u64);
    let mut rows: Matrix = (0..n).map(|i| matrix[i].iter().copied().chain((0..n).map(|j| one(i, j))).collect()).collect();
    for at in 0..n {
        let pivot = (at..n).find(|&i| !rows[i][at].is_zero()).expect("the matrix of the lanes that are not raised has no inverse");
        rows.swap(at, pivot);
        let scale = rows[at][at].inv_mod(P).expect("P is prime");
        rows[at].iter_mut().for_each(|x| *x = x.mul_mod(scale, P));
        for i in (0..n).filter(|&i| i != at) {
            let times = rows[i][at];
            let from = rows[at].clone();
            rows[i].iter_mut().zip(&from).for_each(|(x, &y)| *x = x.add_mod(P - times.mul_mod(y, P), P));
        }
    }
    rows.into_iter().map(|row| row[n..].to_vec()).collect()
}

fn fifth(g: &mut FGraph, x: u32) -> u32 {
    let x2 = g.mul(x, x);
    let x4 = g.mul(x2, x2);
    g.mul(x4, x)
}

/// The sum of each word times its number, the first two first.
fn weighed(g: &mut FGraph, words: &[u32], numbers: impl Iterator<Item = U256>) -> u32 {
    let mut sum = None;
    for (&word, number) in words.iter().zip(numbers) {
        let number = g.constant(number);
        let product = g.mul(word, number);
        sum = Some(sum.map_or(product, |sum| g.add(sum, product)));
    }
    sum.expect("a word")
}

/// A full round as the source writes it, with these constants.
fn full(g: &mut FGraph, state: &[u32], constants: &[U256], m: &Matrix) -> Vec<u32> {
    let raised: Vec<u32> = state
        .iter()
        .zip(constants)
        .map(|(&lane, &constant)| {
            let constant = g.constant(constant);
            let sum = g.add(lane, constant);
            fifth(g, sum)
        })
        .collect();
    m.iter().map(|row| weighed(g, &raised, row.iter().copied())).collect()
}

/// The graph text of the hash of `p.t - 1` calldata words.
pub fn graph(p: &Parameters) -> String {
    let t = p.t;
    // m[i][j] is what lane j gives to lane i.
    let m: Matrix = (0..t).map(|i| (0..t).map(|j| p.matrix[j][i]).collect()).collect();
    let mut g = FGraph::over(P);
    let mut state = vec![g.constant(U256::ZERO)];
    state.extend((0..t as u32 - 1).map(|i| g.input(4 + 32 * i)));
    let (first, rest) = p.rounds.split_at(4);
    let (partial, last) = rest.split_at(p.partial);
    for constants in first {
        state = full(&mut g, &state, constants, &m);
    }
    // x[0] = y[0] + o[0] and x[1..] = b * y[1..] + o[1..]: at first x = y.
    let mut b: Matrix = (0..t - 1).map(|i| (0..t - 1).map(|j| U256::from((i == j) as u64)).collect()).collect();
    let mut o = vec![U256::ZERO; t];
    for constants in partial {
        let c = g.constant(o[0].add_mod(constants[0], P));
        let lane = g.add(state[0], c);
        let u = fifth(&mut g, lane);
        // What the lanes that are not raised carry beside b * y.
        let d: Vec<U256> = (1..t).map(|j| o[j].add_mod(constants[j], P)).collect();
        o = (0..t).map(|i| dot(&m[i][1..], d.iter().copied())).collect();
        // n = m * diag(1, b): its column 0 is m's.
        let n: Matrix = (0..t).map(|i| std::iter::once(m[i][0]).chain((0..t - 1).map(|j| dot(&m[i][1..], b.iter().map(|row| row[j])))).collect()).collect();
        b = (1..t).map(|i| n[i][1..].to_vec()).collect();
        let back = inverse(&b);
        let w: Vec<U256> = back.iter().map(|row| dot(row, (1..t).map(|i| n[i][0]))).collect();
        let mut words = vec![u];
        words.extend(&state[1..]);
        let mut next = vec![weighed(&mut g, &words, n[0].iter().copied())];
        for j in 1..t {
            let number = g.constant(w[j - 1]);
            let product = g.mul(u, number);
            next.push(g.add(product, state[j]));
        }
        state = next;
    }
    // The state the source has, less o, which the next round's constants take.
    let mut back = vec![state[0]];
    back.extend(b.iter().map(|row| weighed(&mut g, &state[1..], row.iter().copied())));
    state = back;
    for (round, constants) in last.iter().enumerate() {
        let constants: Vec<U256> = constants.iter().zip(&o).map(|(&constant, &o)| if round == 0 { constant.add_mod(o, P) } else { constant }).collect();
        state = full(&mut g, &state, &constants, &m);
    }
    g.to_text(&[state[0]])
}

#[cfg(test)]
mod tests {
    use super::*;
    use adder::graph::parse;

    /// The hash as the source computes it, on numbers.
    fn hash(p: &Parameters, inputs: &[U256]) -> U256 {
        let fifth = |x: U256| x.mul_mod(x, P).mul_mod(x.mul_mod(x, P), P).mul_mod(x, P);
        let mut state = vec![U256::ZERO];
        state.extend(inputs);
        for (round, constants) in p.rounds.iter().enumerate() {
            let whole = round < 4 || round >= 4 + p.partial;
            let raised: Vec<U256> = (0..p.t).map(|j| state[j].add_mod(constants[j], P)).enumerate().map(|(j, x)| if whole || j == 0 { fifth(x) } else { x }).collect();
            state = (0..p.t).map(|i| dot(&raised, (0..p.t).map(|j| p.matrix[j][i]))).collect();
        }
        state[0]
    }

    /// Parameters of the shape of a library's, their numbers made up: each
    /// the square of the one before and a number, so that no row of the
    /// matrix is a sum of others.
    fn made_up(t: usize, partial: usize) -> Parameters {
        let mut seed = U256::from(7);
        let mut next = || {
            seed = seed.mul_mod(seed, P).add_mod(U256::from(12345), P);
            seed
        };
        Parameters { t, partial, rounds: (0..8 + partial).map(|_| (0..t).map(|_| next()).collect()).collect(), matrix: (0..t).map(|_| (0..t).map(|_| next()).collect()).collect() }
    }

    #[test]
    fn the_rounds_written_another_way_compute_the_hash() {
        for t in [3, 4] {
            // Arrange
            let p = made_up(t, 5);
            let inputs: Vec<U256> = (0..t as u64 - 1).map(|i| U256::from(1000 + i)).collect();
            let mut calldata = vec![0u8; 4];
            inputs.iter().for_each(|x| calldata.extend(x.to_be_bytes::<32>()));

            // Act
            let parsed = parse(&graph(&p));
            let values = parsed.graph.eval(&calldata);

            // Assert
            assert_eq!(values[parsed.outputs[0] as usize], hash(&p, &inputs));
        }
    }

    #[test]
    fn a_matrix_times_its_inverse_is_one() {
        // Arrange
        let matrix: Matrix = vec![vec![U256::from(2), U256::from(3)], vec![U256::from(5), U256::from(11)]];

        // Act
        let back = inverse(&matrix);

        // Assert
        for i in 0..2 {
            for j in 0..2 {
                assert_eq!(dot(&matrix[i], back.iter().map(|row| row[j])), U256::from((i == j) as u64));
            }
        }
    }
}
