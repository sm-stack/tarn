//! The round constants and the matrix of a Poseidon library, read out of its
//! Solidity source, and `Consts.lean` written from them.
//!
//! The library writes each round as "add the constants, raise to the fifth
//! power, multiply by the matrix", with the next round's constants added
//! where the matrix is applied. Its first round is worked out ahead for lane
//! 0, whose state is zero: the source holds `M[0][i] * c^5` for the constant
//! `c` of that lane, and not `c`. Fifth powers are a permutation of this
//! field, so `c` is recovered, and the three or four values the source holds
//! must give the same one.

use adder::field::P;
use ruint::aliases::U256;

/// Words, numbers and single punctuation marks, with comments left out.
fn tokens(source: &str) -> Vec<&str> {
    let mut out = Vec::new();
    for line in source.lines() {
        let line = line.split("//").next().unwrap_or("");
        let mut start = None;
        for (at, c) in line.char_indices() {
            let word = c.is_ascii_alphanumeric() || c == '_';
            if !word {
                if let Some(from) = start.take() {
                    out.push(&line[from..at]);
                }
                if !c.is_whitespace() {
                    out.push(&line[at..at + c.len_utf8()]);
                }
            } else if start.is_none() {
                start = Some(at);
            }
        }
        if let Some(from) = start {
            out.push(&line[from..]);
        }
    }
    out
}

fn number(token: &str) -> Option<U256> {
    match token.strip_prefix("0x") {
        Some(hex) => U256::from_str_radix(hex, 16).ok(),
        None => U256::from_str_radix(token, 10).ok(),
    }
}

/// The numbers at the `#` of `pattern`, for each place the tokens match it.
/// A `_` matches any token, and a `#` a number of twenty digits or more.
fn found(tokens: &[&str], pattern: &str) -> Vec<Vec<U256>> {
    let pattern: Vec<&str> = pattern.split_whitespace().collect();
    let mut out = Vec::new();
    for window in tokens.windows(pattern.len()) {
        let mut numbers = Vec::new();
        let fits = window.iter().zip(&pattern).all(|(token, want)| match *want {
            "_" => true,
            "#" => token.len() >= 20 && number(token).map(|n| numbers.push(n)).is_some(),
            want => *token == want,
        });
        if fits {
            out.push(numbers);
        }
    }
    out
}

/// The entries `M<j><i>` of the source: row `j` is what lane `j` gives to
/// each lane.
fn matrix(tokens: &[&str], t: usize) -> Vec<Vec<U256>> {
    let mut m = vec![vec![None; t]; t];
    for (at, token) in tokens.iter().enumerate() {
        let digits: Vec<usize> = token.strip_prefix('M').map(|d| d.chars().filter_map(|c| c.to_digit(10).map(|d| d as usize)).collect()).unwrap_or_default();
        if token.len() == 3 && digits.len() == 2 && (tokens[at + 1] == "=" || tokens[at + 2] == "=") {
            let value = if tokens[at + 1] == "=" { tokens[at + 2] } else { tokens[at + 3] };
            m[digits[0]][digits[1]] = Some(number(value).expect("a matrix entry"));
        }
    }
    m.into_iter().map(|row| row.into_iter().map(|entry| entry.expect("every matrix entry")).collect()).collect()
}

/// The constant of lane 0 in the first round, from `M[0][i] * c^5` for each `i`.
fn first_constant(folded: &[U256], m: &[Vec<U256>]) -> U256 {
    let fifths: Vec<U256> = folded.iter().zip(&m[0]).map(|(&f, &entry)| f.mul_mod(entry.inv_mod(P).expect("an entry is not zero"), P)).collect();
    assert!(fifths.iter().all(|&f| f == fifths[0]), "the first round's values disagree");
    let fifth_root = U256::from(5).inv_mod(P - U256::from(1)).expect("5 is prime to p - 1");
    fifths[0].pow_mod(fifth_root, P)
}

/// One library's constants: a row of `t` for each round, and the matrix.
pub struct Parameters {
    pub t: usize,
    pub partial: usize,
    pub rounds: Vec<Vec<U256>>,
    pub matrix: Vec<Vec<U256>>,
}

fn flat(found: Vec<Vec<U256>>) -> Vec<U256> {
    found.into_iter().flatten().collect()
}

fn parameters(t: usize, partial: usize, m: Vec<Vec<U256>>, folded: Vec<U256>, constants: Vec<U256>) -> Parameters {
    assert_eq!(folded.len(), t, "the first round's values");
    let mut all = vec![first_constant(&folded, &m)];
    all.extend(constants);
    assert_eq!(all.len(), t * (8 + partial), "round constants");
    assert!(all.iter().chain(m.iter().flatten()).all(|&c| c < P), "a constant is not reduced");
    Parameters { t, partial, rounds: all.chunks(t).map(<[U256]>::to_vec).collect(), matrix: m }
}

/// `PoseidonT3.sol`: every round is written out.
pub fn t3(solidity: &str) -> Parameters {
    let tokens = tokens(solidity);
    let mut constants = flat(found(&tokens, "add ( mod ( mload ( _ ) , F ) , # )"));
    constants.extend(flat(found(&tokens, "add ( # , add ( add (")));
    parameters(3, 57, matrix(&tokens, 3), flat(found(&tokens, "add ( add ( # , mulmod ( state1")), constants)
}

/// `PoseidonT4.sol`: the first and the last round are written out, the rest
/// are calls of a function for each kind of round.
pub fn t4(solidity: &str) -> Parameters {
    let tokens = tokens(solidity);
    let mut constants = flat(found(&tokens, "add ( mod ( mload ( _ ) , F ) , # )"));
    // Calls of either kind, in the order of the source.
    for (at, token) in tokens.iter().enumerate() {
        if *token == "fRound" || *token == "pRound" {
            constants.extend(flat(found(&tokens[at + 1..at + 10], "( # , # , # , # )")));
        }
    }
    constants.extend(flat(found(&tokens, "add ( mload ( _ ) , # )")));
    parameters(4, 56, matrix(&tokens, 4), flat(found(&tokens, "mod ( add ( add ( add ( # , mulmod ( state1")), constants)
}

fn lean(name: &str, p: &Parameters) -> String {
    let row = |row: &[U256]| format!("({})", row.iter().map(|c| format!("0x{c:064x}")).collect::<Vec<_>>().join(",\n   "));
    let lanes = vec!["Nat"; p.t].join(" × ");
    let list = |what: &str, part: &str, rows: &[Vec<U256>]| {
        let rows: Vec<String> = rows.iter().map(|r| format!("  {}", row(r))).collect();
        format!("/-- The constants of T{}'s {what}, a row a round. -/\ndef {name}{part} : List ({lanes}) := [\n{}]\n\n", p.t, rows.join(",\n"))
    };
    let mut out = list("first four rounds", "FullFirst", &p.rounds[..4]);
    out += &list("partial rounds", "Partial", &p.rounds[4..4 + p.partial]);
    out += &list("last four rounds", "FullLast", &p.rounds[4 + p.partial..]);
    let rows: Vec<String> = p.matrix.iter().map(|r| format!("  {}", row(r))).collect();
    let rows_type = vec![format!("({lanes})"); p.t].join(" × ");
    out += &format!("/-- T{}'s matrix: row `j` is what lane `j` gives to each lane. -/\ndef {name}Matrix : {rows_type} :=\n ({})\n\n", p.t, rows.join(",\n").trim_start());
    out
}

/// `Consts.lean`, for the Lean sources.
pub fn lean_consts(t3_solidity: &str, t4_solidity: &str) -> String {
    let mut out = String::from("/- Generated by `poseidon-rs consts` from baseline/src/PoseidonT3.sol and PoseidonT4.sol. Do not edit. -/\n\n");
    out += "namespace Poseidon\n\n";
    out += &lean("t3", &t3(t3_solidity));
    out += &lean("t4", &t4(t4_solidity));
    out += "end Poseidon\n";
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_first_constant_is_recovered_from_what_the_library_folded() {
        // Arrange: a matrix row and a constant, folded as the library does.
        let row = vec![U256::from(7), U256::from(11), U256::from(13)];
        let constant = U256::from(123456789u64);
        let fifth = constant.pow_mod(U256::from(5), P);
        let folded: Vec<U256> = row.iter().map(|&entry| entry.mul_mod(fifth, P)).collect();

        // Act
        let recovered = first_constant(&folded, &[row]);

        // Assert
        assert_eq!(recovered, constant);
    }

    #[test]
    fn a_pattern_finds_its_numbers_and_skips_comments() {
        // Arrange
        let source = "let a := add(0x00000000000000000001, add(add(x, y), z)) // add(0x00000000000000000002, add(add(\n";

        // Act
        let numbers = found(&tokens(source), "add ( # , add ( add (");

        // Assert
        assert_eq!(numbers, vec![vec![U256::from(1)]]);
    }
}
