//! Poseidon2 over BN254 Fr, t = 4, d = 5, 8 full and 56 partial rounds.
//! The operation order follows baseline/src/hash/Poseidon2T4.sol.

use crate::consts::{DIAG, RC_FULL_FIRST, RC_FULL_LAST, RC_PARTIAL};
use adder::field::{hex, Scalar};
use ruint::aliases::U256;

fn external<S: Scalar>(a: [S; 4]) -> [S; 4] {
    let t0 = a[0] + a[1];
    let t1 = a[2] + a[3];
    let t2 = (a[1] + a[1]) + t1;
    let t3 = (a[3] + a[3]) + t0;
    let t4 = ((t1 + t1) + (t1 + t1)) + t3;
    let t5 = ((t0 + t0) + (t0 + t0)) + t2;
    [t3 + t5, t5, t2 + t4, t4]
}

fn sbox<S: Scalar>(x: S) -> S {
    let x2 = x * x;
    (x2 * x2) * x
}

fn full_rounds<S: Scalar>(mut s: [S; 4], constants: &[&str; 16]) -> [S; 4] {
    for round in constants.chunks(4) {
        for lane in 0..4 {
            s[lane] = sbox(s[lane] + S::constant(hex(round[lane])));
        }
        s = external(s);
    }
    s
}

pub fn permute<S: Scalar>(s: [S; 4]) -> [S; 4] {
    let mut s = full_rounds(external(s), &RC_FULL_FIRST);
    let diag = DIAG.map(|d| S::constant(hex(d)));
    for constant in RC_PARTIAL {
        let x = sbox(s[0] + S::constant(hex(constant)));
        let sum = (x + s[1]) + (s[2] + s[3]);
        s = [x * diag[0] + sum, s[1] * diag[1] + sum, s[2] * diag[2] + sum, s[3] * diag[3] + sum];
    }
    full_rounds(s, &RC_FULL_LAST)
}

/// Fixed-length sponge for two inputs: the arity sits in the capacity lane.
pub fn hash2<S: Scalar>(a0: S, a1: S) -> S {
    let zero = S::constant(U256::ZERO);
    let capacity = S::constant(U256::from(2u64) << 64);
    permute([zero + a0, zero + a1, zero, capacity])[0]
}
