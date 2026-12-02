//! The value interface a kernel is written against, and its native instance.

use ruint::aliases::U256;
use std::ops::{Add, Mul};

/// BN254 scalar field modulus.
pub const P: U256 = U256::from_limbs([
    0x43e1f593f0000001,
    0x2833e84879b97091,
    0xb85045b68181585d,
    0x30644e72e131a029,
]);

pub fn hex(s: &str) -> U256 {
    U256::from_str_radix(s, 16).expect("hex literal")
}

/// All a kernel may do with a value: no comparison, so no value-dependent control flow.
pub trait Scalar: Copy + Add<Output = Self> + Mul<Output = Self> {
    fn constant(value: U256) -> Self;
}

/// Native field element, for running the same kernel source off-chain.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Fr(pub U256);

impl Add for Fr {
    type Output = Fr;
    fn add(self, rhs: Fr) -> Fr {
        Fr(self.0.add_mod(rhs.0, P))
    }
}

impl Mul for Fr {
    type Output = Fr;
    fn mul(self, rhs: Fr) -> Fr {
        Fr(self.0.mul_mod(rhs.0, P))
    }
}

impl Scalar for Fr {
    fn constant(value: U256) -> Fr {
        Fr(value % P)
    }
}
