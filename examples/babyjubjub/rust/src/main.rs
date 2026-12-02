//! Test inputs for this example's kernels: points a random word never hits.
//!
//!   babyjubjub-rs points <count> [valid] [require]
//!                                   one input a line for `evmrun diff`: x and
//!                                   y as hex, then what the call must do
//!
//! The kinds, in turn: a point of the curve (a usable key), one of the curve's
//! eight low-order points, a point just off the curve, and a key with one
//! coordinate raised by p. With `valid`, usable keys only. What the call must
//! do is return 1 or 0, or with `require`, return nothing or revert. The
//! answer comes from affine arithmetic here, not from the projective doubling
//! the kernel and the Solidity share. Nothing here is compiled or proved.

use adder::field::P;
use ruint::aliases::U256;
use ruint::uint;

/// The curve's d, with a = -1.
const D: U256 = uint!(12181644023421730124874158521699555681764249180949974110617291017600649128846_U256);

/// Order of the prime subgroup: the curve has eight times as many points.
const ORDER: U256 = uint!(2736030358979909402780800718157159386076813972158567259200215660948447373041_U256);

const ONE: U256 = uint!(1_U256);

type Point = (U256, U256);

const IDENTITY: Point = (U256::ZERO, ONE);

fn add(a: U256, b: U256) -> U256 {
    a.add_mod(b, P)
}

fn mul(a: U256, b: U256) -> U256 {
    a.mul_mod(b, P)
}

fn neg(a: U256) -> U256 {
    (P - a % P) % P
}

fn inverse(a: U256) -> U256 {
    a.pow_mod(P - U256::from(2), P)
}

/// A square root by Tonelli and Shanks, if there is one.
fn sqrt(a: U256) -> Option<U256> {
    let half = (P - ONE) >> 1;
    if a.is_zero() {
        return Some(a);
    }
    if a.pow_mod(half, P) != ONE {
        return None;
    }
    let twos = (P - ONE).trailing_zeros();
    let odd = (P - ONE) >> twos;
    let non_residue = (2u64..).map(U256::from).find(|z| z.pow_mod(half, P) != ONE).expect("a non-residue");
    let (mut m, mut c) = (twos, non_residue.pow_mod(odd, P));
    let (mut t, mut root) = (a.pow_mod(odd, P), a.pow_mod((odd + ONE) >> 1, P));
    while t != ONE {
        let mut i = 0;
        let mut power = t;
        while power != ONE {
            power = mul(power, power);
            i += 1;
        }
        let b = c.pow_mod(ONE << (m - i - 1), P);
        m = i;
        c = mul(b, b);
        t = mul(t, c);
        root = mul(root, b);
    }
    Some(root)
}

fn on_curve((x, y): Point) -> bool {
    let (x2, y2) = (mul(x, x), mul(y, y));
    add(neg(x2), y2) == add(ONE, mul(D, mul(x2, y2)))
}

/// The affine addition law, which has no exceptional cases on this curve.
fn plus((x1, y1): Point, (x2, y2): Point) -> Point {
    let cross = mul(D, mul(mul(x1, x2), mul(y1, y2)));
    let x = mul(add(mul(x1, y2), mul(y1, x2)), inverse(add(ONE, cross)));
    let y = mul(add(mul(y1, y2), mul(x1, x2)), inverse(add(ONE, neg(cross))));
    (x, y)
}

fn times(scalar: U256, point: Point) -> Point {
    let mut out = IDENTITY;
    for bit in (0..scalar.bit_len()).rev() {
        out = plus(out, out);
        if scalar.bit(bit) {
            out = plus(out, point);
        }
    }
    out
}

/// What `isValidPublicKey` must answer.
fn valid((x, y): Point) -> bool {
    x < P && y < P && on_curve((x, y)) && times(U256::from(8), (x, y)) != IDENTITY
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn element(&mut self) -> U256 {
        U256::from_limbs([self.next(), self.next(), self.next(), self.next()]) % P
    }

    /// A point of the curve: x² = (y² - 1) / (d·y² + 1) for a random y.
    fn point(&mut self) -> Point {
        loop {
            let y = self.element();
            let y2 = mul(y, y);
            let square = mul(add(y2, neg(ONE)), inverse(add(mul(D, y2), ONE)));
            if let Some(x) = sqrt(square) {
                let x = if self.next() & 1 == 0 { x } else { neg(x) };
                assert!(on_curve((x, y)));
                return (x, y);
            }
        }
    }
}

fn points(count: usize, only_valid: bool, require: bool) {
    let mut rng = Rng(0x2545f4914f6cdd1d);
    let mut written = 0;
    let mut round = 0;
    while written < count {
        let key = rng.point();
        let point = match if only_valid { 0 } else { round % 5 } {
            0 => key,
            1 => {
                let low = times(ORDER, key);
                assert!(on_curve(low) && times(U256::from(8), low) == IDENTITY);
                low
            }
            2 => (key.0, add(key.1, ONE)),
            3 => (key.0 + P, key.1),
            _ => (key.0, key.1 + P),
        };
        round += 1;
        if only_valid && !valid(point) {
            continue;
        }
        let expected = match (require, valid(point)) {
            (false, answer) => format!("{:064x}", answer as u8),
            (true, true) => "0x".to_string(),
            (true, false) => "revert".to_string(),
        };
        println!("{:064x}{:064x} {expected}", point.0, point.1);
        written += 1;
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("points") => {
            let count = args[2].parse().expect("count");
            let flag = |name: &str| args[3..].iter().any(|arg| arg == name);
            points(count, flag("valid"), flag("require"));
        }
        _ => eprintln!("usage: babyjubjub-rs points <count> [valid] [require]"),
    }
}
