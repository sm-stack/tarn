//! Independent scalar Falcon reference and Osaka differential tests.
//! Consume the public fields only of the pinned ZKNOX signed-message file.
use evmrun::{from_hex, keccak, load_code, to_hex, World};
use std::{array, fs};

const N: usize = 512;
const Q: i64 = 12289;
const BETA: i64 = 34034726;
type Poly = [i64; N];

fn power(mut x: i64, mut e: usize) -> i64 {
    let mut r = 1;
    while e != 0 {
        if e & 1 != 0 {
            r = r * x % Q;
        }
        x = x * x % Q;
        e >>= 1;
    }
    r
}
fn rev(i: usize) -> usize {
    i.reverse_bits() >> (usize::BITS - 9)
}

// One radix-2 stage at a time, with explicit inverse roots.
fn transform(mut a: Poly, inverse: bool) -> Poly {
    let psi = if inverse {
        power(49, Q as usize - 2)
    } else {
        49
    };
    for s in 0..9 {
        let m = 1 << if inverse { 8 - s } else { s };
        let d = N / (2 * m);
        for (g, block) in a.chunks_exact_mut(2 * d).enumerate() {
            let z = power(psi, rev(m + g));
            for i in 0..d {
                let (u, v) = (block[i], block[i + d]);
                let (x, y) = if inverse {
                    (u + v, (u - v) * z)
                } else {
                    (u + v * z, u - v * z)
                };
                block[i] = x.rem_euclid(Q);
                block[i + d] = y.rem_euclid(Q);
            }
        }
    }
    if inverse {
        a = a.map(|x| x * 12265 % Q);
    }
    a
}

fn check_transform() {
    assert_eq!(power(49, 512), Q - 1);
    assert_eq!(power(49, 1024), 1);
    assert_eq!(512 * 12265 % Q, 1);
    for k in 0..N {
        let mut e = [0; N];
        e[k] = 1;
        let y = transform(e, false);
        assert_eq!(y, array::from_fn(|i| power(49, (2 * rev(i) + 1) * k)));
        assert_eq!(transform(y, true), e);
    }
    println!("512 basis evaluations and inverse transforms passed");
}

fn challenge(input: &[u8]) -> Poly {
    let seed = keccak(input);
    let mut c = [0; N];
    let mut i = 0;
    for counter in 0u64..64 {
        let block = keccak(&[seed.as_slice(), &counter.to_be_bytes()].concat());
        for pair in block.chunks_exact(2) {
            let x = u16::from_be_bytes(pair.try_into().unwrap()) as i64;
            if x < 5 * Q {
                c[i] = x % Q;
                i += 1;
                if i == N {
                    return c;
                }
            }
        }
    }
    panic!("sampler exhausted");
}

fn bits(bytes: &[u8]) -> impl Iterator<Item = i64> + '_ {
    bytes
        .iter()
        .flat_map(|x| (0..8).rev().map(move |j| ((x >> j) & 1) as i64))
}

fn read(it: &mut impl Iterator<Item = i64>, n: usize) -> Option<i64> {
    (0..n).try_fold(0, |x, _| Some(2 * x + it.next()?))
}

fn decompress(bytes: &[u8]) -> Option<Poly> {
    let mut it = bits(bytes);
    let mut s = [0; N];
    for x in &mut s {
        let sign = it.next()?;
        let mut v = read(&mut it, 7)?;
        while it.next()? == 0 {
            v += 128;
            if v > 2047 {
                return None;
            }
        }
        if v == 0 && sign == 1 {
            return None;
        }
        *x = if sign == 1 { -v } else { v };
    }
    let pad: Vec<_> = it.collect();
    (pad.len() < 8 && pad.iter().all(|&x| x == 0)).then_some(s)
}

fn compress(s: Poly) -> Vec<u8> {
    let mut out = vec![];
    let mut bit = 0;
    for x in s {
        assert!(x.abs() <= 2047);
        let byte = (if x < 0 { 128 } else { 0 }) | (x.unsigned_abs() as u8 & 127);
        for b in bits(&[byte])
            .chain(std::iter::repeat_n(0, x.unsigned_abs() as usize / 128))
            .chain([1])
        {
            if bit % 8 == 0 {
                out.push(0);
            }
            out[bit / 8] |= (b as u8) << (7 - bit % 8);
            bit += 1;
        }
    }
    out
}

fn wire(input: &[u8], key: Poly, s: &[u8]) -> Vec<u8> {
    let mut cd = ((input.len() - 40) as u32).to_be_bytes().to_vec();
    for h in key {
        cd.extend((h as u16).to_be_bytes());
    }
    cd.extend(input);
    cd.extend(s);
    cd
}

// Compute s1 by schoolbook multiplication with X^512 = -1.
fn norm(cd: &[u8]) -> Option<i64> {
    let n = u32::from_be_bytes(cd.get(..4)?.try_into().ok()?) as usize;
    if n > 65535 {
        return None;
    }
    let input = cd.get(1028..1068 + n)?;
    let s = decompress(cd.get(1068 + n..)?)?;
    let key = array::from_fn(|i| u16::from_be_bytes([cd[4 + 2 * i], cd[5 + 2 * i]]) as i64);
    if key.iter().any(|&x| x >= Q) {
        return None;
    }
    let h = transform(key, true);
    let mut c = challenge(input);
    for (i, v) in s.iter().enumerate() {
        for (j, w) in h.iter().enumerate() {
            if i + j < N {
                c[i + j] -= v * w;
            } else {
                c[i + j - N] += v * w;
            }
        }
    }
    Some(
        c.into_iter()
            .map(|x| (x + Q / 2).rem_euclid(Q) - Q / 2)
            .chain(s)
            .map(|x| x * x)
            .sum(),
    )
}

fn kats(path: &str) -> Vec<Vec<u8>> {
    let text = fs::read_to_string(path).unwrap();
    let mut cases = vec![];
    for row in text.split("count = ").skip(1) {
        let field = |name: &str| from_hex(row.lines().find_map(|s| s.strip_prefix(name)).unwrap());
        let pk = field("pk = ");
        let msg = field("msg = ");
        let sm = field("sm = ");
        assert_eq!((pk[0], pk.len()), (9, 897));
        let mut it = bits(&pk[1..]);
        let h = array::from_fn(|_| read(&mut it, 14).unwrap());
        assert!(h.iter().all(|&x| x < Q));
        let end = 42 + msg.len();
        assert_eq!(sm.len() - end, u16::from_be_bytes([sm[0], sm[1]]) as usize);
        assert_eq!(msg, &sm[42..end]);
        assert_eq!(sm[end], 0x29);
        let body = &sm[end + 1..];
        let s = decompress(body).unwrap();
        assert_eq!(compress(s), body);
        let key = transform(h, false);
        assert_eq!(transform(key, true), h);
        let cd = wire(&sm[2..end], key, body);
        assert!(norm(&cd).unwrap() <= BETA, "KAT {}", cases.len());
        cases.push(cd);
    }
    assert_eq!(cases.len(), 100);
    cases
}

// Construct a key for chosen small s1,s2. These are equation tests only.
fn synthetic(input: &[u8], s1: Poly, s2: Poly) -> Option<Vec<u8>> {
    let c = challenge(input);
    let diff = transform(array::from_fn(|i| c[i] - s1[i]), false);
    let den = transform(s2, false);
    if den.contains(&0) {
        return None;
    }
    let key = array::from_fn(|i| diff[i] * power(den[i], Q as usize - 2) % Q);
    Some(wire(input, key, &compress(s2)))
}
fn boundary(mut target: i64) -> Vec<u8> {
    let mut s2 = [0; N];
    s2[0] = 1;
    target -= 1;
    let mut s1 = [0; N];
    for x in &mut s1 {
        *x = target.isqrt();
        target -= *x * *x;
    }
    assert_eq!(target, 0);
    synthetic(&[42; 72], s1, s2).unwrap()
}

fn check(world: &World, cd: &[u8], expected: bool) -> u64 {
    let result = world.call(cd);
    if result.reverted {
        assert!(!expected && result.output.is_empty());
    } else {
        assert_eq!(result.error, None);
        let mut output = [0; 32];
        output[31] = expected as u8;
        assert_eq!(result.output, output);
    }
    result.gas
}

fn measure(name: &str, data: &[u8], gas: u64) {
    let calldata: u64 = data.iter().map(|x| if *x == 0 { 4 } else { 16 }).sum();
    fs::write(format!(".adder/{name}.gas"), gas.to_string()).unwrap();
    println!(
        "{name} bytes={} execution={gas} calldata={calldata} tx={}",
        data.len(),
        21000 + gas + calldata
    );
}

fn main() {
    check_transform();
    let cases = kats(&std::env::args().nth(1).expect("KAT file"));
    let code = load_code(".adder/out/falcon512.hex");
    let init = load_code(".adder/out/falcon512.creation.hex");
    assert!(code.len() <= 24576);
    let mut world = World::new(&code);
    let deployed = world.create(&[0; 32], &init).unwrap();
    assert_eq!(deployed.code, code);
    measure("CREATE2", &[&[0; 32][..], &init].concat(), deployed.gas);
    let mut gas = vec![];
    for (i, cd) in cases.iter().enumerate() {
        let g = check(&world, cd, true);
        gas.push(g);
        if i == 0 || i == 16 {
            println!("KAT {i} norm={}", norm(cd).unwrap());
            measure(&format!("kat{i}"), cd, g);
            fs::write(format!(".adder/kat{i}.hex"), to_hex(cd)).unwrap();
        }
    }
    println!(
        "100 KATs passed, gas min={} sum={} max={}",
        gas.iter().min().unwrap(),
        gas.iter().sum::<u64>(),
        gas.iter().max().unwrap()
    );
    for n in [BETA, BETA + 1] {
        let cd = boundary(n);
        assert_eq!(norm(&cd), Some(n));
        measure(&format!("norm{n}"), &cd, check(&world, &cd, n <= BETA));
        fs::write(format!(".adder/norm{n}.hex"), to_hex(&cd)).unwrap();
    }

    // Exercise every input position of the fused EVM transform. A monomial
    // has unit norm and never vanishes at an odd power of the root.
    for k in 0..N {
        let mut s = [0; N];
        s[k] = 1;
        let data = synthetic(&[42; 40], [0; N], s).unwrap();
        assert_eq!(norm(&data), Some(1));
        check(&world, &data, true);
    }
    for (len, x) in [(0, -2047), (65535, 2047)] {
        let mut s = [0; N];
        s[N - 1] = x;
        let data = synthetic(&vec![42; 40 + len], [0; N], s).unwrap();
        assert_eq!(norm(&data), Some(x * x));
        check(&world, &data, true);
        let mut bad_pad = data;
        *bad_pad.last_mut().unwrap() |= 1;
        assert!(norm(&bad_pad).is_none());
        assert!(world.call(&bad_pad).reverted);
    }
    println!("512 monomials, length and magnitude limits, nonzero padding passed");

    let cd = &cases[0];
    assert!(
        World::new(&code)
            .sending("1".parse().unwrap())
            .call(cd)
            .reverted
    );
    // A residue plus q is mathematically equivalent. Only the range
    // check distinguishes each such alias from the valid KAT.
    for i in 0..N {
        let mut alias = cd.clone();
        let bytes = &mut alias[4 + 2 * i..6 + 2 * i];
        let residue = u16::from_be_bytes([bytes[0], bytes[1]]);
        bytes.copy_from_slice(&(residue + Q as u16).to_be_bytes());
        assert!(world.call(&alias).reverted);
    }
    println!("Nonzero value and 512 equivalent noncanonical keys reverted");
    let start = 1068 + 33;
    let mut negatives = vec![];
    // Key, salt, message and signature mutations including both ends.
    for offset in [
        4,
        5,
        512,
        1027,
        1028,
        1067,
        1068,
        1100,
        start,
        start + 1,
        cd.len() - 2,
        cd.len() - 1,
    ] {
        let mut v = cd.clone();
        v[offset] ^= 1;
        negatives.push(v);
    }
    for i in [0, 7, 15, 16, 511] {
        for x in [12289u16, 32768, 65535] {
            let mut v = cd.clone();
            v[4 + 2 * i..6 + 2 * i].copy_from_slice(&x.to_be_bytes());
            negatives.push(v);
        }
    }
    for n in [0, 3, 1027, 1067, start, start + 1, cd.len() - 1] {
        negatives.push(cd[..n].to_vec());
    }
    for b in [0, 255] {
        negatives.push([cd.as_slice(), &[b]].concat());
    }
    for n in [0u32, 32, 34, 65536, u32::MAX] {
        let mut v = cd.clone();
        v[..4].copy_from_slice(&n.to_be_bytes());
        negatives.push(v);
    }
    negatives.push([&cd[..start], &compress([0; N])].concat());
    let mut unary = cd.clone();
    unary[start + 1..start + 3].fill(0);
    negatives.push(unary);
    let mut minus_zero = boundary(BETA);
    minus_zero[1068 + 32 + 1] |= 0x40; // sign of second coefficient
    negatives.push(minus_zero);
    for v in &negatives {
        assert!(norm(v).is_none_or(|n| n > BETA));
        check(&world, v, false);
    }
    println!(
        "{} explicit adversarial rejections plus BETA+1 passed",
        negatives.len()
    );

    // Exercise both verdicts. Vary every coefficient and the salt. Alternate
    // small and large error distributions, genuine KAT mutations and truncations.
    let mut state = 0x512_adde2_u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state as usize
    };
    let mut accepted = 0;
    for i in 0..5000 {
        let data = if i % 2 == 0 {
            let input: Vec<_> = (0..40 + next() % 65).map(|_| next() as u8).collect();
            let span = if i % 4 == 0 { 260 } else { 400 };
            let s1 = array::from_fn(|_| (next() % (2 * span + 1)) as i64 - span as i64);
            loop {
                let s2 = array::from_fn(|_| (next() % 521) as i64 - 260);
                if let Some(data) = synthetic(&input, s1, s2) {
                    break data;
                }
            }
        } else {
            let mut data = cases[next() % cases.len()].clone();
            let pos = next() % data.len();
            if i % 11 == 0 {
                data.truncate(pos);
            } else {
                data[pos] ^= 1 << (next() % 8);
            }
            data
        };
        let expected = norm(&data).is_some_and(|n| n <= BETA);
        check(&world, &data, expected);
        accepted += usize::from(expected);
    }
    println!(
        "5000 differential cases passed, {accepted} accepted, {} rejected",
        5000 - accepted
    );
}
