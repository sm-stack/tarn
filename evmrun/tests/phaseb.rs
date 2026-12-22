//! Independent Osaka checks of the DAG entry fixtures.
use evmrun::{load_code, World, TARGET};
use revm::primitives::{address, U256};
use std::collections::BTreeMap;

fn check(
    site: &str,
    name: &str,
    args: &[U256],
    initial: &[(u64, U256)],
    expected: &[(u64, U256)],
    words: &[U256],
) {
    let code = load_code(&format!("../tests/{site}/out/{name}.hex"));
    let sender = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
    let mut world = World::new(&code);
    world.fund(sender, U256::ONE);
    for &(key, val) in initial {
        world.set_storage(TARGET, U256::from(key), val);
    }
    let bytes = |xs: &[U256]| {
        xs.iter()
            .flat_map(|x| x.to_be_bytes::<32>())
            .collect::<Vec<_>>()
    };
    let (result, _) = world.transact(sender, U256::ZERO, &bytes(args));
    assert!(result.is_success(), "{name}: {result:?}");
    assert_eq!(result.output().unwrap().as_ref(), bytes(words), "{name}");
    let topics: &[u64] = match name {
        "SelectAmount" => &[12, 13],
        n if n.starts_with("Diamond") => &[42],
        _ => &[],
    };
    if topics.is_empty() {
        assert!(result.logs().is_empty(), "{name}");
    } else {
        let expected = revm::primitives::Log::new(
            TARGET,
            topics.iter().map(|&k| U256::from(k).into()).collect(),
            bytes(&words[words.len() - 1..]).into(),
        )
        .unwrap();
        assert_eq!(result.logs(), &[expected], "{name}");
    }
    let slots: BTreeMap<_, _> = expected
        .iter()
        .filter(|(_, v)| !v.is_zero())
        .map(|&(k, v)| (U256::from(k), v))
        .collect();
    assert_eq!(world.storage(TARGET), slots, "{name}");
}
#[test]
#[ignore = "make -C tests/phaseb check"]
fn kernels() {
    for x in [U256::ZERO, U256::from(3), U256::MAX] {
        let y = x.wrapping_add(U256::ONE);
        check(
            "phaseb",
            "Witness",
            &[U256::ONE],
            &[(7, x)],
            &[(7, y)],
            &[y],
        );
        for d in [4, 8, 12, 16] {
            let z = (0..d).fold(x, |a, _| a.wrapping_mul(a));
            check(
                "phaseb",
                &format!("Share{d}"),
                &[],
                &[(1, x)],
                &[(1, z)],
                &[z],
            );
        }
    }
}

#[test]
#[ignore = "make -C tests/phaseb check"]
fn kernels_diamonds() {
    for k in [2, 4, 6, 8] {
        for bits in 0..(1 << k) {
            let inputs = (0..k)
                .map(|i| U256::from((bits >> i) & 1))
                .collect::<Vec<_>>();
            let mut expected = inputs
                .iter()
                .enumerate()
                .map(|(i, x)| (i as u64, U256::from(2) - *x))
                .collect::<Vec<_>>();
            let last = expected[k - 1].1;
            expected.push((42, last));
            check(
                "phaseb",
                &format!("Diamond{k}"),
                &inputs,
                &[],
                &expected,
                &[last],
            );
        }
    }
}

#[test]
#[ignore = "make -C tests/phaseb check"]
fn kernels_loops_and_buffers() {
    for n in [0, 1, 2, 3, 4, 17, 257].map(U256::from) {
        let after = U256::MAX.wrapping_add(n);
        check(
            "phaseb",
            "Totals.runtime",
            &[n],
            &[(9, U256::MAX)],
            &[(9, after)],
            &[after, n],
        );
        let name = [U256::from(32), U256::from(4), U256::from(0x5461726e) << 224];
        let count = if n <= U256::from(3) {
            n.to::<usize>()
        } else {
            0
        };
        check("phaseb", "NameWords", &[n], &[], &[(10, n)], &name[..count]);
    }
    for n in [0usize, 1, 31, 32, 33, 64, 65] {
        let len = U256::from(n);
        let mut response = vec![U256::from(32), len];
        let mut data = vec![0xff; n.min(64)];
        data.resize(n.div_ceil(32) * 32, 0);
        response.extend(data.chunks_exact(32).map(U256::from_be_slice));
        check(
            "phaseb",
            "EchoBytes",
            &[len, U256::MAX, U256::MAX],
            &[],
            &[(11, len)],
            &response,
        );
    }
}

#[test]
#[ignore = "make -C tests/tx ordered"]
fn ordered() {
    for n in [0, 1, 4, 64].map(U256::from) {
        let value = n * U256::from(3);
        check(
            "tx",
            "Sweep.runtime",
            &[n],
            &[],
            &[(6, value)],
            &[value, U256::ZERO, U256::ZERO],
        );
        let selected = if n.is_zero() {
            U256::from(9)
        } else {
            U256::MAX
        };
        let next = selected.wrapping_add(U256::ONE);
        check(
            "tx",
            "SelectAmount",
            &[n, U256::MAX],
            &[],
            &[(12, selected), (13, next)],
            &[selected, next],
        );
    }
    let ticker = U256::from(0x5458) << 240;
    check(
        "tx",
        "Ticker",
        &[],
        &[(14, ticker)],
        &[(14, ticker)],
        &[U256::from(32), U256::from(2), ticker],
    );
    let n = U256::from(2);
    check(
        "tx",
        "Mirror",
        &[U256::MAX],
        &[(15, n)],
        &[(15, n)],
        &[U256::from(32), n, U256::from(65535) << 240],
    );
}

/// A callee that keeps the word it is sent, on one side of a branch.
#[test]
#[ignore = "make -C tests/phaseb check"]
fn kernels_call_before_a_join() {
    let them = address!("0000000000000000000000000000000000000309");
    let sender = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
    for (cond, told, kept) in [(0u64, 0u64, 0u64), (7, 7, 0)] {
        let mut world = World::new(&load_code("../tests/phaseb/out/Notify.hex"));
        world.fund(sender, U256::ONE);
        // CALLDATALOAD(0) to slot 5, then 32 bytes of reply.
        world.deploy(them, &[0x5f, 0x35, 0x60, 5, 0x55, 0x60, 32, 0x5f, 0xf3]);
        world.set_storage(TARGET, U256::from(1), U256::from(40));
        let args = [U256::from_be_bytes(them.into_word().0), U256::from(cond)].map(|w| w.to_be_bytes::<32>()).concat();
        let (result, _) = world.transact(sender, U256::ZERO, &args);
        assert_eq!(result.output().unwrap().as_ref(), U256::from(41).to_be_bytes::<32>());
        let slot = |at, key: u64| world.storage(at).get(&U256::from(key)).copied().unwrap_or_default();
        assert_eq!((slot(them, 5), slot(TARGET, 1), slot(TARGET, 2)), (U256::from(told), U256::from(41), U256::from(kept)));
    }
}
