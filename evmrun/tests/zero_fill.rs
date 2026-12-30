//! Run the two methods that tests/zero-fill proves.
use evmrun::{keccak, load_code, World};
use revm::primitives::U256;

fn words(xs: &[u64]) -> Vec<u8> {
    xs.iter().flat_map(|&x| U256::from(x).to_be_bytes::<32>()).collect()
}

#[test]
#[ignore = "requires make -C tests/zero-fill check"]
fn zero_fill_keeps_the_lower_list_and_writes_exactly_the_count() {
    let world = World::new(&load_code("../tests/zero-fill/formal/Witness.hex"));
    for count in [0, 1, 2, 3, 31, 32, 33, 1024] {
        for kept in [&[][..], &[7], &[u64::MAX, 42, 3, 1]] {
            let len = kept.len() as u64;
            let input = [&keccak(b"fill(uint256[],uint256)")[..4], &words(&[64, count, len]), &words(kept)].concat();
            let (out, trace) = world.profile(&input);
            let mut expected = words(&[32, 32 * (count + len)]);
            expected.extend(words(kept));
            expected.resize(expected.len() + 32 * count as usize, 0);
            assert_eq!(out.error, None);
            assert_eq!(out.output, expected);
            // Gas for the same fill with the write loop and an empty prefix.
            if kept.is_empty() && count <= 2 {
                let loop_gas = [400, 476, 552][count as usize];
                assert!(out.gas <= loop_gas, "count {count} used {} gas", out.gas);
            }
            assert_eq!(trace.steps.iter().filter(|s| s.1 == 0x39).count(), 1);
        }

        let input = [&keccak(b"ones(uint256)")[..4], &words(&[count])].concat();
        let (out, trace) = world.profile(&input);
        assert_eq!(out.output, [words(&[32, count]), words(&vec![1; count as usize])].concat());
        assert!(trace.steps.iter().all(|s| s.1 != 0x39));
    }
}
