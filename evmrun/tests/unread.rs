//! The runtime of tests/unread on each way through its `if`s, against the
//! same steps in Rust. Run by `make -C tests/unread check`.
use evmrun::{keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");

fn n(x: u64) -> U256 {
    U256::from(x)
}

/// What `move` returns, or none where its sum or its product is over 2^256.
fn moved(x: U256, y: U256) -> Option<[U256; 2]> {
    let moved = if x < y { y } else { x.checked_add(y)? };
    let fee = if y < x { x - y } else { moved.checked_mul(n(3))? };
    Some([moved, fee])
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/unread check"]
fn both_results_come_without_the_third() {
    let mut world = World::new(&load_code("../tests/unread/formal/Witness.hex"));
    let half = U256::ONE << 255;
    let words = [U256::ZERO, n(1), n(2), n(9), U256::MAX / n(3), U256::MAX / n(3) + n(1), half - n(1), half, half + n(1), U256::MAX];
    // The amount that is asked for is less than what moved, or is not.
    let mut ways = [0; 3];
    for x in words {
        for y in words {
            let before = world.storage(TARGET).get(&n(9)).copied().unwrap_or_default();
            let data = [&keccak(b"move(uint256,uint256)")[..4], &x.to_be_bytes::<32>(), &y.to_be_bytes::<32>()].concat();

            let (result, _) = world.transact(SENDER, U256::ZERO, &data);

            let after = world.storage(TARGET).get(&n(9)).copied().unwrap_or_default();
            match moved(x, y) {
                Some(want) => {
                    let ExecutionResult::Success { output, .. } = result else { panic!("{x} {y}: {result:?}") };
                    assert_eq!(output.data()[..], want.map(|w| w.to_be_bytes::<32>()).concat(), "{x} {y}");
                    assert_eq!(after, want[0]);
                    ways[usize::from(U256::ZERO.wrapping_sub(x) < want[0])] += 1;
                }
                None => {
                    let ExecutionResult::Revert { output, .. } = result else { panic!("{x} {y}: {result:?}") };
                    assert_eq!(output[..], [&keccak(b"Panic(uint256)")[..4], &n(0x11).to_be_bytes::<32>()].concat());
                    assert_eq!(after, before);
                    ways[2] += 1;
                }
            }
        }
    }
    assert!(ways.iter().all(|&count| count > 5), "{ways:?}");
}
