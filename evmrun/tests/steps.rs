//! Compare the checked deployment to an inline schedule of the same graph.
use evmrun::{from_hex, load_code, World};
use revm::primitives::Address;
use std::fs;

#[test]
#[ignore = "requires make -C tests/stress check"]
fn returning_calls_match_the_inline_program() {
    let dir = "../tests/stress/accounts/out";
    let load = |name: &str| load_code(&format!("{dir}/{name}.hex"));
    let root = load("Witness");
    let reference = load("Reference");
    let inline = World::new(&reference);
    let mut shared = World::new(&root);
    let manifest: serde_json::Value =
        serde_json::from_slice(&fs::read(format!("{dir}/bundle.json")).unwrap()).unwrap();
    let children = manifest["satellites"].as_array().unwrap();
    assert!(!children.is_empty() && root.len() <= 361 && root.len() < reference.len());
    for (i, child) in children.iter().enumerate() {
        let address = Address::from_slice(&from_hex(child["address"].as_str().unwrap()));
        let code = load(&format!("sat_{i}"));
        assert!(code.len() <= 361);
        shared.deploy(address, &code);
    }
    let mut seed = 17u64;
    let mut input = [0; 352];
    for i in 0..5000 {
        for word in input.chunks_mut(8) {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            word.copy_from_slice(&seed.to_be_bytes());
        }
        let data = &input[..i.min(input.len())];
        let a = inline.call(data);
        let b = shared.call(data);
        assert_eq!((a.error, b.error), (None, None), "case {i}");
        assert!(!a.reverted && !b.reverted);
        assert_eq!(a.output, b.output, "case {i}");
    }
}
