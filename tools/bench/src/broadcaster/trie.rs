//! Build trie nodes as encoded RLP. Embedded children are lists, while proof
//! elements are always byte strings containing the entire encoded node.
use super::*;

fn rlp(b: &[u8]) -> Vec<u8> {
    alloy_rlp::encode(b)
}

fn list(encoded: &[Vec<u8>]) -> Vec<u8> {
    let mut out = vec![];
    Header {
        list: true,
        payload_length: encoded.iter().map(Vec::len).sum(),
    }
    .encode(&mut out);
    for item in encoded {
        out.extend(item);
    }
    out
}
pub(super) fn proof(nodes: &[Vec<u8>]) -> Vec<u8> {
    list(&nodes.iter().map(|n| rlp(n)).collect::<Vec<_>>())
}

fn compact(path: &str, leaf: bool) -> Vec<u8> {
    let flag = match (leaf, path.len() % 2) {
        (true, 1) => "3",
        (true, _) => "20",
        (false, 1) => "1",
        _ => "00",
    };
    hex(&format!("{flag}{path}"))
}

fn leaf(path: &str, value: &[u8]) -> Vec<u8> {
    list(&[rlp(&compact(path, true)), rlp(value)])
}

fn child(node: &[u8]) -> Vec<u8> {
    if node.len() < 32 {
        node.to_vec()
    } else {
        rlp(&keccak(node))
    }
}

fn extension(path: &str, node: &[u8]) -> Vec<u8> {
    list(&[rlp(&compact(path, false)), child(node)])
}

fn branch(idx: usize, node: &[u8], sibling: &[u8]) -> Vec<Vec<u8>> {
    let mut parts = vec![rlp(&[]); 17];
    parts[idx] = child(node);
    parts[idx ^ 1] = child(sibling);
    parts
}

fn fixture(
    header: &[u8],
    nodes: &[Vec<u8>],
    state: Option<[u8; 32]>,
    storage: Option<[u8; 32]>,
) -> Proof {
    let address = [0xab; 20];
    let root = storage.unwrap_or_else(|| keccak(&nodes[0]));
    let account = list(&[rlp(&[1]), rlp(&[]), rlp(&root), rlp(&keccak(&[]))]);
    let account_node = leaf(&to_hex(&keccak(&address)), &account);
    let mut fields: Vec<_> = items(header)
        .unwrap()
        .into_iter()
        .map(<[u8]>::to_vec)
        .collect();
    fields[3] = rlp(&state.unwrap_or_else(|| keccak(&account_node)));
    let header = list(&fields);
    Proof {
        hash: keccak(&header),
        header,
        account: U256::from_be_slice(&address).to_be_bytes(),
        slot: word(7),
        account_proof: proof(&[account_node]),
        storage_proof: proof(nodes),
    }
}

pub(super) fn synthetic(cases: &mut Vec<Value>, header: &[u8]) {
    let make = |nodes: &[Vec<u8>]| fixture(header, nodes, None, None);
    let key = to_hex(&keccak(&word(7)));
    let nibble = |i: usize| usize::from_str_radix(&key[i..i + 1], 16).unwrap();
    let single = [leaf(&key, &[42])];
    let base = make(&single);
    let yes = Some(U256::from(42));
    let zero = Some(U256::ZERO);
    let max = Some(U256::MAX);
    let mut add = |name: &str, p: Proof, a, b| cases.push(p.case(name, a, b));
    add("shallow", base.clone(), yes, yes);
    add("encoded-zero", make(&[leaf(&key, &rlp(&[]))]), zero, zero);
    add("full-word", make(&[leaf(&key, &rlp(&[255; 32]))]), max, max);
    add(
        "oversize-value",
        make(&[leaf(&key, &rlp(&[1; 33]))]),
        None,
        None,
    );
    add(
        "empty-proof",
        Proof {
            storage_proof: proof(&[]),
            ..base.clone()
        },
        None,
        None,
    );

    let tip = leaf("", &[42]);
    let mut large = [0; 32];
    large[0] = 1;
    let fork = list(&branch(nibble(63), &tip, &leaf("", &rlp(&large))));
    let path = [extension(&key[..63], &fork), fork, tip.clone()];
    add("embedded", make(&path), yes, yes);
    add("inline-only", make(&path[..2]), yes, None);
    for len in [31, 32] {
        let value = vec![0xaa; len - 4];
        let terminal = leaf("", &rlp(&value));
        assert_eq!(terminal.len(), len);
        let b = list(&branch(nibble(63), &terminal, &tip));
        let v = Some(U256::from_be_slice(&value));
        add(
            &format!("child-{len}"),
            make(&[extension(&key[..63], &b), b, terminal]),
            v,
            v,
        );
    }
    let end = leaf(&key[5..], &rlp(&[128]));
    let mut parts = branch(nibble(4), &end, &leaf(&key[5..], &[1]));
    let mid = list(&parts);
    let medium = [extension(&key[..4], &mid), mid, end.clone()];
    let v = Some(U256::from(128));
    add("extension-even", make(&medium), v, v);
    add(
        "missing-leaf",
        Proof {
            slot: word(8),
            ..base.clone()
        },
        zero,
        zero,
    );
    add(
        "missing-extension",
        Proof {
            slot: word(8),
            ..make(&medium[..1])
        },
        zero,
        zero,
    );
    parts[nibble(4)] = rlp(&[]);
    parts[nibble(4) ^ 2] = child(&end);
    let empty = list(&parts);
    add(
        "missing-branch",
        make(&[extension(&key[..4], &empty), empty.clone()]),
        zero,
        zero,
    );
    add(
        "wrong-hash",
        Proof {
            hash: word(1),
            ..base.clone()
        },
        None,
        None,
    );
    add(
        "wrong-account",
        Proof {
            account: U256::from_be_slice(&[0xbc; 20]).to_be_bytes(),
            ..base.clone()
        },
        None,
        None,
    );
    add(
        "wrong-state-root",
        fixture(header, &single, Some(word(5)), None),
        None,
        None,
    );
    add(
        "wrong-storage-root",
        fixture(header, &single, None, Some(word(5))),
        None,
        None,
    );
    add(
        "forged-leaf",
        Proof {
            storage_proof: proof(&[leaf(&key, &[1])]),
            ..base.clone()
        },
        None,
        None,
    );
    add(
        "forged-branch",
        Proof {
            storage_proof: proof(&[medium[0].clone(), empty, end]),
            ..make(&medium)
        },
        None,
        None,
    );
    add("incomplete", make(&medium[..2]), None, None);
    add(
        "corrupt-path",
        Proof {
            storage_proof: proof(&[leaf(&"f".repeat(64), &[42])]),
            ..base.clone()
        },
        None,
        None,
    );
    for (name, flag, expected) in [("bad-flag", "40", None), ("bad-padding", "21", yes)] {
        let bad = list(&[rlp(&hex(&format!("{flag}{key}"))), rlp(&[42])]);
        add(name, make(&[bad]), None, expected);
    }
    add(
        "trailing-node",
        make(&[single[0].clone(), single[0].clone()]),
        None,
        yes,
    );
    let h = &base.header[..];
    for (name, header) in [
        ("truncated", h[..h.len() - 1].to_vec()),
        ("trailing", [h, &[0]].concat()),
        ("leading-length-zero", [&[0xfa, 0][..], &h[1..]].concat()),
        ("nonminimal", hex("f80180")),
    ] {
        add(
            name,
            Proof {
                hash: keccak(&header),
                header,
                ..base.clone()
            },
            None,
            None,
        );
    }
    let mut truncated = base;
    truncated.storage_proof.pop();
    add("truncated-proof", truncated, None, None);
    for (name, value, expected) in [
        ("nonminimal-value", "812a", None),
        ("integer-zero-prefix", "82002a", yes),
        ("value-trailer", "2aff", yes),
    ] {
        add(name, make(&[leaf(&key, &hex(value))]), None, expected);
    }
}

#[test]
fn synthetic_proofs_cover_the_reference_boundary() {
    let header = list(&vec![rlp(&[]); 15]);
    let mut cases = vec![];
    synthetic(&mut cases, &header);
    assert_eq!(cases.len(), 32);
    assert_eq!(
        cases
            .iter()
            .filter(|v| v["expected"] != v["solidity"])
            .count(),
        5
    );
    assert_eq!(cases[5]["depth"], "1/3");
    assert_eq!(cases[6]["depth"], "1/2");
    assert_eq!(cases[28]["depth"], "1/-");
}
