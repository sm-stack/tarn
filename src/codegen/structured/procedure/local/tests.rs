use super::*;
use crate::graph::parse;

// Two independent counted updates with one intervening write.
fn updates(result: bool) -> String {
    let mut s = String::from(
        "U 8\nU 0\neffect Open(0) -\neffect ZeroWords 2 0 1\nU 5\nshlby 4 3\nwadd 5 1\nU 1\n",
    );
    let mut hints = String::new();
    let mut pred = 3;
    let mut exits = vec![];
    let mut results = Vec::new();
    for (i, (k, n)) in [(3, 4), (5, 6)].into_iter().enumerate() {
        let j = s.lines().count();
        hints += &format!("PROC HELD 7 {i} 0 {j}\nPROC HELD 7 {i} 1 {}\n", j + 1);
        s += &format!("U {k}\nU {n}\neffect Carry {pred} 1\n");
        let a = j + 2;
        let h = a + 2;
        s += &format!(
            "wadd {a} 7\neffect Head {a} {a}\nS {a} {}\nwmod {a} 0\n",
            j + 1
        );
        s += &format!(
            "shlby 4 {}\nwadd {} 1\neffect Peek {h} {}\n",
            a + 4,
            a + 5,
            a + 6
        );
        s += &format!(
            "wmul {} {j}\nwadd {} {a}\neffect Put {} {} {}\n",
            a + 7,
            a + 8,
            a + 7,
            a + 6,
            a + 9
        );
        s += &format!(
            "effect Carry {} {}\neffect Next {} {}\n",
            a + 10,
            a + 1,
            a + 11,
            a + 11
        );
        exits.push((h, a + 3, a + 12));
        pred = h;
        if result {
            s += &format!("effect Peek {pred} 1\n");
            pred = a + 13;
            results.push(pred);
        }
        if i == 0 {
            let at = s.lines().count();
            s += &format!("U 7\neffect Put {pred} 1 {at}\n");
            pred = at + 1;
        }
    }
    if !result {
        pred = s.lines().count();
        s += &format!("effect Peek {} 1\n", exits.last().unwrap().0);
        results.push(pred);
    }
    let mut root = s.lines().count();
    s += &format!(
        "effect Return {pred} {}\n",
        results
            .iter()
            .map(usize::to_string)
            .collect::<Vec<_>>()
            .join(" ")
    );
    for (h, t, y) in exits.into_iter().rev() {
        s += &format!("effect Select {h} {t} {y} {root}\n");
        root += 1;
    }
    s + &format!("O {root}\n") + &hints
}

fn run(text: &str) -> Vec<u8> {
    let p = parse(text);
    let opt = Options {
        small: true,
        zero_offset: Some(65535),
        ..Default::default()
    };
    let g = &p.graph;
    let root = p.outputs[0];
    let mut groups = discover::groups(g, root, &opt);
    assert_eq!(groups.len(), 1, "discovery");
    let child = Child::compile(g, groups.remove(0), &opt).expect("child");
    let linked = assemble(g, root, &[&child], &[], u64::MAX, &opt).expect("caller");
    assert_eq!(linked.calls.len(), 2);
    let witness = linked.witness(&[&child]).expect("local witness");
    assert_eq!(
        witness
            .lines()
            .filter(|l| l.starts_with("local site "))
            .count(),
        2
    );
    let code = linked.code.linked();
    let out = evmrun::World::new(&code).call(&[]);
    assert_eq!(out.error, None);
    assert!(!out.reverted);
    out.output
}

#[test]
fn inherited_array_with_two_literal_trip_counts() {
    assert_eq!(run(&updates(false)), U256::from(35).to_be_bytes::<32>());
}

#[test]
fn scalar_peeks_cross_the_call_boundary() {
    let text="U 8\nU 0\neffect Open(0) -\neffect ZeroWords 2 0 1\nU 3\neffect Put 3 1 4\neffect Peek 5 1\nU 7\neffect Put 6 1 7\neffect Peek 8 1\neffect Return 9 6 9\nO 10\nPROC HELD 9 1 0 4\nPROC HELD 9 2 0 7\n";
    assert_eq!(
        run(text),
        [3, 7].map(|x| U256::from(x).to_be_bytes::<32>()).concat()
    );
}

fn in_turn() -> &'static str {
    "U 8\nU 0\neffect Open(0) -\neffect ZeroWords 2 0 1\nU 5\nshlby 4 3\nwadd 5 1\nU 1\n\
    U 3\nU 5\neffect Carry 3 1\nwadd 10 7\neffect Head 10 10\nS 10 0\n\
    effect Peek 12 1\nwadd 14 8\neffect Put 14 1 15\neffect Peek 16 1\nwadd 17 9\neffect Put 17 1 18\n\
    effect Carry 19 11\neffect Next 20 20\neffect Peek 12 1\neffect Return 22 22\neffect Select 12 13 21 23\nO 24\n\
    PROC HELD 1 0 0 8\nPROC HELD 1 1 0 9\n"
}

#[test]
fn calls_in_a_turn_preserve_the_outer_index() {
    assert_eq!(run(in_turn()), U256::from(64).to_be_bytes::<32>());
}

#[test]
fn the_first_result_is_on_top() {
    let text = "U 8\nU 0\neffect Open(0) -\neffect ZeroWords 2 0 1\nU 3\nU 7\n\
        effect Put 3 1 4\neffect Peek 6 1\neffect Put 7 1 5\neffect Peek 8 1\n\
        U 7\nU 3\neffect Put 9 1 10\neffect Peek 12 1\neffect Put 13 1 11\neffect Peek 14 1\n\
        effect Return 15 7 9 13 15\nO 16\n\
        PROC HELD 9 1 0 4\nPROC HELD 9 1 1 5\nPROC HELD 9 2 0 10\nPROC HELD 9 2 1 11\n";
    assert_eq!(
        run(text),
        [3, 7, 7, 3]
            .map(|x| U256::from(x).to_be_bytes::<32>())
            .concat()
    );
}

#[test]
fn a_loop_returns_a_live_read() {
    assert_eq!(
        run(&updates(true)),
        [0, 35].map(|x| U256::from(x).to_be_bytes::<32>()).concat()
    );
}

fn selected(text: &str, limit: usize) -> Option<(Structured, Outlined)> {
    let p = parse(text);
    let opt = Options {
        small: true,
        zero_offset: Some(65535),
        witness_limit: limit,
        ..Default::default()
    };
    Structured::local_procedures(&p.graph, &p.outputs, text, &opt, None, false)
        .map(|(b, o, _)| (b, o))
}

#[test]
fn local_witness_uses_source_numbers_and_absolute_program_counters() {
    let (built, outline) = selected(&updates(false), 24576).unwrap();
    let code = built.linked();
    let mut lines = outline.local.lines();
    assert_eq!(lines.next(), Some("local root 3"));
    let block = lines.next().unwrap().split_whitespace().collect::<Vec<_>>();
    assert_eq!(&block[..3], ["local", "child", "0"]);
    assert_eq!(block.len(), 12);
    assert_eq!(&block[4..6], ["0", "8"]);
    assert_eq!(&block[7..9], ["0", "1,2"]);
    let start = block[3].parse::<usize>().unwrap();
    assert_eq!(code[start], 0x5b);
    let count = block[11].parse::<usize>().unwrap();
    let rows: Vec<_> = lines.by_ref().take(count).collect();
    assert_eq!(rows[block[6].parse::<usize>().unwrap()], "U 100");
    for (id, row) in rows.iter().enumerate() {
        // WV numbers are absolute in a local source graph, unlike
        // the argument ordinals of a Rust function graph.
        let mut parts = row.split_whitespace();
        match parts.next().unwrap() {
            "WV" => assert_eq!(parts.next().unwrap().parse::<usize>().unwrap(), id),
            "U" => {
                U256::from_str_radix(parts.next().unwrap(), 16).unwrap();
            }
            _ => assert!(parts.all(|arg| arg.parse::<usize>().unwrap() < id)),
        }
    }
    for (skip, limit, args) in [("0", "10", "8,9"), ("2", "27", "25,26")] {
        let site = lines.next().unwrap().split_whitespace().collect::<Vec<_>>();
        assert_eq!(site.len(), 14);
        assert_eq!(&site[..5], ["local", "site", "0", "root", "-"]);
        assert_eq!(&site[7..12], [skip, "1", limit, args, "-"]);
        let pc = site[5].parse::<usize>().unwrap();
        let back = site[6].parse::<usize>().unwrap();
        assert_eq!(code[pc], 0x56);
        assert_eq!(back, pc + 1);
        assert_eq!(code[back], 0x5b);
        assert_eq!(
            usize::from(u16::from_be_bytes([code[pc - 2], code[pc - 1]])),
            start
        );
        let pairs = site[12]
            .split(',')
            .map(|s| s.split_once(':').unwrap())
            .collect::<BTreeMap<_, _>>();
        assert_eq!(pairs["6"], block[6]);
        assert_eq!(pairs[args.split(',').next().unwrap()], "1");
        assert!(!site[13].split(',').any(|s| s == "6"));
    }
    assert_eq!(lines.next(), None);
    assert!(selected(&updates(false), code.len() - 1).is_none());
    assert!(selected(updates(false).split("PROC").next().unwrap(), 24576).is_none());
}

#[test]
fn enclosing_turn_uses_the_original_index_and_whole_step_offsets() {
    let (_, outline) = selected(in_turn(), 24576).unwrap();
    let sites = outline
        .local
        .lines()
        .filter(|r| r.starts_with("local site "))
        .map(|r| {
            let xs: Vec<_> = r.split_whitespace().collect();
            (xs[4], xs[7], xs[8])
        })
        .collect::<Vec<_>>();
    assert_eq!(sites, [("10", "0", "2"), ("10", "2", "2")]);
}

#[test]
fn local_and_inline_execute_identically_for_held_values() {
    for returning in [false, true] {
        let s = updates(returning)
            .replace("U 3\nU 4\n", "W 0\nW 32\n")
            .replace("U 5\nU 6\n", "W 64\nW 96\n");
        let p = parse(&s);
        let proj = Projection::root(&p.graph, p.outputs[0]);
        let inline = schedule(
            &proj,
            &HashMap::new(),
            &[],
            &Options {
                small: true,
                zero_offset: Some(65535),
                ..Default::default()
            },
        )
        .unwrap();
        let (shared, _) = selected(&s, 24576).unwrap();
        let before = evmrun::World::new(&inline.linked());
        let after = evmrun::World::new(&shared.linked());
        for a in 0u64..16 {
            for b in 0u64..16 {
                let input = [a * 73 + 2, b, b * 101 + 3, a]
                    .map(|x| U256::from(x).to_be_bytes::<32>())
                    .concat();
                let want = before.call(&input);
                let got = after.call(&input);
                assert_eq!(want.error, None);
                assert_eq!(got.error, None);
                assert!(!want.reverted && !got.reverted);
                assert_eq!(want.output, got.output);
            }
        }
    }
}

#[test]
fn a_remote_array_cut_leaves_the_two_local_sites_in_the_owner() {
    let table = (7u32..39)
        .map(|k| {
            if k == 7 {
                k.to_string()
            } else {
                (U256::MAX - U256::from(k)).to_string()
            }
        })
        .collect::<Vec<_>>()
        .join(",");
    let text = updates(false).replace(
        "U 7\neffect Put 12 1 23",
        &format!("effect Data({table}) 12 1\neffect Put 23 1 23"),
    ) + "PROC ARRAY 3 4\n";
    let p = parse(&text);
    let (mono, _) = selected(&text, 24576).unwrap();
    let limit = mono.linked().len() - 1;
    let opt = Options {
        small: true,
        zero_offset: Some(65535),
        witness_limit: limit,
        remote_frame: Some(0),
        ..Default::default()
    };
    let Some((caller, outline, Some(plan))) =
        Structured::local_procedures(&p.graph, &p.outputs, &text, &opt, None, false)
    else {
        panic!("expected a returning deployment below {limit} bytes");
    };
    assert_eq!(plan.procedures.len(), 1);
    assert!(plan.root.len() <= limit);
    let (rows, _) = plan.witness(&caller, "").unwrap();
    assert!(rows.lines().nth(1).unwrap().starts_with("array 3 1 2 "));
    assert_eq!(
        outline
            .local
            .lines()
            .filter(|s| s.starts_with("local site "))
            .count(),
        2
    );
    let mut world = evmrun::World::new(&plan.root);
    for child in plan.procedures.values() {
        assert!(child.code.len() <= limit);
        world.deploy(child.address().unwrap(), &child.code);
    }
    let result = world.call(&[]);
    assert_eq!(result.error, None);
    assert!(!result.reverted);
    assert_eq!(result.output, U256::from(35).to_be_bytes::<32>());
}
