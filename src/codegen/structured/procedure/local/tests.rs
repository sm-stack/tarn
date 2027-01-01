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
    let linked = assemble(
        Caller {
            source: g,
            root,
            rewrite: None,
        },
        &[&child],
        &[],
        |_, _| true,
        &opt,
        &mut None,
    )
    .expect("caller");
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
fn local_loop_bound_precedes_the_first_rebound_read() {
    let (_, outline) = selected(&updates(false), 24576).unwrap();
    let mut sites = outline
        .local
        .lines()
        .filter(|s| s.starts_with("local site "));
    let names = sites
        .next()
        .unwrap()
        .split_whitespace()
        .nth(12)
        .unwrap()
        .split(',')
        .map(|p| p.split_once(':').unwrap())
        .map(|(i, j)| (i, j.parse::<u32>().unwrap()))
        .collect::<BTreeMap<_, _>>();
    // Binding the Peek at 17 discards facts at and after its local row.
    assert!(names["13"] < names["17"]);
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
        remote_frame: Some(0),
        ..Default::default()
    };
    Structured::local_procedures(&p.graph, &p.outputs, text, &opt, None, &mut [], None)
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
        Structured::local_procedures(&p.graph, &p.outputs, &text, &opt, None, &mut [], None)
    else {
        panic!("expected a returning deployment below {limit} bytes");
    };
    assert_eq!(plan.procedures.len(), 1);
    assert!(plan.root.len() <= limit);
    let (rows, depths) = plan.witness(&caller, "").unwrap();
    assert!(!depths.is_empty());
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

#[test]
fn logical_indices_survive_folded_offsets() {
    let text="U 8\nU 0\neffect Open(0) -\neffect ZeroWords 2 0 1\nU 5\nshlby 4 3\nwadd 5 1\n\
        U 1\nU 20\nU 3\neffect Put 3 8 9\nU 7\neffect Put 10 8 11\neffect Peek 12 8\neffect Return 13 13\nO 14\n\
        PROC HELD 2 0 0 9\nPROC HELD 2 1 0 11\n";
    let (_, outline) = selected(text, 24576).unwrap();
    for row in outline
        .local
        .lines()
        .filter(|s| s.starts_with("local site "))
    {
        let used = row.split_whitespace().last().unwrap();
        assert!(used.split(',').any(|v| v == "7"));
    }
}

#[test]
fn all_eight_array_words_match_the_probe() {
    let input = updates(false);
    let mut graph = input.split("effect Peek 29 1\n").next().unwrap().to_owned();
    let mut prev = 29;
    let mut results = String::new();
    for index in 0..8 {
        let row = graph.lines().count();
        graph += &format!(
            "U {index:x}\nU {:x}\neffect Peek {prev} {}\n",
            32 * index,
            row + 1
        );
        prev = row + 2;
        results += &format!(" {prev}");
    }
    graph+=&format!("effect Return {prev}{results}\neffect Select 29 30 39 {}\neffect Select 12 13 22 {}\nO {}\n",prev+1,prev+2,prev+3);
    graph += &input[input.find("PROC HELD").unwrap()..];
    let (shared, _) = selected(&graph, 24576).unwrap();
    let result = evmrun::World::new(&shared.linked()).call(&[]);
    assert_eq!(result.error, None);
    assert_eq!(
        result.output,
        [35, 6, 12, 18, 4, 5, 0, 0]
            .map(|val| U256::from(val).to_be_bytes::<32>())
            .concat()
    );
}

#[test]
fn depth_and_label_tampering_do_not_produce_a_witness() {
    let p = parse(&updates(true));
    let opt = Options {
        small: true,
        zero_offset: Some(65535),
        ..Default::default()
    };
    let root = p.outputs[0];
    let group = discover::groups(&p.graph, root, &opt).remove(0);
    let child = Child::compile(&p.graph, group, &opt).unwrap();
    assert_eq!(child.summary.results, 1);
    let mut linked = assemble(
        Caller {
            source: &p.graph,
            root,
            rewrite: None,
        },
        &[&child],
        &[],
        |_, _| true,
        &opt,
        &mut None,
    )
    .unwrap();
    let witness = linked.witness(&[&child]).unwrap();
    assert_eq!(
        witness
            .lines()
            .filter(|s| s.starts_with("local child "))
            .count(),
        2
    );
    linked.code.code[linked.pcs[1] - 1] ^= 1;
    assert!(linked.witness(&[&child]).is_none());
    linked.code.code[linked.pcs[1] - 1] ^= 1;
    linked.code.code[linked.pcs[0] - 4] ^= 1;
    assert!(linked.witness(&[&child]).is_none());
}

// Two equal-height calls followed by different continuations. The first
// instruction after either landing pad is part of the caller.
fn two_calls() -> Structured {
    let (mut caller, _) = selected(&updates(false), 24576).unwrap();
    caller.code = vec![
        0x61, 0, 7, 0x61, 0, 0, 0x56, 0x5b, 0x61, 0, 15, 0x61, 0, 0, 0x56, 0x5b, 0,
    ];
    caller.calls = vec![
        (4, region::number(0, Some(0), 0)),
        (12, region::number(0, Some(1), 0)),
    ];
    caller.jumps = vec![1, 9];
    caller
}

fn table_reader(caller: &Structured, size: usize) -> Structured {
    let mut child = caller.clone();
    child.calls.clear();
    child.jumps.clear();
    child.code = vec![0x5b, 0x61, 0, 0, 0x50, 0x56];
    child.refs = vec![(2, size - 1)];
    child.data = vec![0xff; size];
    child
}

#[test]
fn combined_table_overflow_rejects_only_the_candidate() {
    let caller = two_calls();
    let child = table_reader(&caller, 32768);
    assert!(try_link(child.code.clone(), &[(0, &child)]).is_ok());
    let mut too_big = caller.clone();
    let failure = too_big.link_local(&[(&child, 0, 0), (&child, 0, 0)], &[0, 1], &mut [0, 0]);
    assert!(failure.unwrap_err().address_overflow());
    let mut fallback = caller;
    let small = table_reader(&fallback, 32);
    fallback
        .link_local(&[(&small, 0, 0)], &[0, 0], &mut [0, 0])
        .unwrap();
    assert!(fallback.linked().len() < 24576);
}

#[test]
fn stack_check_visits_the_second_continuation() {
    let mut caller = two_calls();
    let child = table_reader(&caller, 32);
    *caller.code.last_mut().unwrap() = 0x50;
    let result = caller.link_local(&[(&child, 0, 0)], &[0, 0], &mut [0, 0]);
    assert!(!result.as_ref().unwrap_err().address_overflow());
    assert!(matches!(result, Err(Unshared::Broken(reason)) if reason.contains("underflow")));
}

#[test]
fn only_closed_raw_callers_can_share_a_local_frame() {
    let text = updates(false);
    let p = parse(&text);
    let mut opt = Options {
        small: true,
        zero_offset: Some(65535),
        ..Default::default()
    };
    let eligible = |g: &FGraph, opt: &Options| {
        Structured::local_procedures(g, &p.outputs, &text, opt, None, &mut [], None).is_some()
    };
    assert!(!eligible(&p.graph, &opt));
    opt.remote_frame = Some(0);
    assert!(eligible(&p.graph, &opt));
    opt.image = 32;
    assert!(!eligible(&p.graph, &opt));
    opt.image = 0;
    let mut g = p.graph;
    g.nodes
        .push(effect(crate::graph::Effect::CodeArg(0), None, &[]));
    assert!(!eligible(&g, &opt));

    let mut caller = two_calls();
    let child = table_reader(&caller, 32);
    caller.code.extend([0x61, 0, 0]);
    caller.refs.push((caller.code.len() - 2, caller.data.len()));
    assert!(caller
        .link_local(&[(&child, 0, 0)], &[0, 0], &mut [0, 0])
        .is_err());
}

#[test]
fn repeated_zero_addresses_keep_the_original_scalar_index() {
    check_zero_index(3, 7);
}

#[test]
fn held_zero_arguments_do_not_replace_the_logical_zero_index() {
    check_zero_index(0, 0);
}

fn check_zero_index(first: u32, second: u32) {
    let text = format!("U 8\nU 0\neffect Open(0) -\neffect ZeroWords 2 0 1\nU 5\nshlby 4 3\nwadd 5 1\n\
        U 0\nU {first}\nU 0\neffect Put 3 9 8\nU {second}\nU 0\neffect Put 10 12 11\neffect Return 13\nO 14\n\
        PROC HELD 2 0 0 8\nPROC HELD 2 1 0 11\n");
    let (_, outline) = selected(&text, 24576).unwrap();
    let mut rows = outline
        .local
        .lines()
        .filter(|s| s.starts_with("local site "));
    for (address, arg) in [("9", "8"), ("12", "11")] {
        let row = rows.next().unwrap().split_whitespace().collect::<Vec<_>>();
        let used = row[13].split(',').collect::<HashSet<_>>();
        assert!(used.contains("7") && used.contains(address));
        let names = row[12]
            .split(',')
            .map(|p| p.split_once(':').unwrap())
            .collect::<BTreeMap<_, _>>();
        assert_eq!(row[10], arg);
        assert_ne!(names["7"], names[arg]);
        assert_ne!(names["7"], names[address]);
        if address == "12" {
            assert!(!used.contains("9"));
        }
    }
}

#[test]
fn overlapping_windows_are_materialized_only_until_one_is_accepted() {
    let mut text = updates(false);
    let hints = text[text.find("PROC HELD").unwrap()..].to_owned();
    for id in 8..16 {
        text += &hints.replace("HELD 7 ", &format!("HELD {id} "));
    }
    let p = parse(&text);
    let mut attempts = 0;
    discover::visit(
        &p.graph,
        p.outputs[0],
        "",
        &Options::default(),
        |_, free| {
            attempts += 1;
            if attempts > 1 {
                free
            } else {
                [false; 2]
            }
        },
    );
    assert_eq!(attempts, 2);
}

#[test]
fn a_scratch_request_leaves_an_overlapping_ready_helper_eligible() {
    // The larger helper spans both writes and the live reads.
    // Its first write is also a complete, independently callable helper.
    let text = pressure_cases(true, 16, true);
    let p = parse(&text);
    let opt = Options {
        small: true,
        zero_offset: Some(65535),
        remote_frame: Some(0),
        witness_limit: 24576,
        ..Default::default()
    };
    let first = discover::groups(&p.graph, p.outputs[0], &opt).remove(0);
    assert!(!Child::compile(&p.graph, first, &opt)
        .unwrap()
        .code
        .under
        .is_empty());
    let mut room = [0];
    let (caller, outline, _) =
        Structured::local_procedures(&p.graph, &p.outputs, &text, &opt, None, &mut room, None)
            .unwrap();
    assert!(caller.under.is_empty());
    assert_eq!(room, [0]);
    assert_eq!(outline.calls, 2);
    assert!(outline
        .local
        .lines()
        .filter(|s| s.starts_with("local site "))
        .all(|s| s.split_whitespace().nth(8) == Some("1")));
}

#[test]
fn oversized_ready_caller_retries_the_overlapping_scratch_helper() {
    let text = pressure_cases(true, 16, true);
    let p = parse(&text);
    let opt = Options {
        small: true,
        zero_offset: Some(65535),
        remote_frame: Some(0),
        witness_limit: 180,
        ..Default::default()
    };
    let (ready, _) = selected(&text, 24576).unwrap();
    assert!(ready.linked().len() > opt.witness_limit);

    let mut room = [0];
    let result =
        Structured::local_procedures(&p.graph, &p.outputs, &text, &opt, None, &mut room, None);
    assert!(result.is_none());
    assert_eq!(room, [64]);

    let raised = text.replace("U 0\neffect Open(0)", "U 40\neffect Open(64)");
    let (caller, _) = selected(&raised, opt.witness_limit).unwrap();
    assert!(caller.under.is_empty());
    assert!(caller.linked().len() <= opt.witness_limit);
}

fn pressure_window(local: bool, live: usize) -> String {
    pressure_cases(local, live, false)
}

fn pressure_cases(local: bool, live: usize, overlap: bool) -> String {
    use std::fmt::Write;
    let mut text = String::from(
        "U 8\nU 0\neffect Open(0) -\neffect ZeroWords 2 0 1\nU 5\nshlby 4 3\nwadd 5 1\n",
    );
    let mut prev = 3;
    let mut hints = String::new();
    for k in 0..3 {
        let first = text.lines().count();
        if k != 1 {
            writeln!(hints, "PROC HELD 7 {k} 0 {first}").unwrap();
            if overlap {
                writeln!(hints, "PROC HELD 7 {k} 1 {}", first + 1).unwrap();
                writeln!(hints, "PROC HELD 8 {k} 0 {first}").unwrap();
                writeln!(
                    text,
                    "U {}\nU {}\neffect Put {prev} 1 {first}",
                    3 + k,
                    6 + k
                )
                .unwrap();
                writeln!(text, "effect Put {} 1 {}", first + 2, first + 1).unwrap();
                prev = first + 3;
            } else {
                writeln!(text, "U {}\neffect Put {prev} 1 {first}", 3 + k).unwrap();
                prev = first + 1;
            }
        }
        if (k != 1) == local {
            // No read dies before the last one, so this frame needs
            // memory below its array even with all reachable DUPs.
            let start = text.lines().count();
            for i in start..start + live {
                writeln!(text, "effect Peek {prev} 1").unwrap();
                prev = i;
            }
            let mut sum = prev;
            for i in start..prev {
                writeln!(text, "wadd {sum} {i}").unwrap();
                sum += 1;
            }
            if k == 1 {
                writeln!(hints, "PROC ARRAY 3 {} 1 {start}", live + 1).unwrap();
            } else {
                writeln!(text, "wadd {sum} {}", first + usize::from(overlap)).unwrap();
                sum += 1;
            }
            writeln!(text, "effect Put {prev} 1 {sum}").unwrap();
            prev = sum + 1;
        } else if k == 1 {
            writeln!(hints, "PROC ARRAY 3 1 {} {}", live + 2, first + 1).unwrap();
            writeln!(text, "U 7\neffect Put {prev} 1 {first}").unwrap();
            prev = first + 1;
        }
    }
    writeln!(text, "effect Return {prev}\nO {}", prev + 1).unwrap();
    text + &hints
}

#[test]
fn scratch_only_local_trial_does_not_preempt_another_deployment() {
    // With sixteen live reads only the extra local link forces spills.
    // Cutting the whole run into an array account still fits as drawn.
    let text = pressure_window(true, 16) + "PROC ARRAY 3 37\n";
    let p = parse(&text);
    let opt = Options {
        small: true,
        zero_offset: Some(65535),
        remote_frame: Some(0),
        witness_limit: 24576,
        ..Default::default()
    };
    let mut room = [0];
    let result =
        Structured::local_procedures(&p.graph, &p.outputs, &text, &opt, None, &mut room, None);
    assert!(result.is_none());
    assert!(room[0] > 0);
    let (caller, remote) = Structured::array_procedure(&p.graph, &p.outputs, &text, &opt).unwrap();
    assert!(caller.under.is_empty());
    assert_eq!(remote.procedures.len(), 1);
}

#[test]
fn mixed_placement_reports_a_remote_child_with_insufficient_scratch() {
    mixed_retry(pressure_window(false, 24));
}

#[test]
fn mixed_placement_preserves_a_local_child_request() {
    mixed_retry(pressure_window(true, 16));
}

fn mixed_retry(text: String) {
    let p = parse(&text);
    let opt = Options {
        small: true,
        zero_offset: Some(65535),
        remote_frame: Some(0),
        witness_limit: 24576,
        ..Default::default()
    };
    let g = &p.graph;
    let root = p.outputs[0];
    let group = discover::groups(g, root, &opt).remove(0);
    let child = Child::compile(g, group, &opt).unwrap();
    let mut room = [0];
    let result = placement::split(
        &CutCache::new(g, &text, &opt),
        Caller {
            source: g,
            root,
            rewrite: None,
        },
        &[Arc::new(child)],
        &mut room,
    );
    assert!(result.is_none());
    assert!(room[0] > 0);
}

#[test]
fn a_nested_build_in_a_turn_resumes_at_the_source_offset() {
    let text = "U 8\nU 0\neffect Open(0) -\neffect ZeroWords 2 0 1\nU 5\nshlby 4 3\nwadd 5 1\nU 1\n\
        U 3\nU 5\neffect Carry 3 1\nwadd 10 7\neffect Head 10 10\nS 10 0\n\
        effect ZeroWords 12 7 6\neffect Put 14 6 7\neffect HashOver 15 6 7\n\
        effect Peek 16 1\nwadd 17 8\neffect Put 17 1 18\neffect Peek 19 1\nwadd 20 9\neffect Put 20 1 21\n\
        effect Carry 22 11\neffect Next 23 23\neffect Peek 12 1\neffect Return 25 25\neffect Select 12 13 24 26\nO 27\n\
        PROC HELD 1 0 0 8\nPROC HELD 1 1 0 9\nPROC TURN 10 1 17\n";
    let (_, outline) = selected(text, 24576).unwrap();
    let offsets: Vec<_> = outline
        .local
        .lines()
        .filter(|s| s.starts_with("local site "))
        .map(|s| s.split_whitespace().nth(7).unwrap())
        .collect();
    assert_eq!(offsets, ["1", "3"]);
}

#[test]
fn held_calls_after_nested_fill_hash_and_raw_copy_use_source_offsets() {
    let text = "U 8\nU 0\neffect Open(0) -\neffect ZeroWords 2 0 1\nU 5\nshlby 4 3\nwadd 5 1\n\
        U 1\nU 20\neffect ZeroWords 3 7 6\neffect Put 9 6 7\neffect HashOver 10 6 8\n\
        effect PutRaw 11 6 8 1\neffect HashOver 12 6 8\neffect Peek 13 1\n\
        U 3\neffect Put 14 1 15\nU 7\neffect Put 16 1 17\neffect Return 18\nO 19\n\
        PROC ARRAY 3 3 2 14\nPROC HELD 2 0 0 15\nPROC HELD 2 1 0 17\n";
    let (_, outline) = selected(text, 24576).unwrap();
    let sites: Vec<_> = outline
        .local
        .lines()
        .filter(|s| s.starts_with("local site "))
        .map(|s| s.split_whitespace().nth(7).unwrap())
        .collect();
    assert_eq!(sites, ["3", "4"]);

    // Grow.windows omits a trailing run of pokes with no named anchor.
    let tail = text
        .replace("effect Peek 13 1", "U 0")
        .replace("effect Put 14", "effect Put 13")
        .replace("PROC ARRAY 3 3 2 14\n", "");
    assert!(selected(&tail, 24576).is_none());
}

#[test]
fn a_rewritten_caller_keeps_source_intervals_and_literal_parameters() {
    let text = updates(false).replacen("U 3\nU 4", "U 2\nU 4", 1);
    let p = parse(&text);
    let (mid, map, _) = crate::simplify::ordered_modular(&p).unwrap();
    assert!(
        mid.graph
            .nodes
            .iter()
            .filter(|n| matches!(n, FNode::ShlBy(..)))
            .count()
            > p.graph
                .nodes
                .iter()
                .filter(|n| matches!(n, FNode::ShlBy(..)))
                .count()
    );
    let opt = Options {
        small: true,
        zero_offset: Some(65535),
        remote_frame: Some(0),
        witness_limit: 24576,
        ..Default::default()
    };
    let (code, plan, _) = Structured::local_procedures(
        &p.graph,
        &p.outputs,
        &text,
        &opt,
        None,
        &mut [],
        Some((&mid.graph, &map)),
    )
    .unwrap();
    assert_eq!(plan.local, selected(&text, 24576).unwrap().1.local);
    assert_eq!(
        evmrun::World::new(&code.linked()).call(&[]).output,
        run(&text)
    );
}

#[test]
fn mixed_cuts_accumulate_until_the_caller_can_link() {
    use std::fmt::Write;
    let mut text = String::from(
        "U 8\nU 0\neffect Open(0) -\neffect ZeroWords 2 0 1\nU 5\nshlby 4 3\nwadd 5 1\nW 0\n",
    );
    let mut hints = String::new();
    let mut prev = 3;
    for i in 0..4 {
        let id = 8 + 2 * i;
        let table = vec![(U256::MAX - U256::from(i)).to_string(); 700].join(",");
        writeln!(
            text,
            "effect Data({table}) {prev} 7\neffect Put {id} 1 {id}"
        )
        .unwrap();
        writeln!(hints, "PROC ARRAY 3 2 {} {id}", 2 * i).unwrap();
        prev = id + 1;
    }
    text += "U 3\neffect Put 15 1 16\nU 7\neffect Put 17 1 18\neffect Return 19\nO 20\n\
        PROC HELD 2 0 0 16\nPROC HELD 2 1 0 18\n";
    text += &hints;
    let p = parse(&text);
    for small in [false, true] {
        let opt = Options {
            fast: true,
            small,
            zero_offset: Some(16777215),
            witness_limit: 24576,
            remote_frame: Some(0),
            ..Default::default()
        };
        let (_, outline, remote) =
            Structured::local_procedures(&p.graph, &p.outputs, &text, &opt, None, &mut [], None)
                .unwrap();
        let plan = remote.unwrap();
        assert_eq!(plan.procedures.len(), 3);
        assert!(plan.root.len() <= opt.witness_limit);
        assert_eq!(outline.local.matches("local site ").count(), 2);
    }
}

#[test]
fn mixed_cut_rejects_a_read_used_by_the_continuation_before_reserving_it() {
    for escape in [true, false] {
        let result = if escape { 4 } else { 0 };
        let p = parse(&format!(
            "U 8\nU 0\neffect Open(0) -\neffect ZeroWords 2 0 1\n\
            effect Peek 3 1\neffect Put 4 1 4\neffect Return 5 {result}\nO 6\n"
        ));
        let root = p.outputs[0];
        let path = steps::spine(&p.graph, root).unwrap();
        let span = array::Candidate {
            fill: 1,
            start: 2,
            end: 4,
            skip: 0,
            weight: 2,
        };
        assert!(array::ArrayBody::extract(&p.graph, &path, &span).is_some());
        assert_eq!(
            placement::closed_cut(&p.graph, root, &path, &span).is_some(),
            !escape
        );
    }
}

#[test]
fn prior_calldata_reads_cross_the_local_boundary_as_words() {
    let text = "U 8\nU 0\neffect Open(0) -\neffect ZeroWords 2 0 1\nread 1\nU 3\n\
        wadd 4 5\neffect Put 3 1 6\nU 7\nwadd 4 8\neffect Put 7 1 9\n\
        effect Peek 10 1\neffect Return 11 11\nO 12\nPROC HELD 1 0 0 5\nPROC HELD 1 1 0 8\n";
    let held = text.replace(
        "PROC HELD 1 1 0 8",
        "PROC HELD 1 0 1 4\nPROC HELD 1 1 0 8\nPROC HELD 1 1 1 4",
    );
    for text in [text, &held] {
        let (built, outline) = selected(text, 24576).unwrap();
        assert_eq!(outline.calls, 2);
        assert!(!outline.local.contains("read "));
        for n in [0u64, 13, 512] {
            let out = evmrun::World::new(&built.linked()).call(&U256::from(n).to_be_bytes::<32>());
            assert_eq!(out.output, U256::from(n + 7).to_be_bytes::<32>());
        }
    }
}

#[test]
fn reserved_prefix_does_not_consume_the_cut_budget() {
    let mut text = String::from("U 32\nU 0\neffect Open(0) -\neffect ZeroWords 2 0 1\n");
    for prev in 3..23 {
        text += &format!("effect Put {prev} 1 0\n");
    }
    text += "effect Return 23\nO 24\nPROC ARRAY 3 20\n";
    let p = parse(&text);
    let path = steps::spine(&p.graph, p.outputs[0]).unwrap();
    let cuts = array::outside_sites(&p.graph, &path, &text, &[(4, 19)]);
    assert!(cuts
        .iter()
        .any(|c| c.skip == 16 && path[c.start].id == 20 && path[c.end - 1].id == 23));
    assert!(cuts.iter().all(|c| path[c.start].id > 19));
}

#[test]
fn deployment_prices_the_remaining_turns_at_their_own_frequencies() {
    let mut frame = two_calls();
    frame.whole.turns = vec![17, 11];
    frame.whole.visits = vec![4, 24];
    assert_eq!(frame.deployment_gas(), frame.gas + 4 * 17 + 24 * 11);
    frame.whole.visits[1] = u64::MAX;
    assert_eq!(frame.deployment_gas(), u64::MAX);
}
