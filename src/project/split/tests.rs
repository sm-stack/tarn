use super::*;
use super::{expansion::reserve, graph::indirect_reads, search::{MAX_VISITS,TOP}};

fn push(code: &mut Vec<u8>, v: usize) {
    code.push(0x61);
    code.extend(u16::try_from(v).unwrap().to_be_bytes());
}

/// A frame that takes an array and gives it back.
fn transform(id: usize) -> Frame {
    Frame { id, transform: true, lo: Some(0), inputs: 1, ..Frame::default() }
}

#[test]
fn array_stub_round_trips_payload() {
    for n in [0, 1, 8, 64] {
        let data: Vec<u8> = (0..32 * n).map(|i| i as u8).collect();
        // Install the source at zero. Pass scratch, count, base and return PC.
        let mut code = evmrun::from_hex("365f5f37");
        push(&mut code, 2048);
        push(&mut code, n);
        code.push(0x5f);
        let ret = code.len() + 7;
        push(&mut code, ret);
        push(&mut code, ret + 4);
        code.extend([0x56, 0x5b, 0x36, 0x5f, 0xf3]);
        assert_eq!(code.len(), ret + 4);
        stub(&mut code, &transform(1), PROXY.as_slice()).unwrap();
        let mut world = evmrun::World::new(&code);
        // Echo the payload following the two header words.
        world.deploy(PROXY, &evmrun::from_hex("6020356020028060405f375ff3"));
        let (out, trace) = world.profile(&data);
        assert!(out.error.is_none(), "{:?}", out.error);
        assert_eq!(out.output, data);
        // The destination may also incur memory expansion.
        assert!(trace.ops["MCOPY"].0 >= 3 + 3 * n as u64);
        assert_eq!(trace.ops["MCOPY"].1, 1);
    }
}

#[test]
fn only_reachable_calldata_taints_a_caller() {
    let graph = tarn::graph::parse("B\nW 0\nN 0\nB\nU 1\nN 0\nB\nxcall 1 w 0 |\nN 0\nB\nxcall 0 w 0 |\nN 0\nB\nxcall 3 w 0 |\nN 0\nU 0\nO 0\n");
    assert_eq!(indirect_reads(&graph, &[0, 1, 2, 3, 4]).unwrap(), [false, false, false, true, true]);
}

#[test]
fn a_full_main_preserves_satellite_headroom() {
    let mut room = [1, 15, 5];
    let mut spare = 10;
    assert!(!reserve(&mut room, &mut spare, [0, 1].into_iter(), 3));
    assert!(reserve(&mut room, &mut spare, [1].into_iter(), 15));
    assert!(reserve(&mut room, &mut spare, [2].into_iter(), 12));
    assert_eq!((room, spare), ([1, 0, 0], 3));
}

#[test]
fn array_frame_names_skip_counted_bodies() {
    let graph = tarn::graph::parse("B\nWV 0\nN 0\nB\nAV 0\nU 0\naget 0 1\nN 2 1\nU 2\nU 0\nanew 0 1\nxcall 1 w 0 | 2\nO 3\n");
    assert_eq!(array_names(&graph, &["read"]), ["-", "read"]);
}

fn star(limit: usize, cap: usize) -> Graph {
    Graph {
        nodes: (0..4)
            .map(|i| Frame {
                name: format!("f{i}"),
                id: i,
                inputs: 1,
                outputs: 1,
                end: 100,
                work: 10,
                ..Default::default()
            })
            .collect(),
        edges: [1, 8, 1]
            .into_iter()
            .enumerate()
            .map(|(i, calls)| Edge {
                from: 0,
                to: i + 1,
                pc: i,
                calls,
                floor: 1,
                cases: vec![],
            })
            .collect(),
        jumps: vec![],
        limit,
        cap,
        contracts: 8,
    }
}

#[test]
fn expanding_a_pinned_hot_caller_moves_a_cold_sibling() {
    let mut g = star(440, 50);
    g.nodes[1].end = 240;
    g.nodes[2].local = true;
    g.nodes[3].end = 150;
    g.contracts = 2;
    assert!(g.feasible(&[0, 1, 0, 0]));
    // An inlined body grows the pinned caller by 90 bytes. The
    // siblings together would need 461 bytes including dispatch.
    g.nodes[2].end += 90;
    assert!(g.plan().is_err());
    g.contracts = 3;
    let p = g.plan().unwrap();
    assert_eq!(p[0], p[2]);
    assert_ne!(p[0], p[3]);
    assert_ne!(p[1], p[3]);
    assert!(g.feasible(&p));
}

#[test]
fn deployment_must_be_recovered_over_the_expected_calls() {
    let layout = |price, count: u64| Partition {
        price,
        deploy: 100_000 + count * 75_000,
        bundle: Bundle {
            main: Module { bytes: 400, ..Default::default() },
            satellites: (0..count).map(|_| Module { bytes: 200, ..Default::default() }).collect(),
            monolithic_bytes: 600,
            warnings: vec![],
        },
        plans: vec![],
        joint: None,
        hot: vec![],
        expand: vec![],
        exclusive: BTreeMap::new(),
        leaf_cost: BTreeMap::new(),
        hits: BTreeMap::new(),
    };
    let compact = layout(10_000, 1);
    let expanded = layout(9_000, 2);
    assert!(!expanded.beats(&compact, 1, 1));
    assert!(expanded.beats(&compact, 100, 1));
    assert!(!expanded.beats(&compact, 100, 2));
    assert!(compact.beats(&expanded, 1, 1));
}

#[test]
fn placement_expands_across_bins_up_to_the_contract_budget() {
    use tarn::graph::FNode;
    let mut src = tarn::graph::parse("B\nWV 0\nwmul 0 0\nN 1\nW 4\nwcall 0 0 0\nO 1\n");
    let mut g = star(500, 50);
    g.nodes[1].id = 0;
    for (e, (from, hits)) in g.edges.iter_mut().zip([(2, 50), (2, 30), (3, 0)]) {
        e.to = 1;
        e.from = from;
        e.calls = hits;
        e.floor = if from == 3 { 64 } else { 1 };
    }
    let mut bundle = Bundle {
        main: Module {
            functions: vec!["f2".into()],
            bytes: 300,
            ..Default::default()
        },
        satellites: vec![Module {
            functions: vec!["f3".into()],
            bytes: 400,
            ..Default::default()
        }],
        monolithic_bytes: 650,
        warnings: vec![],
    };
    let mut settings = Settings {
        max_module_bytes: Some(500),
        ..Default::default()
    };
    assert_eq!(g.expansion_plans(&src, &bundle, &settings, true), ["f1@f2"]);
    assert_eq!(
        g.expansion_plans(&src, &bundle, &settings, false),
        ["f1@f3"]
    );
    // A third bin can absorb satellite overflow. It does not create
    // space in Main, and a full Main must not block the other caller.
    settings.max_module_bytes = Some(400);
    assert!(g.expansion_plans(&src, &bundle, &settings, true).is_empty());
    assert_eq!(g.expansion_plans(&src, &bundle, &settings, false), ["f1@f3"]);
    // Moving a cold frame pays for a paired expansion in Main.
    bundle.main.functions.push("f3".into());
    bundle.satellites[0].functions.clear();
    g.nodes[1].end = 180;
    g.nodes[3].end = 210;
    // The paired expansion costs 360 bytes, beyond the net credit.
    assert!(g.expansion_plans(&src, &bundle, &settings, true).is_empty());
    g.nodes[1].end = 100;
    g.nodes[3].end = 200;
    assert_eq!(g.expansion_plans(&src, &bundle, &settings, true), ["f1@f2"]);
    settings.max_contracts = Some(2);
    assert!(g.expansion_plans(&src, &bundle, &settings, true).is_empty());
    settings.max_contracts = None;
    bundle.main.functions.truncate(1);
    bundle.satellites[0].functions.push("f3".into());
    g.nodes[3].end = 100;
    std::mem::swap(&mut bundle.main, &mut bundle.satellites[0]);
    assert_eq!(g.expansion_plans(&src, &bundle, &settings, true), ["f1@f2"]);
    settings.max_contracts = Some(2);
    assert!(g.expansion_plans(&src, &bundle, &settings, true).is_empty());
    settings = Settings::default();
    g.nodes[1].inputs = 6;
    assert!(g.expansion_plans(&src, &bundle, &settings, true).is_empty());
    g.nodes[1].inputs = 2;
    src.bodies[0].graph.nodes.push(FNode::AVar(0));
    assert!(g.expansion_plans(&src, &bundle, &settings, true).is_empty());
    g.edges.extend_from_within(0..2);
    src.bodies[0].graph.nodes = vec![FNode::WVar(0); 49];
    assert_eq!(g.expansion_plans(&src, &bundle, &settings, true), ["f1@f2"]);
    assert_eq!(settings.contracts(200), 8);
    assert!(toml::from_str::<Settings>("max_contracts = 0")
        .unwrap()
        .validate()
        .is_err());
    assert!(Settings::default().auto_inline());
    assert!(!toml::from_str::<Settings>("inline = \"never\"")
        .unwrap()
        .auto_inline());
    assert!(toml::from_str::<Settings>("inline = \"sometimes\"").is_err());
}

#[test]
fn quotient_order_rejects_cycles_and_counts_replicas_once_per_caller_bin() {
    let mut g = star(500, 30);
    g.edges[1].from = 1;
    g.edges[2].from = 2;
    assert_eq!(g.ordered(vec![0, 2, 1, 1]), Some(vec![0, 1, 2, 2]));
    assert_eq!(g.ordered(vec![0, 1, 2, 1]), None);
    assert_eq!(g.contract_paths(&[0, 1, 2, 3], 1, 3), vec![0, 1, 1, 1]);
    assert_eq!(g.contract_paths(&[0, 1, 2, 1], 1, 1), vec![0, 1, 1, 1]);
    assert_eq!(g.ordered(vec![0, 1, 0, 2]), None);
    g.contracts = 2;
    assert!(!g.feasible(&[0, 1, 2, 2]));
    g.edges.push(Edge {
        from: 0,
        ..g.edges[2].clone()
    });
    g.edges.push(g.edges.last().unwrap().clone());
    assert!(g.replicate_leaves());
    let p = [0, 0, 1, 1];
    assert!(g.feasible(&p));
    g.cap = 29;
    assert!(!g.feasible(&p));
}

#[test]
fn bounded_search_matches_exhaustive_unlabelled_top_three() {
    let mut g = star(405, 20);
    g.nodes.push(Frame {
        end: 81,
        work: 6,
        ..g.nodes[1].clone()
    });
    g.edges.push(Edge {
        to: 4,
        calls: 2,
        ..g.edges[0].clone()
    });
    let mut all = BTreeSet::new();
    // Deliberately enumerate labelled placements, including duplicates.
    for mut code in 0..5usize.pow(4) {
        let mut p = vec![0];
        for _ in 1..5 {
            p.push(code % 5);
            code /= 5;
        }
        let p = normalize(p);
        if g.feasible(&p) {
            all.insert((g.score(&p), p));
        }
    }
    let mut by_count = g.search_counts(true).unwrap();
    for count in 2..=5 {
        let expected = all.iter()
            .filter(|((_, satellites), _)| *satellites + 1 == count)
            .take(TOP)
            .cloned()
            .collect::<Vec<_>>();
        assert_eq!(by_count.take(count), expected);
    }
    let mut exact = Search::default();
    exact.visit(&g, &[0, 1, 2, 3, 4], &mut [0; 5], 1, 0);
    assert!(!exact.capped && exact.visits < MAX_VISITS);
    assert_eq!(exact.best, all.into_iter().take(TOP).collect::<Vec<_>>());
    assert_eq!(exact.best.len(), TOP);
    assert_eq!(exact.best, g.search().unwrap().best);
    exact.visits = MAX_VISITS;
    exact.visit(&g, &[0, 1, 2, 3, 4], &mut [0; 5], 1, 0);
    assert!(exact.capped);
}

#[test]
fn four_seeds_refine_and_retain_distinct_large_candidates() {
    let mut g = star(2000, 50);
    for i in 4..16 {
        g.nodes.push(Frame {
            id: i,
            end: 100 + i,
            ..g.nodes[1].clone()
        });
        g.edges.push(Edge {
            to: i,
            calls: i as u64,
            ..g.edges[0].clone()
        });
    }
    let order: Vec<_> = (0..16).collect();
    let seeds: Vec<_> = (0..4).map(|s| g.seed(s, &order).unwrap()).collect();
    let search = g.search().unwrap();
    assert_eq!(search.visits, 0);
    assert_eq!(search.best.len(), TOP);
    assert!(search.best.windows(2).all(|a| a[0] < a[1]));
    assert!(search.best[0].0 < g.score(&seeds[1]));
    assert!(g.score(&g.refine(seeds[1].clone())) < g.score(&seeds[1]));
    assert_eq!(search.best, g.search().unwrap().best);

    // With five frames per module, counts below four cannot fit.
    // Even when all seeds pack tightly, a larger budget must get a trial.
    g.contracts = 12;
    let mut automatic = g.search_counts(true).unwrap();
    assert!(automatic.take(2).is_empty());
    assert!(automatic.take(3).is_empty());
    for count in 4..=12 {
        let cuts = automatic.take(count);
        assert!(!cuts.is_empty() && cuts.len() <= TOP);
        for (_, plan) in cuts {
            assert_eq!(plan.iter().max().unwrap() + 1, count);
            assert!(g.feasible(&plan));
            automatic.grow(&g, &plan, count);
        }
    }
    assert!(automatic.take(13).is_empty());
}

#[test]
fn uncovered_nested_edge_keeps_its_static_floor() {
    let mut g = star(330, 20);
    g.edges[0].calls = 0;
    g.edges[0].floor = loop_floor(2);
    assert_eq!(loop_floor(0), 1);
    assert_eq!(loop_floor(1), 8);
    assert_eq!(loop_floor(2), 64);
    assert_eq!(g.plan().unwrap(), [0, 0, 1, 1]);
}

#[test]
fn charge_cold_per_account_per_case_and_copy_per_word() {
    let mut g = star(2000, 100);
    g.edges[0].cases = vec![(0, 1)];
    g.edges[2].cases = vec![(0, 1)];
    let p = [0, 1, 0, 1];
    let dense = 105 + 15 + 18 + memory(1);
    assert_eq!(g.score(&p).0, 2600 + 100 + 2 * dense + 24 + memory(130));
    assert_eq!(g.score(&[0, 1, 0, 2]).0, g.score(&p).0 + 2500 - 24);
    g.edges[2].cases = vec![(1, 1)];
    assert_eq!(g.score(&p).0, 2 * (2600 + dense + memory(130)) + 24);
    let f = &mut g.nodes[1];
    f.lo = Some(64);
    f.transform = true;
    f.array_words = 512;
    assert_eq!(
        g.score(&[0, 1, 0, 0]).0,
        2600 + 213 + 6 * 512 + memory(514) + memory(516)
    );
    assert_eq!(memory(512), 2048);
}

#[test]
fn relocates_last_frame_beyond_64k_only_inside_its_module() {
    let mut g = star(22500, 100);
    let mut code = vec![0; 72000];
    for (i, f) in g.nodes.iter_mut().enumerate() {
        f.start = 18000 * i;
        f.end = f.start + 18000;
        f.relative = true;
        let at = f.end - 10;
        g.jumps.push(at);
        patch(&mut code, at, 17999);
        code[f.end - 1] = 0x5b;
    }
    for (i, e) in g.edges.iter_mut().enumerate() {
        e.pc = 4 * i + 3;
    }
    let b = g.link(&code, &g.plan().unwrap()).unwrap();
    assert_eq!(b.satellites.len(), 3);
    for m in &b.satellites {
        let pc = m.code.len() - 10;
        assert!(m.code.len() <= 22500);
        assert_eq!(
            usize::from(u16::from_be_bytes([m.code[pc], m.code[pc + 1]])),
            m.code.len() - 1
        );
    }
}

#[test]
fn hot_loop_stays_local_and_ties_are_stable() {
    let g = star(330, 20);
    let p = g.plan().unwrap();
    assert_eq!(p, [0, 1, 0, 1]);
    assert_eq!(p, g.plan().unwrap());
    assert!(!g.feasible(&[0, 0, 0, 1]));
    assert!(!star(329, 20).feasible(&p));
    assert!(!star(330, 19).feasible(&p));
}

#[test]
fn several_small_helpers_can_make_room_for_the_last_stub() {
    let mut g = star(205, 30);
    g.nodes[1].end = 20;
    g.nodes[2].end = 20;
    assert_eq!(g.plan().unwrap(), [0, 0, 0, 1]);
}

#[test]
fn kl_swaps_full_bins_and_respects_uncuttable_calls() {
    let mut g = star(330, 20);
    let before = vec![0, 0, 1, 1];
    let after = g.refine(before.clone());
    assert!(g.score(&after) < g.score(&before));
    assert_eq!(after, [0, 1, 0, 1]);
    g.nodes[1].local = true;
    assert_eq!(g.plan().unwrap(), before);
}

#[test]
fn never_uses_the_protocol_limit_and_atomic_frames_are_diagnosed() {
    let never: Settings = toml::from_str("split = 'never'\nmax_module_bytes = 100").unwrap();
    assert!(!never
        .exceeds(Path::new("code"), &vec![0; CODE_LIMIT])
        .unwrap());
    assert!(never
        .allow_split(CODE_LIMIT + 1)
        .unwrap_err()
        .to_string()
        .contains("EIP-170"));
    let mut g = star(CODE_LIMIT, 100);
    g.nodes[2].end = CODE_LIMIT + 1;
    assert!(g.plan().unwrap_err().to_string().contains("f2"));
    assert_eq!(weight(&[0x61, 0xfa, 0x00, 0x5b]), 2);
}

#[test]
fn embedded_data_only_counts_towards_bytes() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("code");
    fs::write(path.with_extension("reloc"), "[3, [], [], []]").unwrap();
    let mut settings: Settings = toml::from_str("max_proof_weight = 1").unwrap();
    let code = [0x61, 0, 0, 0xfa, 0x56];
    assert!(!settings.exceeds(&path, &code).unwrap());
    settings.max_module_bytes = Some(4);
    assert!(settings.exceeds(&path, &code).unwrap());
}

#[test]
fn dense_dispatch_reads_two_raw_words_and_rejects_an_unknown_id() {
    // Runtime of the local frame returns both inputs unchanged.
    let g = Graph {
        nodes: vec![
            Frame {
                end: 3,
                ..Default::default()
            },
            Frame {
                id: 42,
                start: 3,
                end: 5,
                inputs: 2,
                outputs: 2,
                ..Default::default()
            },
        ],
        edges: vec![Edge {
            from: 0,
            to: 1,
            pc: 2,
            calls: 1,
            floor: 1,
            cases: vec![],
        }],
        jumps: vec![],
        limit: 512,
        cap: 100,
        contracts: 8,
    };
    let b = g.link(&[0x61, 0, 0, 0x5b, 0x56], &[0, 1]).unwrap();
    let sat = evmrun::World::new(&b.satellites[0].code);
    let mut data = [0; 96];
    data[31] = 42;
    data[63] = 11;
    data[95] = 7;
    assert_eq!(sat.call(&data).output, data[32..]);
    data[31] = 43;
    assert!(sat.call(&data).reverted);
}

#[test]
fn profiled_turns_use_all_batches_and_tightest_owner() {
    // Repeated names must not confuse ownership. The middle body lives
    // in two frames and is constrained by the smaller satellite slack.
    let mut source =
        tarn::graph::parse("B\nWV 0\nU 1\nwadd 0 1\nN 2\nW 4\nU 4\nWL 0 1 0 0\nO 2\n");
    let body = source.bodies[0].clone();
    let mut g = star(CODE_LIMIT, 100);
    g.nodes.truncate(2);
    g.nodes[1].id = 9;
    for i in 1..9 {
        source.bodies.push(body.clone());
        let mut turn = source.graph.loops[0].clone();
        turn.body = i;
        source.graph.loops.push(turn);
    }
    let mut shared = body;
    shared.graph.loops.push(source.graph.loops[4].clone());
    source.bodies.push(shared);
    let mut bundle = Bundle {
        main: Module {
            bytes: 100,
            ranges: vec![(0, 100, 0)],
            ..Default::default()
        },
        satellites: vec![Module {
            bytes: CODE_LIMIT - 120,
            ranges: vec![(0, 100, 1)],
            ..Default::default()
        }],
        monolithic_bytes: CODE_LIMIT + 1,
        warnings: vec![],
    };
    let batches = g.loop_batches(&source, &bundle, &[0]);
    assert_eq!(
        batches
            .iter()
            .flat_map(|b| b.bodies.clone())
            .collect::<Vec<_>>(),
        (0..8).collect::<Vec<_>>()
    );
    assert_eq!(batches[0].budget, 4608);
    assert_eq!(
        batches
            .iter()
            .find(|b| b.bodies.contains(&4))
            .unwrap()
            .budget,
        120
    );
    bundle.satellites[0].bytes = CODE_LIMIT;
    source.bodies[2].requires.push((0, vec![], vec![]));
    let selected: Vec<_> = g
        .loop_batches(&source, &bundle, &[0])
        .into_iter()
        .flat_map(|b| b.bodies)
        .collect();
    assert_eq!(selected, [0, 1, 3, 5, 6, 7, 8]);
}

#[test]
fn small_guard_and_counted_helper_require_a_bounded_source_trial() {
    let mut source = tarn::graph::parse(
        "B\nWV 0\nU 1\nwadd 0 1\nN 2\nB\nWV 0\nU 4\nWL 0 1 0 0\nN 2\nW 4\nwcall 1 0 0\nO 1\n",
    );
    let mut g = star(400, 40);
    g.edges.truncate(1);
    g.edges[0].from = 2;
    g.edges[0].calls = 8;
    let mut bundle = Bundle {
        main: Module {
            functions: vec!["f2".into()],
            bytes: 300,
            ..Default::default()
        },
        satellites: vec![Module {
            functions: vec!["f1".into()],
            ..Default::default()
        }],
        monolithic_bytes: 500,
        warnings: vec![],
    };
    let plans = |g: &Graph, source: &tarn::graph::Parsed, bundle: &Bundle| {
        g.expansion_plans(source, bundle, &Settings::default(), true)
    };
    assert_eq!(plans(&g, &source, &bundle), ["f1@f2"]);
    bundle.main.bytes += 1;
    assert!(plans(&g, &source, &bundle).is_empty());
    bundle.main.bytes -= 1;
    source.bodies[0].stop = Some(0);
    assert!(plans(&g, &source, &bundle).is_empty());
    source.bodies[0].stop = None;
    source.bodies[0].requires.push((0, vec![], vec![]));
    assert!(plans(&g, &source, &bundle).is_empty());
    g.nodes[1].id = 0;
    assert!(plans(&g, &source, &bundle).is_empty());
    g.nodes[1].local = true;
    bundle.main.functions.push("f1".into());
    bundle.satellites[0].functions.clear();
    assert_eq!(plans(&g, &source, &bundle), ["f1@f2"]);
    source.bodies[0].requires[0].1.push(1);
    assert!(plans(&g, &source, &bundle).is_empty());
}

#[test]
fn scalar_boundary_cost_matches_revm_for_repeated_calls() {
    // Call an identity FN twice with fresh caller memory. The trailing
    // STOP leaves both results on the stack in the two layouts.
    let mut code = vec![];
    let mut g = star(CODE_LIMIT, 100);
    g.nodes.truncate(2);
    g.edges.truncate(2);
    for e in &mut g.edges {
        push(&mut code, 42);
        let resume = code.len() + 7;
        push(&mut code, resume);
        push(&mut code, 0);
        e.pc = code.len();
        e.to = 1;
        e.calls = 1;
        e.floor = 8;
        e.cases = vec![(0, 1)];
        code.extend([0x56, 0x5b]);
    }
    code.push(0);
    let start = code.len();
    for e in &g.edges {
        patch(&mut code, e.pc - 2, start);
    }
    g.nodes[0].end = start;
    g.nodes[1].start = start;
    code.extend([0x5b, 0x56]);
    g.nodes[1].end = code.len();
    let bundle = g.link(&code, &[0, 1]).unwrap();
    let mut world = evmrun::World::new(&bundle.main.code);
    bundle.install(&mut world).unwrap();
    let direct = evmrun::World::new(&code).call(&[]);
    let remote = world.call(&[]);
    assert!(direct.error.is_none() && remote.error.is_none());
    assert_eq!(g.score(&[0, 1]).0, u128::from(remote.gas - direct.gas));
}

#[test]
fn automatic_frames_require_opt_in_and_respect_explicit_lists() {
    let policy = |text| {
        let s = toml::from_str::<Settings>(text).unwrap();
        s.frame_set().json()
    };
    assert_eq!(policy(""), "[]");
    assert_eq!(policy("split = 'never'"), "[]");
    assert_eq!(policy("frames = 'auto'"), "null");
    assert_eq!(policy("split = 'auto'"), "null");
    assert_eq!(policy("split = 'auto'\nframes = []"), "[]");
    assert_eq!(policy("split = 'auto'\nframes = ['A.f']"), r#"["A.f"]"#);
    assert!(toml::from_str::<Settings>("frames = 'other'").is_err());
    assert!(toml::from_str::<Settings>("frame = 'auto'").is_err());
}

#[test]
fn automatic_search_keeps_shortlists_for_each_contract_count() {
    let settings = Settings::default();
    assert_eq!(settings.contracts(999), 8);
    assert_eq!(settings.contracts(1_000), 12);
    let fixed = toml::from_str::<Settings>("max_contracts = 2").unwrap();
    assert_eq!(fixed.contracts(100_000), 2);
    let g = star(400, 30);
    let mut search = g.search_counts(true).unwrap();
    for count in 2..=4 {
        let cuts = search.take(count);
        assert!(!cuts.is_empty() && cuts.len() <= TOP);
        for (_, plan) in cuts {
            assert_eq!(plan.iter().max().unwrap() + 1, count);
            assert!(g.feasible(&plan));
        }
    }
    assert!(search.take(5).is_empty());
}

#[test]
fn deployment_is_amortized_over_weighted_invocations() {
    assert_eq!(objective(700, 40, 100, 3), 6_100);
    assert_eq!(objective(700, 40, 0, 0), 700);
    assert_eq!(objective(700, u128::MAX, 2, 1), u128::MAX);
}

#[test]
fn hot_frames_use_the_full_backend_capacity_in_profile_order() {
    let mut g = star(400, 30);
    g.nodes.resize(20, Frame::default());
    for (i, frame) in g.nodes.iter_mut().enumerate() {
        frame.id = 2 * i;
    }
    let mut gas = (0..20).collect::<Vec<_>>();
    gas[0] = 100;
    let hot = g.hot_frames(&g.ranked(&gas));
    assert_eq!(hot.len(), 16);
    assert_eq!(hot[0], usize::MAX);
    assert_eq!(hot[1..], (5..20).rev().map(|i| 2 * i).collect::<Vec<_>>());
}

#[test]
fn scalar_stubs_check_the_entire_caller_before_emitting() {
    let mut code = vec![0x5b];
    let mut f = Frame { inputs: 1, outputs: 1, caller_end: SCRATCH + 1, ..Frame::default() };
    assert!(stub(&mut code, &f, PROXY.as_slice()).unwrap_err().to_string().contains("overlaps"));
    assert_eq!(code, [0x5b]);
    f.caller_end = SCRATCH;
    let pc = stub(&mut code, &f, PROXY.as_slice()).unwrap();
    assert_eq!(code[pc], 0xfa);
}

#[test]
fn scalar_frame_headers_preserve_hash_landing_and_caller_bound() {
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("code");
    let graph = tarn::graph::parse("B\nWV 0\nN 0\nW 0\nwcall 0 0 0\nO 1\n");
    let read = || frames(&path, &[0x5b; 8], "mix", &Settings::default(), &graph, 200);
    fs::write(path.with_extension("reloc"), "[8,[],[[1,0]],[]]").unwrap();
    fs::write(path.with_extension("facts"), "B 0\n").unwrap();
    fs::write(path.with_extension("plan"), "FN 0 4 1 0 64 65536 32\nRET 0 :\n").unwrap();
    fs::write(path.with_extension("gas"), "gas 100\n").unwrap();
    assert!(read().is_err());
    fs::write(path.with_extension("gas"), "gas 100\ncaller_end 128\n").unwrap();
    let g = read().unwrap();
    let frame = &g.nodes[1];
    assert_eq!(frame.caller_end, 128);
    assert_eq!(frame.landing, Some([64, 65536, 32]));
    assert!(frame.local);
    assert!(!g.feasible(&[0, 1]));
    assert!(stub(&mut vec![], frame, PROXY.as_slice()).is_err());
    fs::write(path.with_extension("plan"), "FN 0 4 1 0 64 65536\n").unwrap();
    assert!(read().is_err());
}

#[test]
fn invalid_stub_offsets_and_widths_are_rejected() {
    let addr = PROXY.as_slice();
    let mut code = vec![0; 65535];
    // The PC past the call, and an id that is no PC.
    let said = |code: &mut Vec<u8>, f: &Frame| stub(code, f, addr).unwrap_err().to_string();
    assert!(said(&mut code, &transform(7)).contains("in the stub of frame 7 exceeds PUSH2"));
    assert!(said(&mut vec![], &transform(65536)).contains("65536 in the stub of frame 65536 exceeds PUSH2"));
    let bare = Frame { lo: None, ..transform(3) };
    assert!(said(&mut vec![], &bare).contains("frame 3 takes an array and has no region"));
    assert!(stub(&mut vec![], &transform(0), &addr[..19]).is_err());
    assert!(!patch(&mut code, usize::MAX, 1));
    assert!(!patch(&mut code, 0, 65536));
    for frame in [
        Frame { id: 65536, ..Default::default() },
        Frame { lo: Some(65536), inputs: 1, ..Default::default() },
        Frame { lo: Some(32), inputs: 17, ..Default::default() },
        Frame { inputs: 1022, ..Default::default() },
        Frame { inputs: usize::MAX, ..Default::default() },
        Frame { outputs: usize::MAX, ..Default::default() },
        Frame { slice_words: usize::MAX, ..Default::default() },
    ] {
        assert!(stub(&mut vec![], &frame, addr).is_err());
    }
}

/// A Main that asks one satellite for its word and returns it.
fn relay(word: u8) -> Bundle {
    let code = evmrun::from_hex(&format!("60{word:02x}5f5260205ff3"));
    let at = create2_address(PROXY, &[0; 32], &init_code(&code).unwrap());
    let main = evmrun::from_hex(&format!("60205f5f5f73{}5afa5060205ff3", to_hex(at.as_slice())));
    Bundle {
        monolithic_bytes: 0,
        main: Module { code: main, ..Default::default() },
        satellites: vec![Module { code, ..Default::default() }],
        warnings: vec![],
    }
}

fn starved() -> Bundle {
    Bundle { main: Module { code: evmrun::from_hex("5b5f56"), ..Default::default() }, ..relay(0) }
}

#[test]
fn one_wrong_cut_fails_a_split_pilot() {
    // Arrange: only the first cut is wrong, and the next would hide it.
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("code");
    let cases = || [toml::from_str::<Case>("name = 'word'\nreturns = [7]").unwrap()];
    let search = |cuts: Vec<Bundle>, cases: &[Case]| {
        let mut failure = None;
        let cuts = cuts.into_iter().map(|cut| (vec![0, 1], Ok(cut)));
        let found = pilot(&path, cuts, cases.iter(), "entry", &mut failure);
        (found.map(|b| b.is_some()).map_err(|e| e.to_string()), failure)
    };

    // Act: the cases know the right answer from another runtime.
    let known = cases();
    assert_eq!(search(vec![relay(7)], &known).0, Ok(true));
    let (wrong, _) = search(vec![relay(8), relay(7)], &known);
    let priced = cut_gas(&path, &relay(8), &known).err().map(|e| e.to_string());
    let (dry, why) = search(vec![starved(), relay(7)], &cases());

    // Assert
    for error in [wrong.unwrap_err(), priced.unwrap()] {
        let found = fatal(&error).expect("a miscompile");
        assert_eq!(found.kind(), optimize::TrialFailure::Miscompile, "{error}");
        assert!(found.to_string().contains("word: "), "{error}");
    }
    assert_eq!(fs::read_to_string(temp.path().join("cut.sat_0.hex")).unwrap(), "60085f5260205ff3");
    // Want of gas is no wrong answer: the next cut is tried.
    assert_eq!(dry, Ok(true));
    let why = why.unwrap();
    assert!(why.contains("OutOfGas") && optimize::is_open(&why, "starved"), "{why}");
    assert!(cut_gas(&path, &starved(), &cases()).unwrap().is_err());
    assert!(cut_gas(&path, &relay(7), &cases()).unwrap().is_ok());
}

/// A Main that calls each of `frames` so many times and returns 7. A frame
/// gives its word back.
fn callers(frames: &[usize]) -> (Vec<u8>, Graph) {
    let mut code = vec![];
    let mut g = star(CODE_LIMIT, 1000);
    g.edges.clear();
    g.nodes.resize(1 + frames.len(), g.nodes[1].clone());
    for (i, &calls) in frames.iter().enumerate() {
        for _ in 0..calls {
            push(&mut code, 42);
            let resume = code.len() + 7;
            push(&mut code, resume);
            push(&mut code, 0);
            g.edges.push(Edge { from: 0, to: i + 1, pc: code.len(), calls: 0, floor: 1, cases: vec![] });
            code.extend([0x56, 0x5b, 0x50]);
        }
    }
    code.extend(evmrun::from_hex("60075f5260205ff3"));
    g.nodes[0].end = code.len();
    for (i, f) in g.nodes.iter_mut().enumerate().skip(1) {
        (f.id, f.name, f.start) = (i, format!("f{i}"), code.len());
        code.extend([0x5b, 0x56]);
        f.end = code.len();
    }
    for e in &g.edges {
        patch(&mut code, e.pc - 2, g.nodes[e.to].start);
    }
    (code, g)
}

#[test]
fn a_pilot_past_the_shortlist_is_checked_and_wins() {
    // Arrange: the first two frames cannot leave Main, which the linker alone
    // finds out. Without counts they seem the dearest to move.
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("code");
    let cases = [toml::from_str::<Case>("name = 'word'\nreturns = [7]").unwrap()];
    let (code, mut g) = callers(&[1, 1, 3]);
    g.contracts = 2;
    for e in g.edges.iter_mut().filter(|e| e.to < 3) {
        g.nodes[e.to].landing = Some([0, 32, 1]);
        e.floor = 8;
    }
    let cuts = g.search_counts(false).unwrap().best;
    let mut failure = None;
    let cuts = cuts.iter().map(|(_, cut)| (cut.clone(), g.link(&code, cut)));
    let (cut, _) = pilot(&path, cuts, cases.iter(), "entry", &mut failure).unwrap().unwrap();
    assert_eq!((&cut[..], &failure), (&[0, 0, 0, 1][..], &None));

    // Act: each call ran once, so now the first two are the cheapest to move.
    for e in &mut g.edges {
        (e.calls, e.cases) = (1, vec![(0, 1)]);
    }
    let search = |pilot: Option<&[usize]>| {
        let mut search = g.search_counts(true).unwrap();
        search.offer(&g, cut.clone());
        let mut tried = vec![];
        let found = cheapest(&mut [(g.clone(), search)], pilot, true, |_, g, _, plan| {
            tried.push(plan.to_vec());
            let passed = g.passes(&path, &code, plan, &[], &cases)?;
            Ok(passed.map(|(bundle, gas)| ((gas, gas, bundle.satellites.len()), (plan.to_vec(), bundle))))
        });
        (found.map(|((plan, bundle), _)| (plan, bundle)).map_err(|e| e.to_string()), tried)
    };
    let (lost, shortlist) = search(None);
    let (found, tried) = search(Some(&cut));

    // Assert: the shortlist alone has no cut that passes.
    assert_eq!(shortlist.len(), TOP);
    assert!(shortlist.iter().all(|plan| plan[1] + plan[2] > 0), "{shortlist:?}");
    let why = lost.err().unwrap();
    assert!(settled(&why) && why.contains("hash landing requires a local frame"), "{why}");
    assert_eq!((&tried[..TOP], &tried[TOP..]), (&shortlist[..], std::slice::from_ref(&cut)));
    let (plan, bundle) = found.unwrap();
    assert_eq!((plan, bundle.satellites.len()), (cut, 1));
    assert_eq!(bundle.satellites[0].functions, ["f3"]);
}

#[test]
fn only_a_refusal_of_a_cut_lets_the_next_one_be_tried() {
    let (code, g) = callers(&[1, 1]);
    let search = |answers: Vec<Result<u128>>| {
        let mut answers = answers.into_iter();
        let mut tried = 0;
        let found = cheapest(&mut [(g.clone(), g.search_counts(true).unwrap())], None, true, |_, _, _, plan| {
            tried += 1;
            let gas = answers.next().unwrap_or(Ok(100 - tried));
            Ok(checked(gas)?.map(|gas| ((gas, gas, 1), plan.to_vec())))
        });
        (found.map(drop).map_err(|e| e.to_string()), tried)
    };
    let said = |kind| optimize::TrialDiagnostic::new(kind, "workload", "output", "said".into()).wire();
    use optimize::TrialFailure::*;

    let all = search(vec![]).1;
    assert!(all > 1);
    for kind in [Refused, Budget] {
        assert_eq!(search(vec![Err(said(kind).into())]), (Ok(()), all), "{kind:?}");
    }
    for kind in [Environment, Internal, Workload, Broken, Miscompile] {
        let (found, tried) = search(vec![Err(said(kind).into())]);
        assert_eq!((optimize::diagnosed(&found.unwrap_err()).unwrap().kind(), tried), (kind, 1));
    }
    // An error with no type is one of the compiler, and a file that cannot be
    // read says nothing of the cut.
    assert_eq!(search(vec![Err("unsupported cross-frame jump".into())]).1, 1);
    let (found, tried) = search(vec![fs::read("/no/such/file").map(|_| 0).map_err(Into::into)]);
    assert!(optimize::unknown(&found.unwrap_err()) && tried == 1);
    assert!(checked(g.link(&code, &[0, 0, 0])).unwrap().is_err_and(|why| settled(&why)));
}

/// The search drops a partition by these lengths before anything is linked,
/// and `GenBundle` counts on where the jumps are.
#[test]
fn a_frame_is_counted_as_it_is_written() {
    let mut kinds = vec![transform(0)];
    for (inputs, outputs) in [(1, 0), (1, 1), (2, 3), (16, 16)] {
        kinds.push(Frame { inputs, outputs, ..Frame::default() });
        for slice_words in [0, 5] {
            kinds.push(Frame { inputs, outputs, slice_words, lo: Some(64), ..Frame::default() });
        }
    }
    for f in &kinds {
        // Act
        let (mut code, mut satellite) = (vec![], vec![]);
        let pc = stub(&mut code, f, PROXY.as_slice()).unwrap();
        let routes = dispatcher(&mut satellite, &[f, f]);

        // Assert
        let [(first, body), (second, _)] = routes[..] else { panic!("{routes:?}") };
        assert_eq!((code.len(), satellite.len()), (f.stub(), 2 * f.wrapper() + 3));
        assert_eq!((code[pc], code[pc + 4], code[pc + 8]), (0xfa, 0x57, 0x5b));
        if f.lo.is_none() { assert_eq!(code[pc + 9 + 5 * f.outputs], 0x56); }
        for (i, target) in [first, second].into_iter().enumerate() {
            assert_eq!((satellite[10 * i + 9], satellite[target]), (0x57, 0x5b));
            assert_eq!(satellite[10 * i + 7..10 * i + 9], (target as u16).to_be_bytes());
        }
        let resume = u16::from_be_bytes([satellite[body - 3], satellite[body - 2]]);
        assert_eq!((satellite[body + 2], satellite[usize::from(resume)]), (0x56, 0x5b));
    }
}
