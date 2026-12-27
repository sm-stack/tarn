use super::*;
use crate::graph::parse;

/// A kernel's text flattened, or why it is not.
fn flat(text: &str) -> Result<Flat, String> {
    let parsed = parse(text);
    flatten(&parsed.graph, &parsed.bodies, &parsed.requires)
}

#[test]
fn stores_share_entry_addresses_but_reads_observe_the_latest_write() {
    let f =
        flat("U 2\nU 0\nU 1\nanew 0 1\naget 3 2\naset 3 1 2\naset 5 2 4\naget 6 2\nO 7\n").unwrap();
    let node = |i: usize| f.graph.nodes[f.to[i] as usize];
    let FNode::MLoad(addr) = node(4) else {
        panic!()
    };
    assert_eq!(node(6), FNode::MStore(addr, f.to[4], f.to[5]));
    assert_ne!(node(7), node(4));
}

#[test]
fn distinct_fixed_entries_do_not_extend_the_root_lifetime() {
    let f = flat("U 2\nU 0\nU 1\nanew 0 1\naset 3 1 2\naset 4 2 2\naget 5 2\nO 6\n").unwrap();
    let FNode::MStore(addr, _, prev) = f.graph.nodes[f.to[5] as usize] else {
        panic!()
    };
    assert!(matches!(f.graph.nodes[addr as usize], FNode::WAdd(base, _) if base == prev));
}

#[test]
fn array_choice_reserves_the_selected_length_and_copies_the_selected_source() {
    for arms in ["aite 0 4 5", "aite 0 5 4"] {
        let f = flat(&format!(
            "W 4\nU 0\nU 2\nU 3\nanew 2 1\nanew 3 1\n{arms}\naget 6 1\nO 7\n"
        ))
        .unwrap();
        let nodes = &f.graph.nodes;
        let (a, b) = if arms.ends_with('5') { (4, 5) } else { (5, 4) };
        let FNode::JoinCopy(test, x, y, bytes, dst) = nodes[f.to[6] as usize] else {
            panic!("no copy")
        };
        assert_eq!((test, x, y), (f.to[0], f.to[a], f.to[b]));
        let FNode::Reserve(_, n) = nodes[dst as usize] else {
            panic!("no reserve")
        };
        assert_eq!(
            nodes[n as usize],
            FNode::JoinLen(test, f.to[a - 2], f.to[b - 2], 6)
        );
        assert_eq!(f.why[0][&bytes], Why::Size(6));
    }
}

#[test]
fn array_choice_preserves_both_modified_payloads() {
    let f = flat("W 4\nU 0\nU 2\nU 3\nanew 2 1\nanew 3 1\naset 4 1 0\naset 5 2 0\naite 0 6 7\naget 8 1\nO 9\n").unwrap();
    assert!(
        matches!(f.graph.nodes[f.to[8] as usize], FNode::JoinCopy(_, x, y, ..)
            if (x,y) == (f.to[6],f.to[7]))
    );
    assert_eq!(f.why[0][&f.to[8]], Why::Copy(8));
}

#[test]
fn static_entries_stop_at_dynamic_lengths_and_exclude_guarded_accesses() {
    for text in [
        "W 4\nU 100000000\nS 0 1\nU 0\nanew 0 3\nU 4\nanew 5 3\naget 6 3\nO 7\nQ 2\n",
        "U 2\nU 0\nanew 0 1\naget 2 0\nO 3\n",
    ] {
        let f = flat(text).unwrap();
        assert!(!f.why[0].values().any(|w| matches!(w, Why::Direct(_))));
    }
}

#[test]
fn literal_entries_in_a_shared_body_require_agreement_on_the_base() {
    let text =
        "B\nWV 0\nAV 0\nU 0\naget 1 2\nAN 1\nN 3\nU 4\nU 0\nanew 0 1\nanew 0 1\nXL 0 0 w 0 1 | 2\n";
    let lower = |tail: &str| {
        let p = parse(&format!("{text}{tail}"));
        flatten_with(
            &p.graph,
            &p.bodies,
            &[],
            Options {
                specialize: false,
                stops: true,
                simplify: true,
                satellites: false,
                split_reads: true,
                word_bounds: true,
                stride_bounds: true,
                hot: true,
                forward: false,
            },
        )
        .unwrap()
    };
    let single = lower("O 4\n");
    assert!(
        single.why[1].values().any(|w| matches!(w, Why::Direct(0))),
        "{:?}",
        single.why[1]
    );
    let shared = lower("XL 0 0 w 0 1 | 3\nO 4 5\n");
    assert!(!shared.why[1].values().any(|w| matches!(w, Why::Direct(_))));
}

#[test]
fn swapping_buffers_stages_both_payloads_and_moves_both_headers() {
    let f = flat("B\nAV 0\nAV 1\nAN 1 0\nN\nW 4\nU 0\nU 2\nanew 1 1\nanew 2 1\nXL 0 0 a 0 | 3 4\nXL 0 0 a 1 | 3 4\nalen 5\nalen 6\nO 7 8\n").unwrap();
    let b = &f.bodies[0];
    assert_eq!(
        b.graph
            .nodes
            .iter()
            .filter(|n| matches!(n, FNode::MemCopy(..)))
            .count(),
        4
    );
    assert_eq!(b.next.len(), 6);
    assert_eq!(f.graph.loops[0].init.len(), 6);
    assert_eq!(b.graph.nodes[b.next[2] as usize], FNode::WVar(3));
    assert_eq!(b.graph.nodes[b.next[3] as usize], FNode::WVar(2));
}

#[test]
fn scalar_call_borrowing_an_array_names_the_hidden_length() {
    let f = flat("B\nAV 0\nU 0\naget 0 1\nN 2 1\nU 2\nU 0\nanew 0 1\nxcall 0 w 0 | 2\nxcall 0 w 1 | 2\nO 3\n").unwrap();
    let low = crate::lower::lower_structured(&f.graph, &[f.to[3]], &f.bodies, &[]);
    assert_eq!(low.loops[0].body.outputs.len(), 3);
    for j in 0..3 {
        assert!(low.ops.contains(&crate::lower::LOp::LoopOut(0, j)));
    }
}

#[test]
fn both_projections_of_one_heap_call_use_one_cursor() {
    let f = flat("B\nAV 0\nAV 1\nAN 1 0\nN\nW 4\nU 0\nU 2\nanew 1 1\nanew 2 1\nXL 0 0 a 0 | 3 4\nXL 0 0 a 1 | 3 4\nalen 5\nalen 6\npre 4 1 0 7\npre 4 0 0 7\nO 7 8 9 10\n").unwrap();
    let calls: Vec<_> = f
        .graph
        .nodes
        .iter()
        .filter_map(|op| match op {
            FNode::Pre(_, _, _, _, slot) => *slot,
            _ => None,
        })
        .collect();
    assert_eq!(calls.len(), 2);
    assert_eq!(calls[0], calls[1]);
}

#[test]
fn scalar_chain_borrows_no_frontier_but_allocating_descendants_do() {
    for (leaf, arity) in [
        ("WV 0\nwmul 0 0\nN 1", 1),
        ("WV 0\nU 0\nanew 0 1\naget 2 1\nN 3", 2),
    ] {
        let p = parse(&format!("B\n{leaf}\nB\nWV 0\nwcall 0 0 0\nN 1\nU 5\nU 0\nanew 0 1\naget 2 1\nwcall 1 0 3\nO 4\n"));
        let f = flatten_with(
            &p.graph,
            &p.bodies,
            &[],
            Options {
                specialize: true,
                stops: true,
                simplify: false,
                satellites: true,
                split_reads: true,
                word_bounds: false,
                stride_bounds: false,
                forward: false,
                hot: true,
            },
        )
        .unwrap();
        assert_eq!(f.graph.loops[0].init.len(), arity);
        assert_eq!(f.bodies[1].graph.loops[0].init.len(), arity);
    }
}

#[test]
fn only_local_array_storage_is_released_on_satellite_return() {
    let lower = |text| {
        let p = parse(text);
        flatten_with(
            &p.graph,
            &p.bodies,
            &p.requires,
            Options {
                specialize: false,
                stops: true,
                simplify: false,
                satellites: true,
                split_reads: true,
                word_bounds: false,
                stride_bounds: false,
                forward: false,
                hot: false,
            },
        )
        .unwrap()
    };
    let local = lower("B\nWV 0\nU 0\nanew 0 1\naget 2 1\nN 3\nU 5\nxcall 0 w 0 0 |\nO 1\n");
    let escaping = lower("B\nWV 0\nU 0\nanew 0 1\nAN 2\nN\nU 5\nxcall 0 a 0 0 |\nalen 1\nO 2\n");
    assert_eq!(local.bodies[0].next.len(), 1); // word
    assert_eq!(escaping.bodies[0].next.len(), 3); // base, length, cursor
}

#[test]
fn a_function_can_return_more_arrays_than_it_takes() {
    let f = flat("B\nWV 0\nU 0\nanew 0 1\nAN 2\nN\nU 5\nxcall 0 a 0 0 |\nalen 1\nO 2\n").unwrap();
    assert_eq!(f.graph.loops[0].init.len(), 2);
    assert_eq!(f.bodies[0].next.len(), 3);
    assert_eq!(f.graph.nodes[f.to[2] as usize], FNode::WLoop(0, 1));
}

#[test]
fn break_keeps_the_incoming_array_and_guards_the_nested_writer() {
    let text = "B\nAV 0\nU 0\nU 1\naset 0 1 2\nAN 3\nN\n\
                    B\nWV 0\nAV 0\nU 0\nU 1\nE 0 2\nT 4 2 3\nXL 0 5 a 0 | 1\n\
                    aget 6 2\nT 4 0 7\naite 4 1 6\nstop 4\nAN 9\nN 8\n\
                    U 2\nW 4\nU 0\nanew 0 2\nXL 1 0 w 0 1 | 3\nO 4\n";
    for fill in [0, 7] {
        let f = flat(&text.replace("W 4\nU 0", &format!("W 4\nU {fill}"))).unwrap();
        let b = &f.bodies[1];
        let ids = &f.body_to[1];
        assert_eq!(b.next.len(), 3); // word, base, length, no heap cursor
        assert_eq!(
            b.graph.nodes[b.next[1] as usize],
            FNode::Ite(ids[4], ids[1], ids[6])
        );
        assert_eq!(b.graph.held[&ids[6]], [(ids[4], false)]);
        assert!(!b
            .graph
            .nodes
            .iter()
            .any(|n| matches!(n, FNode::JoinCopy(..) | FNode::MemCopy(..))));
    }
}

#[test]
fn mixed_precompiles_use_the_tail_beyond_a_future_zero_buffer() {
    let f = flat(
        "U 0\nW 4\npre 4 1 0 1\npre 4 0 0 1\npre 2 1 1 0 1\npre 2 0 1 0 1\n\
                      U 3\nanew 6 0\naget 7 0\nO 2 3 4 5 8\n",
    )
    .unwrap();
    let nodes = &f.graph.nodes;
    let mut tail = None;
    for id in 2..=5 {
        let FNode::Pre(_, _, _, _, Some((base, false))) = nodes[f.to[id] as usize] else {
            panic!()
        };
        assert_eq!(*tail.get_or_insert(base), base);
        let FNode::WAdd(start, size) = nodes[base as usize] else {
            panic!()
        };
        assert_eq!(start, f.to[7]);
        assert!(matches!(nodes[size as usize], FNode::ShlBy(_, n) if n == f.to[6]));
    }
    let cycle = "U 0\nW 4\npre 2 0 1 0 1\nU ff\nD 2 3\nanew 4 0\naget 5 0\nO 6\n";
    assert!(matches!(flat(cycle), Err(s) if s.contains("precedes")));
}

#[test]
fn sibling_calls_after_a_fill_do_not_depend_on_each_other() {
    let f = flat(
        "U 0\nU 2\nanew 1 1\nW 4\npre 4 1 0 3\npre 2 1 1 0 3\n\
                      T 3 4 5\naget 2 0\nO 6 7\n",
    )
    .unwrap();
    let slot = |id: usize| match f.graph.nodes[f.to[id] as usize] {
        FNode::Pre(_, _, _, _, Some((base, false))) => base,
        _ => panic!(),
    };
    assert_eq!(slot(4), slot(5));
    assert!(matches!(f.graph.nodes[slot(4) as usize], FNode::WAdd(base, _) if base == f.to[2]));
}

#[test]
fn precompile_projections_share_scratch_past_arrays() {
    let f = flat("U 0\nU 2\nanew 1 0\npre 4 1 0 0\npre 4 0 0 0\naget 2 0\nO 3 4 5\n").unwrap();
    let g = &f.graph.nodes;
    let bases: Vec<_> = g
        .iter()
        .filter_map(|n| match n {
            FNode::Pre(_, _, _, _, b) => b.map(|(base, _)| base),
            _ => None,
        })
        .collect();
    assert_eq!(bases.len(), 2);
    assert_eq!(bases[0], bases[1]);
    assert!(matches!(g[bases[0] as usize], FNode::WAdd(..)));
}

#[test]
fn prefix_reuse_needs_complete_writes_and_a_dead_owner() {
    // The second SHA reads only one byte of its last word. Both
    // projections see the new version and reuse a single reservation.
    let graph = "U 0\nU 1\nU 2\nU 21\nW 4\nW 36\nanew 2 0\naset 6 0 4\naset 7 1 5\npre 2 1 3 8 3\npre 2 2 3 8 3\nanew 2 0\naset 11 0 5\naset 12 1 4\npre 2 1 3 13 3\npre 2 2 3 13 3\nO 9 10 14 15\n";
    for (text, count) in [
        (graph.to_string(), 1),
        (graph.replace("O 9", "aget 8 0\nO 16 9"), 2),
        (graph.replace("aset 12 1", "aset 12 0"), 2),
        (graph.replace("U 21", "U 41"), 2),
    ] {
        let mut p = parse(&text);
        crate::simplify::rewrite(&mut p);
        let (g, _, _) = tidy(&p.graph, &p.outputs, &[]).unwrap_or((p.graph, vec![], vec![]));
        assert_eq!(
            g.nodes
                .iter()
                .filter(|n| matches!(n, FNode::ANew(..)))
                .count(),
            count
        );
        let f = flatten(&g, &[], &[]).unwrap();
        if count == 1 {
            let inputs: Vec<_> = f
                .graph
                .nodes
                .iter()
                .filter_map(|op| match op {
                    FNode::Pre(_, _, _, xs, _) => Some(xs.words()[0]),
                    _ => None,
                })
                .collect();
            assert_eq!(inputs[0], inputs[1]);
            assert_eq!(inputs[2], inputs[3]);
            assert_ne!(inputs[0], inputs[2]);
        }
    }
}

#[test]
fn unconditional_abi_check_does_not_force_a_guarded_precompile() {
    // Require nonzero calldata size, then the status only in one method.
    let f = flat("U 0\nU 1\nsize\nW 4\nanew 1 0\npre 2 1 3 4 1\nT 3 5 1\nanew 1 0\naget 7 0\nO 8\nQ 2 6\n").unwrap();
    let nodes = &f.graph.nodes;
    let FNode::Pre(_, _, _, _, Some((slot, _))) = nodes[f.to[5] as usize] else {
        panic!()
    };
    // Both literal buffers precede the call. The second allocation need
    // not wait for an observation from its sibling method.
    assert!(matches!(nodes[slot as usize], FNode::WAdd(base, _) if base == f.to[7]));
}

#[test]
fn sha256_byte_prefix_fences_scratch_before_next_allocation() {
    let f = flat("U 0\nU 1\nanew 1 0\nW 4\npre 2 1 3 2 3\npre 2 2 3 2 3\nT 3 4 1\npre 2 3 3 2 3\nanew 1 0\naget 8 0\nO 4 5 6 7 9\n").unwrap();
    let nodes = &f.graph.nodes;
    let mut base = None;
    for id in [4, 5, 7] {
        let FNode::Pre(2, _, crate::graph::CallInput::BytePrefix, args, Some((slot, _))) =
            nodes[f.to[id] as usize]
        else {
            panic!()
        };
        assert_eq!(*base.get_or_insert(slot), slot);
        assert_eq!(args.words()[0], f.to[2]);
        assert_eq!(args.words()[2], f.to[3]);
    }
    let FNode::Reserve(cursor, _) = nodes[f.to[8] as usize] else {
        panic!()
    };
    assert!(matches!(nodes[cursor as usize], FNode::After(_, result) if result == f.to[7]));
}

#[test]
fn wide_precompile_needs_status_and_the_whole_live_region() {
    let graph = "U 0\nU 2\nanew 1 0\nalen 2\npre 13 1 2 2 0 3\npre 13 9 2 2 0 3\nO 4 5\n";
    let f = flat(graph).unwrap();
    for id in [4, 5] {
        let FNode::Pre(_, _, crate::graph::CallInput::Memory, args, _) =
            f.graph.nodes[f.to[id] as usize]
        else {
            panic!()
        };
        assert_eq!(args.words()[0], f.to[2]);
    }
    assert!(flat(&graph.replace("2 0 3", "2 1 3")).is_err());
    assert!(flat("U 0\nU 1\npre 13 9 1 0 1\nO 2\n").is_err());
}

#[test]
fn a_prefix_must_fit_beside_the_copied_bytes() {
    let unbounded = "W 4\nW 36\nhdata 0 1 0\nO 2\n";
    assert!(matches!(flat(unbounded), Err(s) if s.contains("overflow")));
    assert!(flat(&format!("{unbounded}U 100\nS 1 3\nQ 4\n")).is_ok());
    assert!(flat("W 4\nW 36\nhdata 0 1\nO 2\n").is_ok());
    assert!(flat("W 4\nU 1\nshrby 1 0\nhdata 0 2 0\nO 3\n").is_ok());
    assert!(flat("W 4\nU 0\nshrby 1 0\nhdata 0 2 0\nO 3\n").is_err());
    for n in [0, 48, 192] {
        assert!(flat(&format!("W 4\nU {n:x}\nhdata 0 1 0\nO 2\n")).is_ok());
    }
}

#[test]
fn scratch_skips_even_later_arrays_and_rejects_a_circular_size() {
    let f = flat("U 0\nU 30\nhdata 0 1\nU 2\nanew 3 0\naget 4 0\nO 2 5\n").unwrap();
    let g = &f.graph.nodes;
    let base = g
        .iter()
        .find_map(|n| {
            if let FNode::Slice(b, ..) = n {
                Some(*b)
            } else {
                None
            }
        })
        .unwrap();
    let FNode::WAdd(first, size) = g[base as usize] else {
        panic!("missing tail")
    };
    assert_eq!(g[first as usize], FNode::Base(None));
    let FNode::ShlBy(_, count) = g[size as usize] else {
        panic!("missing size")
    };
    assert_eq!(g[count as usize], FNode::Num(U256::from(2)));
    let circular = "U 0\nU 30\nhdata 0 1\nD 2 1\nanew 3 0\naget 4 0\nS 3 1\nO 5\nQ 6\n";
    assert!(matches!(flat(circular), Err(s) if s.contains("precedes")));
}

#[test]
fn a_literal_cannot_be_written_even_by_a_bulk_copy() {
    for write in ["aset 0 1 1", "acopy 0 1"] {
        let text = format!("alit 1 2\nU 0\n{write}\naget 2 1\nO 3\n");
        assert!(matches!(flat(&text), Err(s) if s.contains("read-only")));
    }
}

/// n words of the call into an array, and its entry 1 returned.
const FILL: &str = "B\nWV 0\nWV 1\nAV 0\nwsub 0 1\nU 20\nwmul 4 3\nread 5\naset 2 3 6\nAN 7\nN 0\nW 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nXL 0 0 a 0 0 | 4\nU 1\naget 5 6\nO 7\nQ 2\n";

/// n words of the call from its byte 68 on into a new array, and its
/// entry 1 returned: `$` is what follows the loop.
const COPY: &str = "B\nWV 0\nWV 1\nAV 0\nwsub 0 1\nU 20\nwmul 4 3\nU 44\nwadd 6 5\nread 7\naset 2 3 8\nAN 9\nN 0\nW 36\nU 100000000\nS 0 1\nU 0\nanew 0 3\nXL 0 0 a 0 0 | 4\n$Q 2\n";

/// An array of n entries, n below 2^32, and `$`: what is done with
/// word 0x20 of the call as an index, node 5, and the test that it
/// is below n, node 6.
const SIDE: &str = "W 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nW 20\nS 5 0\n$Q 2\n";

#[test]
fn a_read_past_the_first_side_of_an_and_is_held_to_it_and_the_choice_is_two() {
    // Arrange, Act: a choice on the index being below n and the
    // entry there being word 0x40 of the call.
    let flat = flat(&SIDE.replace('$', "aget 4 5\nW 40\nE 7 8\nD 6 9\nT 10 8 3\nO 11\n"))
        .expect("a kernel that is laid out");

    // Assert: the entry's word read at its address as it is, held
    // to the test of the index; the choice one on that test not
    // holding over one on the second side not holding, the word
    // for neither on the side taken of both.
    let g = &flat.graph;
    let read = flat.to[7];
    assert!(
        matches!(g.nodes[read as usize], FNode::MLoad(at) if matches!(g.nodes[at as usize], FNode::WAdd(..)))
    );
    assert_eq!(g.held.get(&read), Some(&vec![(flat.to[6], true)]));
    let FNode::Ite(first, clear, inner) = g.nodes[flat.to[11] as usize] else {
        panic!("no choice")
    };
    assert_eq!(g.nodes[first as usize], FNode::IsZero(flat.to[6]));
    let FNode::Ite(second, again, set) = g.nodes[inner as usize] else {
        panic!("no second choice")
    };
    assert_eq!(g.nodes[second as usize], FNode::IsZero(flat.to[9]));
    assert_eq!((clear, again, set), (flat.to[3], flat.to[3], flat.to[8]));
}

#[test]
fn a_store_the_test_of_its_side_shows_is_a_store_under_a_choice_of_bases() {
    // Arrange, Act: word 0x40 stored at the index where it is below
    // n, and entry 0 of what that leaves.
    let flat = flat(&SIDE.replace('$', "W 40\naset 4 5 7\naite 6 8 4\naget 9 3\nO 10\n"))
        .expect("a kernel that is laid out");

    // Assert: the array after is the store on the side of the test
    // and the base as it was on the other; the store has no mask
    // and is held to the test.
    let g = &flat.graph;
    let FNode::Ite(test, put, base) = g.nodes[flat.to[9] as usize] else {
        panic!("no choice")
    };
    assert_eq!((test, base), (flat.to[6], flat.to[4]));
    assert!(
        matches!(g.nodes[put as usize], FNode::MStore(at, value, _) if value == flat.to[7] && matches!(g.nodes[at as usize], FNode::WAdd(..)))
    );
    assert_eq!(g.held.get(&put), Some(&vec![(flat.to[6], true)]));
}

#[test]
fn a_fixed_copy_needs_the_same_stride_and_a_small_count() {
    // Arrange
    let text = COPY
        .replace('$', "U 1\naget 5 6\nO 7\n")
        .replace("W 36", "U 10");
    let p = parse(&text);

    // Act
    let (g, _) = copies_with(&p.graph, &p.bodies, true).expect("fixed copy");
    let flat = flatten_with(
        &g,
        &p.bodies,
        &[],
        Options {
            specialize: false,
            stops: true,
            simplify: true,
            satellites: false,
            split_reads: true,
            word_bounds: false,
            stride_bounds: false,
            forward: false,
            hot: false,
        },
    )
    .unwrap();

    // Assert
    assert!(copies(&p.graph, &p.bodies).is_none());
    assert!(flat
        .graph
        .nodes
        .iter()
        .any(|n| matches!(*n, FNode::CdCopy(_, bytes, _)
            if flat.graph.nodes[bytes as usize] == FNode::Num(U256::from(512)))));
    for bad in [
        text.replace("U 20\n", "U 40\n"),
        text.replace("U 10\n", "U 100000000\n"),
        text.replace("XL 0 0 a 0 0", "XL 0 0 a 0 3"),
    ] {
        let p = parse(&bad);
        assert!(copies_with(&p.graph, &p.bodies, true).is_none());
    }
}

#[test]
fn a_loop_that_fills_a_new_array_from_the_call_s_data_is_one_copy() {
    // Arrange
    let parsed = parse(&COPY.replace('$', "U 1\naget 5 6\nO 7\n"));

    // Act
    let (copied, to) = copies(&parsed.graph, &parsed.bodies).expect("a loop that copies");
    let requires: Vec<Requirement> = parsed
        .requires
        .iter()
        .map(|(r, data, args)| {
            (
                to[*r as usize],
                data.clone(),
                args.iter().map(|&i| to[i as usize]).collect(),
            )
        })
        .collect();
    let flat = flatten(&copied, &parsed.bodies, &requires).expect("a kernel that is laid out");

    // Assert: no loop, the array a copy from byte 68; in memory one
    // CALLDATACOPY of 32 n bytes to the array's base, which the
    // checker is told is that array.
    let FNode::ACopy(a, from) = copied.nodes[to[5] as usize] else {
        panic!("no copy")
    };
    assert!(matches!(copied.nodes[a as usize], FNode::ANew(..)));
    assert_eq!(copied.nodes[from as usize], FNode::Num(U256::from(0x44)));
    assert!(!copied
        .nodes
        .iter()
        .any(|node| matches!(node, FNode::ALoop(..))));
    let g = &flat.graph;
    let at = g
        .nodes
        .iter()
        .position(|node| matches!(node, FNode::CdCopy(..)))
        .expect("a copy");
    let FNode::CdCopy(off, bytes, base) = g.nodes[at] else {
        unreachable!("a copy")
    };
    assert_eq!(g.nodes[off as usize], FNode::Num(U256::from(0x44)));
    assert!(
        matches!(g.nodes[bytes as usize], FNode::ShlBy(_, n) if g.nodes[n as usize] == FNode::Word(36))
    );
    assert_eq!(g.nodes[base as usize], FNode::Base(None));
    assert_eq!(flat.why[0][&(at as u32)], Why::Copy(to[5]));
    assert!(matches!(
        g.nodes[*flat.to.last().expect("a node") as usize],
        FNode::MLoad(_)
    ));
}

#[test]
fn a_copy_s_length_is_the_size_the_next_array_is_laid_after() {
    // Arrange: a second array made before a loop has taken the first.
    let parsed = parse(&COPY.replace('$', "anew 0 3\nU 1\naget 5 7\naget 6 7\nwadd 8 9\nO 10\n"));

    // Act
    let (copied, to) = copies(&parsed.graph, &parsed.bodies).expect("a loop that copies");
    let requires: Vec<Requirement> = parsed
        .requires
        .iter()
        .map(|(r, data, args)| {
            (
                to[*r as usize],
                data.clone(),
                args.iter().map(|&i| to[i as usize]).collect(),
            )
        })
        .collect();
    let flat = flatten(&copied, &parsed.bodies, &requires).expect("a kernel that is laid out");

    // Assert: one shift, the copy's length and what the second base
    // adds to the first, told to the checker as the copy's size.
    let g = &flat.graph;
    let at = g
        .nodes
        .iter()
        .position(|node| matches!(node, FNode::CdCopy(..)))
        .expect("a copy");
    let FNode::CdCopy(_, bytes, _) = g.nodes[at] else {
        unreachable!("a copy")
    };
    let end = g
        .nodes
        .iter()
        .find_map(|node| {
            if let FNode::Base(Some(end)) = *node {
                Some(end)
            } else {
                None
            }
        })
        .expect("a second base");
    assert_eq!(g.nodes[end as usize], FNode::WAdd(at as u32, bytes));
    assert_eq!(flat.why[0][&bytes], Why::Size(to[5]));
}

#[test]
fn a_loop_that_reads_the_call_s_data_at_another_stride_stays_a_loop() {
    // Arrange: every other word of the data.
    let parsed = parse(
        &COPY
            .replace("U 20\n", "U 40\n")
            .replace('$', "U 1\naget 5 6\nO 7\n"),
    );

    // Act
    let copied = copies(&parsed.graph, &parsed.bodies);

    // Assert
    assert!(copied.is_none());
}

#[test]
fn a_read_tests_its_index_and_loads_the_word_at_the_address_times_the_test() {
    // Arrange, Act
    let flat = flat(FILL).expect("a kernel that is laid out");

    // Assert: MLOAD of (i < n) * (base + 32 i), the base the loop's.
    let g = &flat.graph;
    let FNode::MLoad(at) = g.nodes[*flat.to.last().expect("a node") as usize] else {
        panic!("no load")
    };
    let FNode::WMul(inside, address) = g.nodes[at as usize] else {
        panic!("no test")
    };
    let (FNode::Lt(i, n), FNode::WAdd(base, offset)) =
        (g.nodes[inside as usize], g.nodes[address as usize])
    else {
        panic!("no address")
    };
    assert_eq!(g.nodes[i as usize], FNode::Num(U256::from(1)));
    // The length is the word the loop leaves for it, after the base.
    assert!(matches!(g.nodes[n as usize], FNode::WLoop(0, 2)));
    assert!(
        matches!(g.nodes[offset as usize], FNode::ShlBy(five, of) if of == i && g.nodes[five as usize] == FNode::Num(U256::from(5)))
    );
    assert!(matches!(g.nodes[base as usize], FNode::WLoop(0, 1)));
    assert!(!g.has_arrays());
}

#[test]
fn a_body_takes_an_array_s_base_after_its_words_and_its_length_after_that() {
    // Arrange, Act
    let flat = flat(FILL).expect("a kernel that is laid out");

    // Assert: the state is n, the base and the length, a word of its
    // own though n is that length; the turns left come after it, the
    // store gives the next base and the length is left as it was.
    let body = &flat.bodies[0];
    assert_eq!(flat.graph.loops[0].init.len(), 3);
    assert_eq!(body.next.len(), 3);
    assert_eq!(body.graph.nodes[body.next[2] as usize], FNode::WVar(2));
    let FNode::MStore(_, _, base) = body.graph.nodes[body.next[1] as usize] else {
        panic!("no store")
    };
    assert_eq!(body.graph.nodes[base as usize], FNode::WVar(1));
    assert!(body.graph.nodes.contains(&FNode::WVar(3)));
    assert!(!body.graph.nodes.contains(&FNode::WVar(4)));
}

#[test]
fn a_store_at_an_index_the_turns_left_bound_has_no_test() {
    // Arrange, Act: entry n - t of an array of n entries, t the turns
    // left of n.
    let flat = flat(FILL).expect("a kernel that is laid out");

    // Assert: the word itself at base + 32 i, and a line of the facts
    // that pays for it.
    let body = &flat.bodies[0];
    let FNode::MStore(at, value, _) = body.graph.nodes[body.next[1] as usize] else {
        panic!("no store")
    };
    assert!(matches!(body.graph.nodes[value as usize], FNode::Read(_)));
    let FNode::WAdd(base, offset) = body.graph.nodes[at as usize] else {
        panic!("an address under a test")
    };
    assert_eq!(body.graph.nodes[base as usize], FNode::WVar(1));
    assert!(matches!(
        body.graph.nodes[offset as usize],
        FNode::ShlBy(..)
    ));
    assert_eq!(flat.why[1][&body.next[1]], Why::Put(7, 6));
    assert!(flat.bounds.iter().any(|line| line.starts_with("BG 1 ")));
}

#[test]
fn a_store_at_an_index_nothing_bounds_keeps_its_test() {
    // Arrange, Act: a word of the call for the index.
    let flat =
        flat("W 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nW 20\naset 4 5 5\nU 0\naget 6 7\nO 8\nQ 2\n")
            .expect("a kernel that is laid out");

    // Assert: the address and the word, each times the same test of
    // the index against the length.
    let g = &flat.graph;
    let store = g
        .nodes
        .iter()
        .find_map(|node| {
            if let FNode::MStore(at, value, _) = *node {
                Some((at, value))
            } else {
                None
            }
        })
        .expect("a store");
    let (FNode::WMul(inside, _), FNode::WMul(same, _)) =
        (g.nodes[store.0 as usize], g.nodes[store.1 as usize])
    else {
        panic!("no test")
    };
    assert_eq!(inside, same);
    assert!(matches!(g.nodes[inside as usize], FNode::Lt(..)));
}

#[test]
fn an_entry_set_under_a_choice_is_one_store_under_the_test_too() {
    // Arrange: a[0] set to 7 where the call's second word is below 5.
    let text = "W 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nW 20\nU 5\nS 5 6\nU 7\naset 4 3 8\naite 7 9 4\naget 10 3\nO 11\nQ 2\n";

    // Act
    let flat = flat(text).expect("a kernel that is laid out");

    // Assert: one store, at (test and 0 < n) times the address.
    let g = &flat.graph;
    let stores: Vec<&FNode> = g
        .nodes
        .iter()
        .filter(|node| matches!(node, FNode::MStore(..)))
        .collect();
    let [FNode::MStore(at, ..)] = stores[..] else {
        panic!("not one store")
    };
    let FNode::WMul(guard, _) = g.nodes[*at as usize] else {
        panic!("no test")
    };
    let FNode::And(test, inside) = g.nodes[guard as usize] else {
        panic!("no choice")
    };
    assert!(matches!(g.nodes[test as usize], FNode::Lt(..)));
    assert!(matches!(g.nodes[inside as usize], FNode::Lt(..)));
}

#[test]
fn zip_output_can_select_either_live_length() {
    // zipWith allocates min(xs.size, ys.size). An unrelated word
    // substituted for either size must still need a bound.
    let text = "U 8\nU 3\nU 0\nanew 0 2\nanew 1 2\nalen 3\nalen 4\nS 5 6\nW 4\nT 7 5 6\nanew 9 2\naget 10 2\nO 11\n";
    flat(text).expect("both lengths fit");
    for choice in ["T 7 8 6", "T 7 5 8"] {
        assert!(flat(&text.replace("T 7 5 6", choice)).is_err());
    }
}

#[test]
fn a_second_array_lies_where_the_first_ends() {
    // Arrange: two arrays of n and of m entries.
    let text = "W 0\nW 20\nU 100000000\nS 0 2\nS 1 2\nU 0\nanew 0 5\nanew 1 5\naget 7 5\naget 6 5\nwadd 8 9\nO 10\nQ 3 4\n";

    // Act
    let flat = flat(text).expect("a kernel that is laid out");

    // Assert: the second base is the first plus 32 n.
    let g = &flat.graph;
    let bases: Vec<FNode> = g
        .nodes
        .iter()
        .copied()
        .filter(|node| matches!(node, FNode::Base(_)))
        .collect();
    let [FNode::Base(None), FNode::Base(Some(end))] = bases[..] else {
        panic!("not two bases")
    };
    let FNode::WAdd(first, size) = g.nodes[end as usize] else {
        panic!("no end")
    };
    assert_eq!(g.nodes[first as usize], FNode::Base(None));
    let FNode::ShlBy(_, n) = g.nodes[size as usize] else {
        panic!("no size")
    };
    assert_eq!(g.nodes[n as usize], FNode::Word(0));
}

#[test]
fn an_array_read_after_an_entry_of_it_is_set_is_refused() {
    // Arrange: a[0] set, then the array as it was read.
    let text = "W 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nU 7\naset 4 3 5\naget 4 3\naget 6 3\nwadd 7 8\nO 9\nQ 2\n";

    // Act
    let refused = flat(text).err().expect("a kernel that is refused");

    // Assert
    assert!(refused.contains("written in place"), "{refused}");
}

#[test]
fn a_second_parameter_can_observe_length_but_not_overwritten_elements() {
    let a = "B\nAV 0\nAV 1\nU 0\nalen 1\naset 0 2 3\nAN 4 1\nN\nU 8\nU 0\nanew 0 1\nXL 0 0 a 0 | 2 2\nXL 0 0 a 1 | 2 2\nalen 4\naget 3 1\nO 5 6\n";
    assert!(flat(a).is_ok());
    for text in [
        a.replace("alen 1", "aget 1 2"),
        a.replace("alen 4", "aget 4 1"),
        a.replace("alen 1", "aget 0 2")
            .replace("aset 0", "aset 1")
            .replace("AN 4 1", "AN 0 4"),
    ] {
        assert!(matches!(flat(&text), Err(s) if s.contains("written in place")));
    }
}

#[test]
fn a_loop_that_may_take_no_turn_leaves_the_array_it_took() {
    // Arrange: a turn leaves the second array, and the first is read
    // after a write to the result.
    let text = "B\nAV 0\nAV 1\nAN 1 0\nN\nW 0\nU 0\nU 4\nanew 2 1\naset 3 1 0\nanew 2 1\nU 1\nD 0 6\nXL 0 7 a 0 | 4 5\naset 8 0 0\naget 9 1\naget 4 1\nO 10 11\n";

    // Act
    let refused = flat(text).err().expect("a kernel that is refused");

    // Assert: with a turn for certain, the result is a copy.
    assert!(refused.contains("written in place"), "{refused}");
    assert!(flat(&text.replace("XL 0 7", "XL 0 6")).is_ok());
}

/// A function that returns its argument, whose result is then written.
fn returned(read: &str) -> String {
    format!("B\nAV 0\nU 0\naget 0 1\nAN 0\nN 2\nW 0\nU 0\nU 4\nanew 2 1\naset 3 1 2\nxcall 0 a 0 | 4\nxcall 0 w 0 | 4\naset 5 0 0\naget 7 1\n{read}\nO 8 6 9\n")
}

#[test]
fn a_function_may_return_the_array_it_was_given() {
    let refused = flat(&returned("aget 4 0")).err().expect("a kernel that is refused");
    assert!(refused.contains("written in place"), "{refused}");
    // Entry 0 is known from the store to it, so memory is not read.
    let known = parse(&returned("aget 4 1"));
    let options = Options { forward: true, simplify: true, satellites: false, specialize: false, word_bounds: false, stride_bounds: false, hot: false, stops: true, split_reads: true };
    assert!(flatten_with(&known.graph, &known.bodies, &known.requires, options).is_ok());
}

#[test]
fn an_allocation_must_fit_after_scaling_or_counting() {
    let a = "U 7fffffff\nU 0\nanew 0 1\nalen 2\nU 2\nwmul 3 4\nanew 5 1\nalen 6\nO 7\n";
    assert!(flat(a).is_ok());
    assert!(flat(&a.replace("7fffffff", "80000000")).is_err());

    let b = "B\nWV 0\nU 2\nwadd 0 1\nN 2\nU 7fffffff\nU 0\nXL 0 0 w 0 1 |\nanew 2 1\nalen 3\nO 4\n";
    assert!(flat(b).is_ok());
    assert!(flat(&b.replace("7fffffff", "80000000")).is_err());
    assert!(flat(&b.replace("wadd", "wsub")).is_err());
}

#[test]
fn an_array_of_a_length_no_requirement_bounds_is_refused() {
    // Arrange: the same array, and no requirement.
    let text = "W 0\nU 0\nanew 0 1\naget 2 1\nO 3\n";

    // Act
    let refused = flat(text).err().expect("a kernel that is refused");

    // Assert
    assert!(refused.contains("below 2^32"), "{refused}");
}
#[test]
fn tidy_only_prunes_a_choice_that_became_dead() {
    let p = parse("W 0\nU 0\nU 1\nanew 2 1\nU 2\nanew 4 1\naite 0 3 5\nalen 6\nU 3\nO 7\n");
    assert!(tidy(&p.graph, &[7], &[]).is_none());
    let (_, moved, _) = tidy(&p.graph, &[3, 5], &[]).unwrap();
    assert_eq!(moved[6], u32::MAX);
}

#[test]
fn a_choice_of_arrays_over_a_choice_becomes_one_under_both_tests() {
    // Arrange: a[0] set to 7 where the call's second word is below 5,
    // and all of that left undone where its third word is not zero.
    let text = "W 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nW 20\nU 5\nS 5 6\nU 7\naset 4 3 8\naite 7 9 4\nW 40\naite 11 4 10\naget 12 3\nO 13\nQ 2\n";
    let parsed = parse(text);
    let roots: Vec<u32> = parsed
        .requires
        .iter()
        .map(|(r, _, _)| *r)
        .chain(parsed.outputs.iter().copied())
        .collect();

    // Act
    let (tidied, to, went) = tidy(&parsed.graph, &roots, &[]).expect("a graph that changes");

    // Assert: one choice, the store under ISZERO of the outer test
    // and the inner, the array as it was elsewhere; the choice inside
    // is nowhere, and what remains is laid out.
    let FNode::AGet(chosen, _) = tidied.nodes[went[1] as usize] else {
        panic!("no read")
    };
    let FNode::AIte(test, set, kept) = tidied.nodes[chosen as usize] else {
        panic!("no choice")
    };
    let FNode::And(not, inner) = tidied.nodes[test as usize] else {
        panic!("no joined test")
    };
    assert!(
        matches!(tidied.nodes[not as usize], FNode::IsZero(outer) if tidied.nodes[outer as usize] == FNode::Word(40))
    );
    assert!(matches!(tidied.nodes[inner as usize], FNode::Lt(..)));
    assert!(matches!(tidied.nodes[set as usize], FNode::ASet(a, ..) if a == kept));
    assert!(matches!(tidied.nodes[kept as usize], FNode::ANew(..)));
    assert_eq!(to[10], u32::MAX);
    assert_eq!(to[12], chosen);
    assert!(flatten(&tidied, &[], &[(went[0], Vec::new(), vec![])]).is_ok());
}

#[test]
fn an_array_a_loop_only_reads_is_read_after_it_as_what_the_loop_left() {
    // Arrange: a loop that sums an array's entries and hands none
    // back, and the array's entry 1 read after it by its old name.
    let text = "B\nWV 0\nWV 1\nWV 2\nAV 0\nwsub 0 2\naget 3 4\nwadd 1 5\nAN 3\nN 0 6\nW 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nXL 0 0 w 1 0 3 | 4\nU 1\naget 4 6\nO 5 7\nQ 2\n";
    let parsed = parse(text);
    let roots: Vec<u32> = parsed
        .requires
        .iter()
        .map(|(r, _, _)| *r)
        .chain(parsed.outputs.iter().copied())
        .collect();

    // Act
    let below = vec![carried(&parsed.bodies[0], &[])];
    let (tidied, _, went) = tidy(&parsed.graph, &roots, &below).expect("a graph that changes");

    // Assert: the body leaves its one array as it was, and the read
    // names the loop's node for it.
    assert_eq!(below, vec![vec![true]]);
    let FNode::AGet(read, _) = tidied.nodes[went[2] as usize] else {
        panic!("no read")
    };
    assert!(matches!(tidied.nodes[read as usize], FNode::ALoop(_, 0)));
}

#[test]
fn a_graph_that_names_each_array_as_its_loop_left_it_is_left_alone() {
    // Arrange
    let parsed = parse(FILL);
    let roots: Vec<u32> = parsed
        .requires
        .iter()
        .map(|(r, _, _)| *r)
        .chain(parsed.outputs.iter().copied())
        .collect();

    // Act
    let below = vec![carried(&parsed.bodies[0], &[])];
    let tidied = tidy(&parsed.graph, &roots, &below);

    // Assert
    assert_eq!(below, vec![vec![false]]);
    assert!(tidied.is_none());
}

#[test]
fn a_window_is_clamped_unless_its_end_is_known_to_be_inside() {
    // Start and count under a mask of 3, of eight entries: 3 + 3 <= 8.
    let text = |len, mask| {
        format!("U {len}\nU 0\nanew 0 1\nW 4\nW 24\nU {mask}\nD 3 5\nD 4 5\nharr 2 6 7 32\nO 8\n")
    };
    let hash = |text: &str| {
        let flat = flat(text).unwrap();
        let clamps = flat.graph.nodes.iter().find_map(|n| match *n {
            FNode::HashWindow(.., len) => Some(len.is_some()),
            _ => None,
        });
        (clamps, flat.bounds.iter().filter(|line| line.starts_with("BH 0 6 7 2 ")).count())
    };

    assert_eq!(hash(&text(8, 3)), (Some(false), 1));
    assert_eq!(hash(&text(6, 3)), (Some(false), 1));
    assert_eq!(hash(&text(5, 3)), (Some(true), 0));
    assert_eq!(hash(&text(8, 7)), (Some(true), 0));
}

#[test]
fn a_calldata_word_read_twice_stays_two_nodes_and_all_else_is_shared() {
    use crate::words::{AtOnce, Shared};

    // Arrange: a[1] := w4, then w4 + a[1], with the 4 of each a node.
    let twice = "U 0\nU 3\nanew 1 0\nW 4\nU 1\naset 2 4 3\nW 4\nU 1\naget 5 7\nwadd 6 8\nO 9\n";
    let once = "U 0\nU 3\nanew 1 0\nW 4\nU 1\naset 2 4 3\nU 1\naget 5 6\nwadd 3 7\nO 8\n";
    let options = Options { forward: false, simplify: true, satellites: false, specialize: false, word_bounds: false, stride_bounds: false, hot: true, stops: true, split_reads: false };
    let count = |s: &Shared, node: FNode| s.graph.nodes.iter().filter(|n| **n == node).count();
    let one = U256::from(1);
    // The word is the index, and then a part of it.
    let index = twice.replace("aget 5 7", "aget 5 6");
    let part = twice.replace("aget 5 7\nwadd 6 8\nO 9", "wadd 6 7\naget 5 8\nwadd 6 9\nO 10");
    for (text, words) in [(twice, 2), (once, 1), (&index, 1), (&part, 1)] {
        let p = parse(text);

        // Act
        let shared = Shared::with_required(&p.graph, &p.outputs, &p.bodies, &p.requires, true, AtOnce::Nowhere, options, &p.ran).unwrap();
        let apart = Shared::words_apart(&p.graph, &p.outputs, &p.bodies, &p.requires, options, &p.ran).unwrap();
        let reads = |s: &Shared| (count(s, FNode::Word(4)), s.low.as_ref().unwrap().graph.nodes.iter().filter(|n| **n == FNode::Num(one)).count());

        // Assert
        assert_eq!(reads(&shared), (1, 1));
        assert_eq!(reads(&apart), (words, 1));
        assert_eq!(apart.more_reads(&shared), words - 1);
    }
}
