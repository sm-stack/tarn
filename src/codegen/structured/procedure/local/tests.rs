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
    let linked = assemble(g, root, &[&child], &opt).expect("caller");
    assert_eq!(linked.calls.len(), 2);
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
