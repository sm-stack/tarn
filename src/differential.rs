//! Differential tests for generated source graphs. Reproduce with
//! ADDER_FUZZ_START=<seed> ADDER_FUZZ_SEEDS=1 cargo test --release --test differential
use adder::graph::{parse, FGraph, FNode, Parsed};
use ruint::aliases::U256;
use std::{env, fs, process::Command};

struct Random(u64);
impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut x = self.0;
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
        x ^ (x >> 31)
    }
    fn word(&mut self) -> U256 {
        U256::from_limbs([self.next(), self.next(), self.next(), self.next()])
    }
}

// Keep arithmetic live by threading the previous result into each op.
// Inputs at 0, 32 and 64 supply two arbitrary words and a small index.
fn generate(seed: u64, r: &mut Random) -> String {
    let mut s = String::from("W 0\nW 32\nW 64\n");
    let k = r.next() % 8 + 1;
    let c = r.word();
    let ops = [
        "wadd", "wsub", "wmul", "wdiv", "wmod", "waddmod", "wmulmod", "shlby", "shrby", "D", "or",
        "xor", "S", "E", "clz",
    ];
    let op = ops[(r.next() % 3) as usize];
    match seed % 5 {
        0 | 1 => {
            let mut a = 0;
            for i in 3..(7 + r.next() % 6) {
                let b = r.next() % i;
                let name = ops[r.next() as usize % ops.len()];
                s += &match name {
                    "clz" => format!("clz {a}\n"),
                    "waddmod" | "wmulmod" => format!("{name} {a} {b} {}\n", r.next() % 3),
                    "shlby" | "shrby" => format!("{name} 2 {a}\n"),
                    _ => format!("{name} {a} {b}\n"),
                };
                a = i;
            }
            if seed % 5 == 0 {
                s += &format!("O {a}\n");
            } else {
                s += &format!(
                    "S 0 1\nZ 2\nT {} {a} 1\nT {} {} 0\nQ 1:abcd\nO {}\n",
                    a + 2,
                    a + 1,
                    a + 3,
                    a + 4
                );
            }
        }
        2 => {
            // One counted loop, including zero turns and a counter read.
            s = format!("B\nWV 0\nWV 1\nU {c:x}\n{op} 0 2\nxor 3 1\nN 4\n{s}WL 0 2 0 0\nO 3\n");
        }
        3 => {
            // In-place updates, conditional version, guarded and failed reads.
            s+=&format!("U {k:x}\nU 0\nanew 3 4\n{op} 0 1\naset 5 2 6\nS 0 1\naite 8 7 5\nalen 9\naget 9 2\nkeccak 10 11\nO 10 11 12\n");
        }
        _ => {
            s=format!("B\nWV 0\nWV 1\n{op} 0 1\nU {c:x}\nxor 2 3\nN 4\n{s}wcall 0 0 0 1\nwcall 0 0 3 2\nO 3 4\n");
        }
    }
    s
}

// Interpret control and persistent arrays directly. Reuse FGraph::eval for
// word operations after substituting the concrete state, before any rewrites.
fn interpret(p: &Parsed, data: &[u8]) -> (bool, Vec<u8>) {
    fn eval(g: &FGraph, p: &Parsed, data: &[u8], vars: &[U256]) -> Vec<U256> {
        use FNode::*;
        let mut scalar = FGraph::over(g.modulus);
        let mut arrays = vec![Vec::<U256>::new(); g.nodes.len()];
        for (id, &node) in g.nodes.iter().enumerate() {
            let value = match node {
                WVar(j) => vars[j as usize],
                WLoop(l, j) => {
                    let lp = &g.loops[l as usize];
                    let body = &p.bodies[lp.body as usize];
                    let v = scalar.eval(data);
                    let mut state: Vec<_> = lp.init.iter().map(|&x| v[x as usize]).collect();
                    for left in (1..=lp.count.map_or(1, |n| v[n as usize].to::<usize>())).rev() {
                        if lp.count.is_some() {
                            state.push(U256::from(left));
                        }
                        let turn = eval(&body.graph, p, data, &state);
                        state = body.next.iter().map(|&x| turn[x as usize]).collect();
                    }
                    state[j as usize]
                }
                ANew(n, x) => {
                    let v = scalar.eval(data);
                    arrays[id] = vec![v[x as usize]; v[n as usize].to::<usize>()];
                    U256::ZERO
                }
                ASet(a, i, x) => {
                    let v = scalar.eval(data);
                    arrays[id] = arrays[a as usize].clone();
                    if let Some(slot) = arrays[id].get_mut(v[i as usize].to::<usize>()) {
                        *slot = v[x as usize];
                    }
                    U256::ZERO
                }
                AIte(c, x, y) => {
                    let take = if scalar.eval(data)[c as usize].is_zero() {
                        y
                    } else {
                        x
                    };
                    arrays[id] = arrays[take as usize].clone();
                    U256::ZERO
                }
                ALen(a) => U256::from(arrays[a as usize].len()),
                AGet(a, i) => arrays[a as usize]
                    .get(scalar.eval(data)[i as usize].to::<usize>())
                    .copied()
                    .unwrap_or_default(),
                Hash(n, words) => {
                    let v = scalar.eval(data);
                    let bytes: Vec<_> = words[..n as usize]
                        .iter()
                        .flat_map(|&w| v[w as usize].to_be_bytes::<32>())
                        .collect();
                    U256::from_be_bytes(evmrun::keccak(&bytes))
                }
                _ => {
                    scalar.nodes.push(node);
                    continue;
                }
            };
            scalar.nodes.push(Num(value));
        }
        scalar.eval(data)
    }
    let v = eval(&p.graph, p, data, &[]);
    for (id, reason, args) in &p.requires {
        if v[*id as usize].is_zero() {
            return (true, reason.iter().copied().chain(args.iter().flat_map(|&a| v[a as usize].to_be_bytes::<32>())).collect());
        }
    }
    (
        false,
        p.outputs
            .iter()
            .flat_map(|&x| v[x as usize].to_be_bytes::<32>())
            .collect(),
    )
}

#[test]
fn differential() {
    let count = |name, default| env::var(name).map_or(default, |s| s.parse::<u64>().unwrap());
    let start = count("ADDER_FUZZ_START", 0);
    let n = count("ADDER_FUZZ_SEEDS", 100);
    assert!(n > 0);
    let tmp = tempfile::tempdir().unwrap();
    for seed in start..start + n {
        let mut r = Random(seed);
        let text = generate(seed, &mut r);
        let p = parse(&text);
        adder::verify_ir::parsed(&p).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        fs::write(tmp.path().join("input.graph"), &text).unwrap();
        let inputs = [
            [U256::MAX, U256::ZERO, U256::ZERO],
            [U256::ZERO, U256::ONE, U256::ONE],
            [r.word(), r.word(), U256::from(r.next() % 10)],
            [r.word(), U256::MAX, U256::from(9)],
        ];
        for flags in [
            "--beam 2 --moves 5 --swap 6 --again 0 --hot 0 --simplify 0",
            "--hot 1 --simplify 1",
            "--expand 2 --simplify 1 --forward 1",
        ] {
            let out = Command::new(env!("CARGO_BIN_EXE_adder"))
                .current_dir(tmp.path())
                .args(["lean", "input.graph", ".", "result", "--verify-ir"])
                .args(flags.split_whitespace())
                .output()
                .unwrap();
            assert!(
                out.status.success(),
                "seed {seed} {flags}\n{text}\n{}",
                String::from_utf8_lossy(&out.stderr)
            );
            let code =
                evmrun::from_hex(&fs::read_to_string(tmp.path().join("result.hex")).unwrap());
            let world = evmrun::World::new(&code);
            for words in inputs {
                let data: Vec<_> = words
                    .into_iter()
                    .flat_map(|x| x.to_be_bytes::<32>())
                    .collect();
                let out = world.call(&data);
                assert!(
                    out.reverted || out.error.is_none(),
                    "seed {seed} {flags} {:?}\n{text}",
                    out.error
                );
                assert_eq!(
                    (out.reverted, out.output),
                    interpret(&p, &data),
                    "seed {seed} {flags} inputs {words:?}\n{text}"
                );
            }
        }
    }
}
