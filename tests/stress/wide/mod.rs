// Generate an ordered caller with nine independent cuts and an
// uncut tail. The conditional jump to failure spans the whole tail.
pub fn graph(words: usize, table: usize) -> String {
    use std::fmt::Write;
    let mut graph = String::from(
        "U 1\nU 60\neffect Open(96) -\neffect ZeroWords 2 0 1\nW 0\neffect Check 3 4\n",
    );
    let mut rows = String::new();
    let mut prev = 5;
    for i in 0..9 {
        writeln!(rows, "PROC ARRAY 3 1 {} {}", i + 1, prev + 2).unwrap();
        writeln!(graph, "U {:x}\neffect Put {prev} 1 {}", i + 2, prev + 1).unwrap();
        prev += 2;
    }
    for i in 0..words {
        writeln!(graph, "U f{i:063x}\neffect Put {prev} 1 {}", prev + 1).unwrap();
        prev += 2;
    }
    let data = vec!["7"; table].join(",");
    writeln!(
        graph,
        "effect Data({data}) {prev} 4\neffect Return {0} {0}\nO {1}",
        prev + 1,
        prev + 2
    )
    .unwrap();
    graph + &rows
}
