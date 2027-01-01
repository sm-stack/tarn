//! Small ordered programs that force the compiler to share complete steps.
use super::{root, Generator, Result};

const HEADER: &str = "import Tarn
open Tarn.Surface
open scoped Tarn.Surface.WordOps

";

const ENTRY: &str = "def act : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut xs := Array.replicate 64 (0 : Nat)
    xs[0] := loadWord 0
";

const END: &str = "    return [xs[loadWord 320 &&& 63]]

def dispatch : Tx (List Nat) := Tarn.Tx.View.toTx (liftM act)
plain_kernel dispatch
";

fn steps() -> String {
    let mut s = String::from(HEADER) + ENTRY;
    for i in 1..=8 {
        s += &format!(
            "    let k := loadWord {}
    for i in [0:32] do
      let a := xs[i]
      xs[i+32] := a + i + k
      xs[i] := a * 7 + k
",
            32 * i
        );
    }
    s + END
}

fn nested() -> String {
    let mut s = String::from(HEADER) + "def mix (a b : Nat) : Nat :=\n";
    s += &"  let a := a * b + b\n".repeat(10);
    s += "  a\n\n";
    s += ENTRY;
    for i in 1..=3 {
        s += &format!("    let b := loadWord {}\n    for i in [0:16] do\n", 32 * i);
        for j in 1..=2 {
            s += &format!("      let a := xs[i]\n      let a := a + {j}\n");
            s += &"      let a := a * b + b\n".repeat(9);
            s += "      xs[i] := a\n";
        }
        s += "      let a := xs[i]\n      xs[i+16] := mix (mix (mix a b) b) b\n";
    }
    s += "    let mut image := Array.replicate 2 (0 : Nat)\n    image[0] := xs[0]\n    image[1] := xs[16]\n    let digest ← Pure.keccakArray image 0 2 32\n    xs[0] := digest\n";
    s + END
}

fn accounts() -> String {
    let mut s = String::from(HEADER) + ENTRY + "    let b := loadWord 32\n";
    for group in 0..3 {
        for j in 0..3 {
            let index = 3 * group + j;
            s += &format!(
                "    let i := loadWord {} &&& 63\n    let a := xs[i]\n",
                64 + 32 * index
            );
            s += &"    let a := a * b + b\n".repeat(16 + 2 * group);
            s += &format!("    xs[i] := a + {}\n", 7 + index);
        }
    }
    s + END
}

// Keep the same repeated update while varying one constraint on its frame.
fn updates(kind: &str) -> String {
    let mut s = String::from(HEADER) + ENTRY;
    s += "    let b := loadWord 32\n    let i := loadWord 64 &&& 63\n";
    let (pad, index) = if kind == "condition" {
        s += "    for j in [0:16] do\n";
        ("      ", "j")
    } else if kind == "forks" {
        s += "    for j in [0:16] do\n      if j = b then break\n";
        ("      ", "j")
    } else {
        ("    ", "i")
    };
    if kind == "scratch" {
        for j in 0..16 {
            s += &format!("    let w{j} := xs[{j}]\n");
        }
    }
    let count = if kind == "condition" { 3 } else { 4 };
    for n in 1..=count {
        s += &format!("{pad}let a{n} := xs[{index}]\n{pad}let a := a{n} + {n}\n");
        if kind == "hashes" {
            s += "    let a ← Pure.keccakPacked [(a,0,32),(b,0,32)]\n";
        }
        s += &format!("{pad}let a := a * b + b\n").repeat(10);
        s += &format!("{pad}xs[{index}] := a\n");
        if kind == "fills" {
            s += &format!(
                "    let mut image{n} := Array.replicate 2 (0 : Nat)
    image{n}[0] := xs[0]
    image{n}[1] := xs[16]
    let digest ← Pure.keccakArray image{n} 0 2 32
    xs[0] := digest\n"
            );
        }
    }
    match kind {
        "condition" => {
            // The last read anchors the fork after both shared updates.
            // Only the two exit tests consume their returned words.
            for n in [3, 1, 2] {
                s += &format!("      if a{n} ≠ 0 then break\n");
            }
            s += "    return [xs[i]]\n";
        }
        "results" => s += "    return [xs[i],a1,a2,a3,a4]\n",
        "scratch" => {
            s += "    let seed := xs[i]\n";
            for j in 0..16 {
                s += &format!("    let seed := seed * b + w{j}\n");
            }
            s += "    return [seed]\n";
        }
        _ => s += "    return [xs[i]]\n",
    }
    s + "\ndef dispatch : Tx (List Nat) := Tarn.Tx.View.toTx (liftM act)\nplain_kernel dispatch\n"
}

pub fn generate(generator: Generator) -> Result {
    let dir = root().join("tests/stress");
    for (name, source) in [
        ("steps", steps()),
        ("nested", nested()),
        ("accounts", accounts()),
    ] {
        generator.emit(dir.join(name).join("src/Main.lean"), source)?;
    }
    for name in [
        "scratch",
        "results",
        "hashes",
        "fills",
        "forks",
        "condition",
    ] {
        generator.emit(dir.join(name).join("src/Main.lean"), updates(name))?;
    }
    Ok(())
}
