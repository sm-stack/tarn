//! `evmrun prof` over two contracts: which one each offset belongs to, and
//! what each frame spent. The sums themselves are tested in `src/frames.rs`.
use std::{fs, process::Command};

const CHILD: &str = "0x0000000000000000000000000000000000000b0b";

#[test]
fn a_profile_names_the_contract_of_each_frame_and_offset() {
    // Arrange: STATICCALL a child that runs PUSH0 POP STOP, then jump to a
    // function at 17 that runs PUSH0 POP and jumps back.
    let dir = std::env::temp_dir().join(format!("evmrun-prof-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let write = |name: &str, text: &str| {
        let path = dir.join(name);
        fs::write(&path, text).unwrap();
        path.to_str().unwrap().to_owned()
    };
    let main = write("main.hex", "5f5f5f5f610b0b5afa50600f6011565b005b5f5056");
    let child = write("child.hex", "5f5000");
    let plan = write("main.plan", "SEG 9 : 1\nFN 4 17 0 0\n");

    // Act
    let out = Command::new(env!("CARGO_BIN_EXE_evmrun"))
        .args(["prof", &main, "cd:", &format!("{CHILD}={child}"), &format!("plan:{plan}"), "pcs:1", "disasm"])
        .output()
        .unwrap();
    fs::remove_dir_all(&dir).unwrap();

    // Assert
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(out.status.success(), "{text}{}", String::from_utf8_lossy(&out.stderr));
    let none = "guards 0 bounds, 0 overflow, 0 check (0 run)";
    for line in [
        format!("  main · entry · 1 entries · 2630 exclusive gas · 2647 inclusive gas · {none}"),
        format!("  main · function 4 · 1 entries · 13 exclusive gas · 13 inclusive gas · {none}"),
        format!("  {CHILD} · entry · 1 entries · 4 exclusive gas · 4 inclusive gas · {none}"),
        "  (main, 0x0008) STATICCALL   n=1     gas=2600 with calls=2604".into(),
        format!("{CHILD} · entry · at {CHILD}"),
    ] {
        assert!(text.lines().any(|l| l == line), "{line}\nin\n{text}");
    }
    assert!(text.contains("gas=2647"), "{text}");
}
