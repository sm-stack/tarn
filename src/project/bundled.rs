//! What `tarn audit` refuses of a contract that is a router and facets: code of
//! a facet that is not the proved one, a theorem with a premise more, and a
//! constructor that looks for other code. tests/facets has what it takes.
use super::{lake, tarn_command, LAKE};
use std::{fs, path::Path, process::Command};

/// `tarn` with a limit that tests/facets is over.
fn tarn(dir: &Path, args: &[&str], success: bool) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_tarn")).current_dir(dir).args(args).env("TARN_SPLIT_LIMIT", "520").output().unwrap();
    let log = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert_eq!(out.status.success(), success, "{args:?}\n{log}");
    log
}

/// tests/facets in a directory of its own.
fn project() -> tempfile::TempDir {
    let tmp = copy("tests/facets");
    // This test constrains the runtime to 520 bytes. Pin the constructor
    // in the temporary package to the two facet hashes measured at that
    // limit on fc9d8113. Never read the expected hashes from the build.
    let file = tmp.path().join("src/Statements.lean");
    let mut text = fs::read_to_string(&file).unwrap();
    for (old, expected) in [
        ("839005f677d1e26f42c4892fb1b6f61679758b436a8fd2ec18c907e3c2a35719",
         "ad2f56dac9a1584ba531f1a496c9014e637932a97ab98e3697ad29d437cb7835"),
        ("eedf51a0b781dc291b6ced8567ba7d605dcbaa4d102952912fecf12d5f93bfa8",
         "6406d770f78668c73b3d93e19942b36f60621d57f1c9715be1e0569498a6d844"),
    ] {
        text = text.replace(old, expected);
        assert_eq!(text.matches(expected).count(), 1);
    }
    fs::write(file, text).unwrap();
    tmp
}

fn copy(from: &str) -> tempfile::TempDir {
    let from = Path::new(env!("CARGO_MANIFEST_DIR")).join(from);
    let tmp = tempfile::tempdir().unwrap();
    fs::create_dir(tmp.path().join("src")).unwrap();
    for file in ["Tarn.toml", "src/Main.lean", "src/Statements.lean", "src/lean-toolchain"] {
        fs::copy(from.join(file), tmp.path().join(file)).unwrap();
    }
    let lakefile = fs::read_to_string(from.join("src/lakefile.toml")).unwrap();
    let (before, path) = lakefile.split_once("path = \"").unwrap();
    let (_, after) = path.split_once('"').unwrap();
    let moved = format!("{before}path = {:?}{after}", Path::new(env!("CARGO_MANIFEST_DIR")).join("formal"));
    fs::write(tmp.path().join("src/lakefile.toml"), moved).unwrap();
    tmp
}

/// A text of the project with `from` for `to` wherever it stands, until the
/// next one is changed.
struct Changed(Vec<(std::path::PathBuf, String)>);

impl Changed {
    fn of(root: &Path, edits: &[(&str, &str, &str)]) -> Self {
        Self(edits.iter().map(|&(file, from, to)| {
            let path = root.join(file);
            let text = fs::read_to_string(&path).unwrap();
            assert!(text.contains(from), "{file} has no {from}");
            fs::write(&path, text.replace(from, to)).unwrap();
            (path, text)
        }).collect())
    }
}

impl Drop for Changed {
    fn drop(&mut self) {
        for (path, text) in self.0.drain(..).rev() { fs::write(path, text).unwrap(); }
    }
}

fn address(code: &[u8]) -> String {
    let init = tarn::pack::init_code(code).unwrap();
    format!("0x{}", evmrun::to_hex(evmrun::create2_address(evmrun::PROXY, &[0; 32], &init).as_slice()))
}

#[test]
fn an_audit_of_a_router_refuses_other_codes_premises_and_constructors() {
    // Arrange
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = project();
    let root = tmp.path();
    let log = tarn(root, &["build"], true);
    assert!(log.contains("Bundled.bytecode Tx kernel type checked [propext, Quot.sound]")
        && log.contains("Created.bytecode Tx kernel type checked [propext, Quot.sound]"), "{log}");
    let hex = |file: &str| fs::read_to_string(root.join("out").join(file)).unwrap().trim().to_owned();
    let (facet, router, creation) = (hex("Facet0.hex"), hex("Witness.hex"), hex("Creation.hex"));
    let flipped = |hex: &str, at: usize| {
        let mut code = evmrun::from_hex(hex);
        code[at] ^= 1;
        evmrun::to_hex(&code)
    };
    // Both ways to the theorem: for an export, and for an audit.
    let refused = |edits: &[(&str, &str, &str)], why: &str| {
        let _changed = Changed::of(root, edits);
        for args in [&["build", "--proof-only"][..], &["audit"]] {
            let log = tarn(root, args, false);
            assert!(log.contains(why) && !log.contains("fresh Tx replay passed") && !log.contains("Exported"), "{args:?}: no {why} in\n{log}");
        }
    };

    // Act and assert: one file alone.
    let other = flipped(&facet, 40);
    let (at, elsewhere) = (address(&evmrun::from_hex(&facet)), address(&evmrun::from_hex(&other)));
    refused(&[("out/Facet0.hex", &facet, &other)], &format!("the code of facet 0 belongs at {elsewhere}, and the build has it at {at}"));
    refused(&[("out/facets.json", &at, &elsewhere)], &format!("the code of facet 0 belongs at {at}"));
    refused(&[("out/Creation.hex", &creation, &flipped(&creation, 0))], "runtime mismatch at byte 0");
    // Files that agree with each other, but not with what was proved.
    refused(&[("out/Facet0.hex", &facet, &other), ("out/facets.json", &at, &elsewhere)], "facet 0: runtime mismatch at byte 40");
    let bad = flipped(&router, 0);
    refused(&[("out/Creation.hex", &router, &bad), ("out/Witness.hex", &router, &bad)], "runtime mismatch at byte 0");
    // One facet for both.
    let second = address(&evmrun::from_hex(&hex("Facet1.hex")));
    refused(&[("out/Facet1.hex", &hex("Facet1.hex"), &facet), ("out/facets.json", &second, &at)], &format!("two facets at {at}"));

    // A premise more. The proof passes, and Statements does not say it again.
    let theorem = fs::read_to_string(root.join("src/Bundled/Theorem.lean")).unwrap();
    let from = theorem.find("theorem bytecode ").unwrap();
    let premise = theorem[from..].replacen("(real : cd.Padded)", "(real : cd.Padded) (_free : cd.value = 0)", 1);
    let split = fs::read_to_string(root.join("src/Statements.lean")).unwrap();
    let hand = &split[split.find("theorem split ").unwrap()..split.find("/-- No two of the premises").unwrap()];
    let printed = &split[split.find("/-- info: 'split'").unwrap()..split.find("namespace Created").unwrap()];
    refused(&[("src/Bundled/Theorem.lean", &theorem[from..], &premise), ("src/Statements.lean", hand, "def unread := 0 "), ("src/Statements.lean", printed, "")],
        "compiled theorem of the router and its facets has the wrong kernel type");

    // A constructor that takes other code at the address of a facet, with a
    // prologue that is proved to do so.
    let hash = evmrun::to_hex(&evmrun::keccak(&evmrun::from_hex(&facet)));
    let wrong = flipped(&hash, 31);
    refused(&[("src/Bundled/Constructor.lean", &hash, &wrong), ("src/Creation.lean", &hash, &wrong), ("out/Creation.hex", &hash, &wrong), ("src/Statements.lean", &hash, &wrong)],
        "Bundled.create is not the constructor of Main after a test of each facet");

    // The names of that test, where nothing says that they are the library's.
    let main = fs::read_to_string(root.join("src/Main.lean")).unwrap();
    let made = main.lines().find(|l| l.starts_with("tx_constructor create ")).unwrap();
    // Preserve the public aliases used by the generated modules while
    // removing the constructor commands from the transitive imports.
    let without = include_str!("../../formal/Tarn.lean").replace(
        "import Tarn.Tx.Constructor", "import Tarn.Tx.Dispatch\nimport Tarn.Tx.Image");
    refused(&[("src/Main.lean", "import Tarn\n", &without),
        ("src/Main.lean", made, "def create (_ _ : List Nat) : Tx (List Nat) := pure []"),
        ("src/Statements.lean", "import Bundled\n", "import Bundled.Theorem\n"), ("src/Statements.lean", "import Tarn.Tx.Constructor\n", ""),
        ("src/Statements.lean", &split[split.find("namespace Created").unwrap()..], "")],
        "Statements must import Tarn.Tx.Constructor");

    // A module that no build writes, however deep, with its object.
    let formal = root.join("src");
    let object = formal.join(".lake/build/lib/lean/Bundled/Sub/Extra.olean");
    fs::create_dir(formal.join("Bundled/Sub")).unwrap();
    fs::write(formal.join("Bundled/Sub/Extra.lean"), "def extra := 1\n").unwrap();
    let out = lake(&formal).args(["build", "+Bundled.Sub.Extra"]).output().unwrap();
    assert!(out.status.success() && object.exists(), "{}", String::from_utf8_lossy(&out.stdout));
    let log = tarn(root, &["audit"], false);
    assert!(log.contains("src/Bundled/Sub/Extra.lean is no module of the last build") && !log.contains("fresh Tx replay passed"), "{log}");
    assert!(!object.exists(), "the audit kept its object");
    fs::remove_dir_all(formal.join("Bundled/Sub")).unwrap();

    // What it was still passes, and no bridge knows a router.
    tarn(root, &["build", "--proof-only"], true);
    let log = tarn(root, &["audit", "--ethlib"], false);
    assert!(log.contains("--ethlib does not take a contract that is a router and facets"), "{log}");
    tarn_command(root, &["build", "--no-verify"], true);
    assert!(!root.join("out/facets.json").exists() && !root.join("src/Bundled.lean").exists(), "one code again");
}

#[test]
fn a_router_scout_alone_retries_the_split_without_rebuilding_the_monolith() {
    // Arrange: keep both Lake and the planner real. Only the router scout
    // overestimates, by more than moving every method could save.
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = copy("tests/facets/refill");
    let root = tmp.path();
    let wrapper = root.join("lake");
    fs::write(&wrapper, r#"#!/bin/sh
set -eu
export PATH="$REAL_PATH"
if [ "$1" = --keep-toolchain ]; then
  case "$*" in
    *'--run .lake/TxExport.lean '*|*'env .lake/build/bin/TxExport '*) echo export >> ../calls ;;
    *'--run .lake/TxSplit.lean '*)
      echo "split ${TARN_FULL_SEARCH:-0}" >> ../calls
      if [ "${TARN_FULL_SEARCH:-0}" = 1 ]; then
        cmp ../original.price ../out/Witness.price
        test ! -e ../out/Witness.hex
      else
        cp ../out/Witness.price ../original.price
      fi
      export TARN="$6"
      shift 6
      exec lake --keep-toolchain env lean --run .lake/TxSplit.lean "$0" "$@" ;;
  esac
  exec lake "$@"
fi
case " $* " in
  *' --router 1 '*)
    case " $* " in
      *' --scout '*)
        echo scout >> ../calls
        echo '99999 400 99999' > ../out/Witness.scout
        echo router > ../out/Witness.price
        exit 0 ;;
      *) echo full >> ../calls ;;
    esac ;;
esac
exec "$TARN" "$@"
"#).unwrap();
    assert!(Command::new("chmod").arg("+x").arg(&wrapper).status().unwrap().success());
    let paths = std::env::var_os("PATH").unwrap();
    let path = std::env::join_paths([root.to_owned()].into_iter().chain(std::env::split_paths(&paths))).unwrap();

    // Act: the monolith is just over the limit and gets a complete search.
    let out = Command::new(env!("CARGO_BIN_EXE_tarn")).current_dir(root).args(["build", "--no-verify"])
        .env("PATH", path).env("REAL_PATH", paths).env_remove("TARN_FULL_SEARCH")
        .env("TARN_SPLIT_LIMIT", "352").output().unwrap();
    let log = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));

    // Assert: one export, one refused split, then only full router layouts.
    assert!(out.status.success() && log.contains("[facets] the router, "), "{log}");
    let calls = fs::read_to_string(root.join("calls")).unwrap();
    let full = calls.strip_prefix("export\nsplit 0\nscout\nsplit 1\n").expect(&calls);
    assert!(!full.is_empty() && full.lines().all(|line| line == "full"), "{calls}");
    assert!(root.join("out/facets.json").is_file() && root.join("out/Witness.hex").is_file());
}

/// Stands between TxSplit.lean and the optimizer. Once a first layout of the
/// router fits, `$MODE` says which later one is refused or said to share code.
/// `$LOG` has the schedule that each layout of the router left, and that each
/// replay starts from. A router that the scout calls too large has none.
const BETWEEN: &str = r#"#!/bin/sh
if [ "$1" != lean ]; then exec "$TARN" "$@"; fi
case " $* " in *" --fast 1 "*) kind=fast;; *" --replay 1 "*) kind=replay;; *) kind=full;; esac
refuse() { echo refused >&2; exit 1; }
once() { [ ! -e "$LOG.once" ] && touch "$LOG.once"; }
schedule=../out/Witness.schedule
if [ "$4 $kind" = "Witness full" ]; then
  case " $* " in *" --scout "*) echo scout;; *) echo full;; esac >> "$LOG.router"
fi
if [ "$4 $kind" = "Witness replay" ]; then echo "replay $(cat $schedule)" >> "$LOG"; fi
if [ "$MODE $4 $kind" = "back Witness full" ] && [ -e "$LOG.fits" ]; then refuse; fi
if [ "$MODE $4" = "facet Facet0" ] && once; then refuse; fi
"$TARN" "$@" || exit $?
if [ -e "../out/$4.scout" ]; then exit 0; fi
if [ "$4 $kind" = "Witness full" ]; then
  if [ -e "$LOG.fits" ]; then echo "back $(cat $schedule)" >> "$LOG"
  elif [ "$(tr -d '\n' < ../out/Witness.hex | wc -c)" -le "$((ROOM * 2))" ]; then
    touch "$LOG.fits"; echo "fits $(cat $schedule)" >> "$LOG"
  fi
fi
if [ "$MODE $4 $kind" = "shared Witness replay" ]; then
  # The rounds of the router with the views, which are those before a retry.
  if [ "$(tail -n 1 "$LOG")" != "replay $(sed -n 's/^fits //p' "$LOG")" ]; then
    sed -i.bak 's/^shared 0/shared 1/' ../out/Witness.price
  fi
fi
exit 0
"#;

#[test]
fn a_router_that_methods_cannot_come_back_to_is_the_one_before() {
    // Arrange: tests/facets/refill, whose two views come back.
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = copy("tests/facets/refill");
    let root = tmp.path();
    let build = |args: &[&str], limit: &str| {
        let out = Command::new(env!("CARGO_BIN_EXE_tarn")).current_dir(root).args(args).env("TARN_SPLIT_LIMIT", limit).output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).unwrap()
    };
    // The split writes its script, and the one code has the price that it reads.
    let room = 320;
    let limit = (room + 32).to_string(); // One immutable word follows the router.
    let room = room.to_string();
    let log = build(&["build", "--no-verify"], &limit);
    assert!(log.contains("[facets] the router, ") && log.contains("3 of 4 methods"), "{log}");
    build(&["build", "--no-verify"], "24576");
    let whole = fs::read(root.join("out/Witness.price")).unwrap();
    let size = fs::read_to_string(root.join("out/Witness.hex")).unwrap().trim().len() / 2;
    let between = root.join("between.sh");
    fs::write(&between, BETWEEN).unwrap();
    assert!(Command::new("chmod").arg("+x").arg(&between).status().unwrap().success());

    let split = |mode: &str| {
        fs::write(root.join("out/Witness.price"), &whole).unwrap();
        let log = root.join(format!("{mode}.log"));
        let out = lake(&root.join("src")).args(["env", "lean", "--run", ".lake/TxSplit.lean"]).arg(&between)
            .args([&size.to_string(), &room, &limit, "2", "--runs", "200", "--byte-gas", "1530", "--fit", &room])
            .env("ROOM", &room)
            .args(["--weight", "0xbff7a00b=100", "--weight", "0xb4bb58fb=2"])
            .env("TARN_FULL_SEARCH", if mode == "recovery" { "1" } else { "0" })
            .env("TARN", env!("CARGO_BIN_EXE_tarn")).env("MODE", mode).env("LOG", &log).output().unwrap();
        let said = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "{mode}: {said}");
        let codes = ["Witness.hex", "Facet0.hex"].map(|file| fs::read_to_string(root.join("out").join(file)).unwrap());
        (said, codes, fs::read_to_string(log).unwrap())
    };

    // Files of the user beside those of the layouts, and one that a facet left.
    let own = ["Facet0.sol", "Facet0.keep", "Facet0.previous.hex", "Facet1.backup", "FacetsDeploy.sol", "Facet0Notes.hex", "Facet05.hex", "Facet1_000.lean"].map(|file| root.join("out").join(file));
    for file in &own { fs::write(file, "mine").unwrap(); }
    let stale = root.join("out/Facet9.runtime.hex");

    // Act
    let (kept, back, _) = split("none");
    let (_, recovered, _) = split("recovery");
    let (refused, plain, _) = split("back");
    fs::write(&stale, "00").unwrap();
    let (facet, after_facet, facet_log) = split("facet");
    assert!(!stale.exists(), "a file of a refused facet stayed");
    let (shared, after_shared, shared_log) = split("shared");

    // The first cut may scout. Every router on recovery needs a real layout.
    let normal = fs::read_to_string(root.join("none.log.router")).unwrap();
    let recovery = fs::read_to_string(root.join("recovery.log.router")).unwrap();
    assert!(normal.starts_with("scout\n"), "{normal}");
    assert!(!recovery.is_empty() && recovery.lines().all(|line| line == "full"), "{recovery}");
    assert_eq!(back, recovered);

    // Assert: the views are in the router, or all three methods in the facet.
    let views = ["0x2c4e722e", "0x47799da8"];
    let line = |said: &str| said.lines().find(|line| line.contains("[facets] Facet0 at ")).unwrap().to_owned();
    assert!(kept.contains("3 of 4 methods") && !views.iter().any(|id| line(&kept).contains(id)), "{kept}");
    for said in [&refused, &facet, &shared] {
        assert!(said.contains("1 of 4 methods") && views.iter().all(|id| line(said).contains(id)), "{said}");
    }
    assert!(!refused.contains("no method comes back"), "refused before any address: {refused}");
    assert!(facet.contains("no method comes back into the router: the optimizer exited with 1"), "{facet}");
    assert!(shared.contains("no method comes back into the router: the router shares code"), "{shared}");
    for file in &own { assert_eq!(fs::read_to_string(file).unwrap(), "mine", "{}", file.display()); }
    assert_ne!(back, plain);
    assert_eq!(plain, after_facet);
    assert_eq!(plain, after_shared);
    // The router of before is laid out by its own schedule, not by one that the
    // refused router left.
    for (log, refused_first) in [(facet_log, false), (shared_log, true)] {
        let of = |key: &str| log.lines().filter_map(|line| line.strip_prefix(key)).collect::<Vec<_>>();
        // The two views can return in separate rounds. Settlement starts
        // with the schedule after the last successful refill.
        let (fits, back, replayed) = (of("fits ")[0], *of("back ").last().unwrap(), of("replay "));
        assert_ne!(fits, back, "{log}");
        assert_eq!(replayed[0], if refused_first { back } else { fits }, "{log}");
        assert!(replayed.contains(&fits) && *replayed.last().unwrap() != back, "{log}");
    }
}

#[test]
fn code_that_is_shared_by_choice_is_said_beside_its_price() {
    // Arrange: under the limit, so that nothing has to be shared.
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = project();
    let root = tmp.path();
    let manifest = fs::read_to_string(root.join("Tarn.toml")).unwrap();
    let says = |flags: &[&str], line: &str| {
        let price = fs::read_to_string(root.join("out/Witness.price")).unwrap();
        assert!(price.contains("\nover 0\n") && price.contains(line), "{flags:?}: {price}");
        assert_eq!(root.join("out/Witness.sites").exists(), line == "\nshared 1\n", "{flags:?}");
    };

    // Act and assert
    for (key, flags, line) in [("", &["--runs", "5000"], "\nshared 0\n"), ("", &["--opt", "size"], "\nshared 1\n"), ("max_regress = 200\n", &["--runs", "1"], "\nshared 1\n")] {
        fs::write(root.join("Tarn.toml"), format!("{key}{manifest}")).unwrap();
        tarn_command(root, &[&["build", "--no-verify"][..], flags].concat(), true);
        says(flags, line);
    }
}

#[test]
fn a_facet_that_asks_ecrecover_is_proved_and_does_what_the_one_code_does() {
    // Arrange: tests/facets/recover as one code, and with `sign` in a facet.
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = copy("tests/facets/recover");
    let root = tmp.path();
    let code = |file: &str| evmrun::load_code(root.join("out").join(file).to_str().unwrap());
    let run = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_tarn")).current_dir(root).args(args).env("TARN_SPLIT_LIMIT", "300").output().unwrap();
        let log = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "{args:?}\n{log}");
        log
    };
    tarn_command(root, &["build", "--no-verify"], true);
    let one = code("Witness.hex");

    // Act
    let built = run(&["build"]);
    let audited = run(&["audit"]);

    // Assert: the call of ecrecover and its REVERT are in the facet alone, with
    // a mark in the four bytes that the layout left.
    assert!(built.contains("Bundled.bytecode Tx kernel type checked [propext, Quot.sound]"), "{built}");
    assert!(audited.contains("fresh Tx replay passed"), "{audited}");
    let (router, facet) = (code("Witness.hex"), code("Facet0.hex"));
    let asks = |code: &[u8]| code.windows(4).position(|w| w == [0x5f, 0x19, 0xfa, 0x61]);
    assert!(asks(&router).is_none() && asks(&one).is_some());
    let end = asks(&facet).expect("a call of ecrecover") + 9;
    assert_eq!((facet[end], facet[end + 3], facet[end + 4]), (0x61, 0x56, 0x5b), "{}", evmrun::to_hex(&facet));

    // A signature that is that of the key at `signer`, for 28 alone.
    let word = |x: u64| format!("{x:064x}");
    let sign = |v: u64, x: u64| evmrun::from_hex(&[
        &evmrun::to_hex(&evmrun::keccak(b"sign(bytes32,uint8,bytes32,bytes32,uint256)")[..4]),
        "456e9aea5e197a1f1af7a3e85a3212fa4049a3ba34c2289b4c860fc0b0c64ef3", &word(v),
        "9242685bf161793cc25603c231bc2f568eb630ea16aa137d2664ac8038825608",
        "4f8ae3bd7535248d0bd448298cc2e2071e56992d0774dc340c368ae950852ada", &word(x)].concat());
    let signer = format!("{:0>64}", "7156526fbd7a3c72969b54f64e42c10fbb768c8a");
    let refused = format!("{}{}", evmrun::to_hex(&evmrun::keccak(b"NotASigner(uint256)")[..4]), word(29));
    let [mut whole, mut split] = [&one, &router].map(|code| evmrun::World::new(code));
    split.create(&[0; 32], &tarn::pack::init_code(&facet).unwrap()).unwrap();
    // The second needs an `x` of two, so it reverts with no data. 256 is no
    // uint8, and four bytes are no call of `sign`.
    let calls = [(sign(28, 1), true, signer.clone()), (sign(28, 1), false, String::new()), (sign(28, 7), true, signer),
        (sign(29, 7), false, refused), (sign(256, 7), false, String::new()), (sign(28, 7)[..4].to_vec(), false, String::new())];
    for (at, (data, succeeds, expected)) in calls.into_iter().enumerate() {
        let [old, new] = [&mut whole, &mut split].map(|world| {
            let result = world.transact(Default::default(), Default::default(), &data).0;
            let output = result.output().map(|bytes| evmrun::to_hex(bytes));
            (result.is_success(), output, result.logs().to_vec(), world.storage(evmrun::TARGET))
        });
        assert_eq!(old, new, "call {at}");
        assert_eq!((new.0, new.1), (succeeds, Some(expected)), "call {at}");
    }

    // A replacement of the generated join must be attributed to that
    // module before Lake could elaborate the injected command.
    let file = root.join("src/Bundled/Facet0Runs.lean");
    let source = fs::read_to_string(&file).unwrap();
    fs::write(file, format!("{source}\nexample : Nat := missingFacetProof\n")).unwrap();
    let failed = tarn_command(root, &["audit"], false);
    assert!(failed.contains("src/Bundled/Facet0Runs.lean has no checked siblings"), "{failed}");
    assert!(!failed.contains("fresh Tx replay passed"), "{failed}");
}

/// A claim travels with its Lean sources. Even without a deployable bundle,
/// no final Lake target may be the first to build the proof siblings.
#[test]
fn claim_builds_reachable_siblings_without_deployment_artifacts() {
    use std::os::unix::fs::PermissionsExt;
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = project();
    let dir = tmp.path();
    let src = dir.join("src");
    let bundle = src.join("Bundled");
    fs::create_dir(&bundle).unwrap();
    fs::write(src.join("Statements.lean"), "import Bundled.RouterRuns\nimport Bundled.Facet0Runs\ntheorem Bundled.bytecode : True := trivial\n").unwrap();
    for run in ["RouterRuns", "Facet0Runs", "Facet1Runs"] {
        fs::write(bundle.join(format!("{run}Data.lean")), "import Init\n").unwrap();
        let mut imports = String::new();
        for i in 1..=3 {
            fs::write(bundle.join(format!("{run}Part{i}.lean")), format!("import Bundled.{run}Data\n")).unwrap();
            imports.push_str(&format!("import Bundled.{run}Part{i}\n"));
        }
        fs::write(bundle.join(format!("{run}.lean")), imports).unwrap();
    }
    let wrapper = dir.join("lake");
    fs::write(&wrapper, "#!/bin/sh\necho \"$*\" >> \"$LOG\"\nPATH=$ORIGINAL_PATH exec lake \"$@\"\n").unwrap();
    fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o755)).unwrap();
    let log = dir.join("targets");
    let path = std::env::var_os("PATH").unwrap();
    let paths = std::env::join_paths([dir].into_iter().map(Path::to_path_buf).chain(std::env::split_paths(&path))).unwrap();
    for missing_hex in [false, true] {
        if missing_hex {
            fs::create_dir(dir.join("out")).unwrap();
            fs::write(dir.join("out/facets.json"), r#"[{"address":"0x0","selectors":[],"code":"Facet0.hex"}]"#).unwrap();
        }
        fs::write(&log, "").unwrap();
        let out = Command::new(env!("CARGO_BIN_EXE_tarn")).current_dir(dir)
            .env("PATH", &paths).env("ORIGINAL_PATH", &path).env("LOG", &log).env("LEAN_NUM_THREADS", "1")
            .args(["audit", "--claim", "Statements.Bundled.bytecode"]).output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let commands = fs::read_to_string(&log).unwrap();
        let (before, _) = commands.split_once("build +Statements").expect("claim target");
        for run in ["RouterRuns", "Facet0Runs"] {
            for i in 1..=3 {
                assert!(before.lines().any(|line| line.ends_with(&format!("build +Bundled.{run}Part{i}"))), "{commands}");
            }
        }
        assert!(!commands.contains("Facet1Runs"), "{commands}");
    }
}

// Record the probe's owner list and the commands Lake actually receives.
#[cfg(unix)]
fn packed_replay(dir: &Path) -> String {
    use std::os::unix::fs::PermissionsExt;
    let tmp = tempfile::tempdir().unwrap();
    let wrapper = tmp.path().join("lake");
    fs::write(&wrapper, r#"#!/bin/sh
export PATH="$ORIGINAL_PATH"
args="$*"
case "$args" in
  *"env lean .lake/TxProbe.lean")
    lake "$@" > "$PROBE"; result=$?
    cat "$PROBE"; exit "$result" ;;
  *"env leanchecker "*) echo "${args#*env leanchecker }" >> "$CHECKS" ;;
esac
exec lake "$@"
"#).unwrap();
    fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o755)).unwrap();
    let path = std::env::var_os("PATH").unwrap();
    let paths = std::env::join_paths([tmp.path().to_path_buf()].into_iter().chain(std::env::split_paths(&path))).unwrap();
    let probe = tmp.path().join("probe");
    let checks = tmp.path().join("checks");
    let out = Command::new(env!("CARGO_BIN_EXE_tarn")).current_dir(dir).arg("audit")
        .env("TARN_SPLIT_LIMIT", "520").env("PATH", paths).env("ORIGINAL_PATH", path)
        .env("PROBE", &probe).env("CHECKS", &checks).output().unwrap();
    let log = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(out.status.success(), "{log}");
    let probe = fs::read_to_string(probe).unwrap();
    let owners: Vec<String> = serde_json::from_str(probe.lines().find_map(|l| l.strip_prefix("Tx copies ")).unwrap()).unwrap();
    for expected in ["Tarn.Tx.Asking", "Tarn.Tx.PageCheck"] {
        assert!(owners.iter().any(|owner| owner == expected), "{owners:?}");
    }
    let calls = fs::read_to_string(checks).unwrap();
    assert_eq!(calls.lines().next(), Some("--fresh Main"));
    for owner in owners {
        let target = if owner == "Main" { "--fresh Main" } else { &owner };
        assert_eq!(calls.lines().filter(|&l| l == target).count(), 1, "{owner}: {calls}");
    }
    log
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn packed_claim_requires_exactly_the_largest_deployed_prefix() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = project();
    let dir = tmp.path();
    fs::write(dir.join("Tarn.toml"), "name = 'frame'\nentry = 'dispatch'\n").unwrap();
    let mut main = String::from("import Tarn\nopen Tarn.Surface\nopen scoped Tarn.Surface.WordOps\n\ndef verify : Pure (List Nat) := tarn_do\n  unchecked do\n    let mut x ← Pure.loadWord 0\n");
    for i in 1..=24 {
        main.push_str(&format!("    for i in [0:{}] do x := x*{} + (← Pure.loadWord (32*i+{i}))\n",i+2,i+1));
    }
    main.push_str("    return [x]\n\ndef dispatch : Tx (List Nat) := Tarn.Tx.View.toTx (liftM verify)\nplain_kernel dispatch\n");
    fs::write(dir.join("src/Main.lean"), main).unwrap();
    fs::write(dir.join("src/Statements.lean"), "import Main\nimport Witness\n#print axioms Verified.bytecode\n").unwrap();
    tarn(dir, &["build"], true);
    #[cfg(unix)]
    let log = packed_replay(dir);
    #[cfg(not(unix))]
    let log = tarn(dir, &["audit"], true);
    assert!(log.contains("fresh Tx replay passed") && !log.contains("In one process"), "{log}");
    let bound = log.split_once("Packed calls require cd.size + ").unwrap().1.split_whitespace().next().unwrap().parse::<usize>().unwrap();
    assert!(bound > 0);
    // The transfer rule does not consume next or stop. Even these fields
    // must agree with the independent decoding of the packed boundaries.
    let file = "src/Witness/Page0Data.lean";
    let data = fs::read_to_string(dir.join(file)).unwrap();
    let before = data.split_once(" .send)").unwrap().0;
    let (_, stop) = before.rsplit_once(' ').unwrap();
    let start = before.rsplitn(3, ' ').nth(1).unwrap();
    let from = format!(" {start} {stop} .send)");
    for to in [format!(" {} {stop} .send)", start.parse::<usize>().unwrap()+1),
               format!(" {start} {} .send)", stop.parse::<usize>().unwrap()+1)] {
        let _changed = Changed::of(dir, &[(file, &from, &to)]);
        let log = tarn(dir, &["audit"], false);
        assert!(log.contains("Witness.Page0Data differs from the generated page check"), "{log}");
    }
    // A proof-neutral change still breaks canonical regeneration.
    for module in ["FlatData0", "FlatData", "FlatPart1", "Flat"] {
        let file = format!("src/Witness/{module}.lean");
        let text = fs::read_to_string(dir.join(&file)).unwrap();
        assert!(!text.contains("PageSegments") && !text.contains("tx_segments"));
        let _changed = Changed::of(dir, &[(&file, "8000000", "8000001")]);
        let log = tarn(dir, &["audit"], false);
        assert!(log.contains(&format!("Witness.{module} differs from the generated")), "{log}");
    }
    // The standalone constructor and the deployment library must both
    // check the accounts that the packed theorem assumes.
    let read = |file: &str| evmrun::from_hex(&fs::read_to_string(dir.join("out").join(file)).unwrap());
    let manifest: serde_json::Value = serde_json::from_slice(&fs::read(dir.join("out/bundle.json")).unwrap()).unwrap();
    let init = read("frame.creation.hex");
    let mut world = evmrun::World::new(&[]);
    let salt = [0; 32];
    assert!(matches!(world.create(&salt, &init), Err(e) if e.contains("reverted")));
    for (i, page) in manifest["satellites"].as_array().unwrap().iter().enumerate() {
        let deployed = world.create(&salt, &read(&format!("sat_{i}.creation.hex"))).unwrap();
        assert_eq!(evmrun::to_hex(deployed.at.as_slice()), page["address"]);
    }
    let root = world.create(&salt, &init).unwrap();
    assert_eq!(evmrun::to_hex(root.at.as_slice()), manifest["main"]["address"]);
    assert_eq!(root.code, read("frame.hex"));
    // A stricter premise is still sufficient for the kernel proof. The
    // independent audit must reject it because it changes the claim.
    let from = format!("cd.size + {bound} <");
    let to = format!("cd.size + {} <",bound+32);
    let _changed = Changed::of(dir,&[("src/Witness/Packed.lean",&from,&to)]);
    let log = tarn(dir,&["audit"],false);
    assert!(log.contains("wrong kernel type"), "{log}");
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn returning_words_use_one_checked_satellite_for_four_callers() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = project();
    let dir = tmp.path();
    fs::write(dir.join("Tarn.toml"), "name = 'returning'\nentry = 'dispatch'\n").unwrap();
    let mut main = String::from("import Tarn\nopen Tarn.Surface\nopen scoped Tarn.Surface.WordOps\n\ndef combine (a b : Nat) : Nat :=\n");
    for i in 0..54 {
        let op = if i % 2 == 0 { "*" } else { "+" };
        main.push_str(&format!("  let a := a {op} b\n"));
    }
    main.push_str("  a

def act : Pure (List Nat) := tarn_do
  let a ← Pure.loadWord 0
  let b ← Pure.loadWord 32
  let c ← Pure.loadWord 64
  let d ← Pure.loadWord 96
  return [combine a b, combine c d, combine b c, combine d a]

def dispatch : Tx (List Nat) := Tarn.Tx.View.toTx (liftM act)
plain_kernel dispatch
");
    fs::write(dir.join("src/Main.lean"), main).unwrap();
    fs::write(dir.join("src/Statements.lean"), "import Main\nimport Witness\n#print axioms Verified.bytecode\n").unwrap();
    let run = |args: &[&str], success| {
        let out = Command::new(env!("CARGO_BIN_EXE_tarn")).current_dir(dir).args(args)
            .env("TARN_SPLIT_LIMIT", "160").env("TARN_PARTS", "0,48").output().unwrap();
        let log = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert_eq!(out.status.success(), success, "{args:?}\n{log}");
        log
    };
    run(&["build", "--fast"], true);
    let addresses: Vec<String> = serde_json::from_slice(&fs::read(dir.join("out/Witness.placed")).unwrap()).unwrap();
    assert_eq!(addresses.len(), 1);
    assert!(!dir.join("out/Witness.packed").exists());
    run(&["build", "--proof-only"], true);
    let log = run(&["audit"], true);
    assert!(log.contains("Packed calls require cd.size + 0 < 2^256"), "{log}");
    assert!(log.contains("fresh Tx replay passed"), "{log}");
    let _changed = Changed::of(dir, &[("out/sat_0.hex", "602035", "604035")]);
    run(&["audit"], false);
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn fixed_update_returns_to_the_original_array() {
    returning_updates("196", 1, &format!("{}    xs[1] := a
    let a := xs[loadWord 64 &&& 3]
{}", mix(29), mix(14)));
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn word_loop_modular_caller_keeps_source_ids_across_a_split() {
    // Dropping the first remainder moves every later effect. The child
    // keeps the source interval and the parent fuses the final addition.
    let code = returning_updates("232", 1, &format!("    let a := Tarn.wmod (a &&& 255) 257
{}    xs[1] := a
    require! xs[loadWord 96 &&& 3] == 0
    for i in [0:2] do
      xs[i] := xs[i] + 2
    let a := xs[loadWord 64 &&& 3]
{}    let a := Tarn.wmod ((a &&& 255) + (b &&& 255)) 257
", mix(29), mix(14)));
    let bytes = evmrun::from_hex(code.trim());
    let mut pc = 0;
    while pc < bytes.len() && bytes[pc] != 0x08 {
        let op = bytes[pc];
        pc += 1 + if (0x60..=0x7f).contains(&op) { usize::from(op - 0x5f) } else { 0 };
    }
    assert!(pc < bytes.len(), "caller did not use ADDMOD");
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn two_array_updates_check_both_accounts() {
    returning_updates("351", 2, &format!("{}    xs[1] := a
    require! xs[loadWord 96 &&& 3] == 0
    for i in [0:2] do
      xs[i] := xs[i] + 2
    let a := xs[1]
{}    xs[2] := a
    let a := xs[loadWord 64 &&& 3]
", mix(48), mix(46)));
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn adjacent_updates_share_the_original_input() {
    let code = returning_updates("225", 2, &format!("{}    xs[1] := a
    let a := xs[loadWord 96 &&& 3]
{}    xs[2] := a
    let a := xs[loadWord 64 &&& 3]
", mix(48), mix(46)));
    assert_eq!(code.matches("365f608037").count(), 1);
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn nested_hash_uses_the_returning_array_length() {
    returning_updates("351", 1, &format!("{}    xs[1] := a
    for i in [0:2] do
      let mut image := Array.replicate 2 (0 : Nat)
      image[0] := xs[i]
      image[1] := xs[1]
      let d ← Pure.keccakArray image 0 2 32
      xs[i] := d
    let a := xs[loadWord 64 &&& 3]
{}", mix(29), mix(14)));
}

fn mix(n: usize) -> String {
    "    let a := a * b\n    let a := a + b\n".repeat(n)
}

fn returning_updates(limit: &str, count: usize, steps: &str) -> String {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = project();
    let dir = tmp.path();
    fs::write(dir.join("Tarn.toml"), "name = 'returning'\nentry = 'dispatch'\n").unwrap();
    let main = format!("import Tarn
open Tarn.Surface
open scoped Tarn.Surface.WordOps

def act : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut xs := Array.replicate 4 (0 : Nat)
    let b := loadWord 32
    let a := loadWord 0
{steps}    return [a]

def dispatch : Tx (List Nat) := Tarn.Tx.View.toTx (liftM act)
plain_kernel dispatch
");
    fs::write(dir.join("src/Main.lean"), main).unwrap();
    fs::write(dir.join("src/Statements.lean"), "import Main\nimport Witness\n#print axioms Verified.bytecode\n").unwrap();
    let run = |args: &[&str], success| {
        let out = Command::new(env!("CARGO_BIN_EXE_tarn")).current_dir(dir).args(args)
            .env("TARN_SPLIT_LIMIT", limit).output().unwrap();
        let log = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert_eq!(out.status.success(), success, "{args:?}\n{log}");
        log
    };
    run(&["build", "--fast"], true);
    let frames = fs::read_to_string(dir.join("out/Witness.satellites")).unwrap();
    assert_eq!(frames.lines().skip(1).count(), count);
    assert!(frames.lines().skip(1).all(|s| s.starts_with("array ")));
    assert!(!dir.join("out/Witness.packed").exists());
    let proof = run(&["build", "--proof-only"], true);
    assert!(proof.contains("Verified.bytecode Tx kernel type checked [propext, Quot.sound]"), "{proof}");
    let log = run(&["audit"], true);
    assert!(log.contains("Packed calls require cd.size + 128 < 2^256"), "{log}");
    assert!(log.contains("fresh Tx replay passed"), "{log}");
    let last = format!("out/sat_{}.hex", count - 1);
    let _changed = Changed::of(dir, &[(&last, "60805f5f37", "60605f5f37")]);
    run(&["audit"], false);
    fs::read_to_string(dir.join("out/Witness.hex")).unwrap()
}

fn prove_word_loop(body: &str) -> String {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = project();
    let dir = tmp.path();
    fs::write(dir.join("Tarn.toml"), "name = 'words'\nentry = 'dispatch'\n").unwrap();
    fs::write(dir.join("src/Main.lean"), format!("import Tarn
open Tarn.Surface
open scoped Tarn.Surface.WordOps

def act : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
{body}
def dispatch : Tx (List Nat) := Tarn.Tx.View.toTx (liftM act)
plain_kernel dispatch
")).unwrap();
    fs::write(dir.join("src/Statements.lean"), "import Main
import Witness
import Tarn.Tx.Segments
open Tarn.Tx
set_option Elab.async false
set_option maxRecDepth 65536
namespace Verified
tx_segments dispatch code witness cuts states
#print axioms Verified.bytecode
end Verified
").unwrap();
    tarn_command(dir, &["build", "--fast"], true);
    let proof = tarn_command(dir, &["build", "--proof-only"], true);
    assert!(proof.contains("Verified.bytecode Tx kernel type checked [propext, Quot.sound]"), "{proof}");
    fs::read_to_string(dir.join("out/Witness.graph")).unwrap()
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn word_loop_bounds_are_strict_for_both_loads_and_stores() {
    let body = "    let mut xs := Array.replicate 8 (0 : Nat)
    let table : Array Nat := #[1, 2, 3, 5, 8]
    for i in [0:5] do
      let r := table[i]
      let j := 4 + (r >>> 254)
      xs[j] := xs[j] + xs[r &&& 7] + r
    return [xs[4]]
";
    let direct = prove_word_loop(body);
    assert!(!direct.contains("wmod "), "{direct}");
    assert_eq!(direct.matches("effect Peek ").count(), 3);
    let guarded = prove_word_loop(&body.replace("replicate 8", "replicate 7"));
    assert_eq!(guarded.matches("wmod ").count(), 2, "{guarded}");
    // A guarded store also has to read the old value.
    assert_eq!(guarded.matches("effect Peek ").count(), 4);
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn word_loop_table_indices_use_the_largest_entry_including_the_boundary() {
    let body = "    let mut xs := Array.replicate 8 (0 : Nat)
    let table : Array Nat := #[1, 2, 3, 5, 7]
    for i in [0:5] do
      let r := table[i]
      xs[r] := xs[r] + r
    return [xs[7]]
";
    let direct = prove_word_loop(body);
    let guarded = prove_word_loop(&body.replace("5, 7]", "5, 8]"));
    assert!(!direct.contains("wmod "), "{direct}");
    assert_eq!(direct.matches("effect Peek ").count(), 2);
    assert!(guarded.contains("wmod "), "{guarded}");
    assert_eq!(guarded.matches("effect Peek ").count(), 3);
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn unbuffered_nested_tables_keep_the_checked_index() {
    let graph = prove_word_loop("    let offsets : Array Nat := #[1, 2, 3, 5, 7]
    let table : Array Nat := #[7, 6, 5, 4, 3, 2, 1, 0]
    let mut acc := loadWord 0
    for i in [0:5] do
      acc := acc + table[offsets[i]]
    return [acc]
");
    assert!(!graph.contains("effect Open"), "{graph}");
    assert!(graph.contains("effect Data(7,6,5,4,3,2,1,0,0)"), "{graph}");
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn word_loop_binds_a_shared_table_read_before_the_inner_head() {
    let graph = prove_word_loop("    let widths : Array Nat := #[1, 2, 4, 2, 8]
    let counts : Array Nat := #[0, 3, 4, 5, 1]
    let mut xs := Array.replicate 8 (0 : Nat)
    let mut acc := loadWord 0
    for i in [0:5] do
      let stride := 2 + widths[i]
      let bits := (1 <<< (8 * widths[i])) - 1
      for _ in [0:(counts[i] &&& 7)] do
        acc := (acc &&& bits) + stride
        xs[i] := xs[i] + acc
    return [acc + xs[3]]
");
    let heads: Vec<_> = graph.match_indices("effect Head ").map(|(i, _)| i).collect();
    assert_eq!(heads.len(), 2);
    let table = "effect Data(1,2,4,2,8)";
    assert_eq!(graph.matches(table).count(), 1);
    assert!(graph[heads[0]..heads[1]].contains(table), "{graph}");
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn a_deep_loop_parks_invariant_array_reads_once() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = project();
    let dir = tmp.path();
    let mut steps = String::new();
    for i in 0..22 {
        steps += &format!("    xs[{i}] := loadWord {}\n", 32 * (i + 1));
    }
    let mut sum = String::from("z");
    for i in 0..22 {
        steps += &format!("    let x{i} := xs[(loadWord {}) &&& 15]\n", 32 * (i + 1));
        sum += &format!(" + x{i}");
    }
    fs::write(dir.join("Tarn.toml"), "name = 'deep'\nentry = 'dispatch'\n").unwrap();
    fs::write(dir.join("src/Main.lean"), format!("import Tarn
open Tarn.Surface
open scoped Tarn.Surface.WordOps

def act : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut xs := Array.replicate 24 (0 : Nat)
{steps}    let mut acc := loadWord 0
    for i in [0:32] do
      acc := (acc * 3) + x0 + x1 + i
      xs[i &&& 15] := acc
    let z := xs[acc &&& 15]
    return [{sum}]

def dispatch : Tx (List Nat) := Tarn.Tx.View.toTx (liftM act)
plain_kernel dispatch
")).unwrap();
    fs::write(dir.join("src/Statements.lean"), "import Main
import Witness
import Tarn.Tx.Segments
open Tarn.Tx
set_option Elab.async false
set_option maxRecDepth 65536
namespace Verified
tx_segments dispatch code witness cuts states
#print axioms Verified.bytecode
end Verified
").unwrap();
    tarn_command(dir, &["build", "--fast"], true);
    let code = evmrun::from_hex(fs::read_to_string(dir.join("out/Witness.hex")).unwrap().trim());
    let (out, profile) = evmrun::World::new(&code).profile(&[0; 24 * 32]);
    assert!(out.error.is_none());
    // Reloading the deep stack on each turn took over 4800 accesses.
    assert!(profile.fixed_memory.values().sum::<u64>() < 500);
    let proof = tarn_command(dir, &["build", "--proof-only"], true);
    assert!(proof.contains("Verified.bytecode Tx kernel type checked [propext, Quot.sound]"), "{proof}");
    let bytes = evmrun::to_hex(&code);
    let mut corrupt = code;
    corrupt[0] ^= 1;
    let _changed = Changed::of(dir, &[("src/Witness.lean", &bytes, &evmrun::to_hex(&corrupt))]);
    let replay = lake(&dir.join("src")).args(["build", "+Statements"]).output().unwrap();
    assert!(!replay.status.success());
    assert!(String::from_utf8_lossy(&replay.stdout).contains("blockOk"));
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn repeated_updates_in_an_open_buffer_share_a_checked_body() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = project();
    let dir = tmp.path();
    fs::write(dir.join("Tarn.toml"), "name = 'updates'\nentry = 'dispatch'\n").unwrap();
    let mut steps = String::new();
    for k in 0..3 {
        steps += &format!("    let i := (loadWord {}) &&& 3\n    let a := xs[i]\n", 64 + 32*k);
        steps += &"    let a := a * b + b\n".repeat(14);
        steps += &format!("    xs[i] := a + {}\n", 7+k);
    }
    fs::write(dir.join("src/Main.lean"), format!("import Tarn
open Tarn.Surface
open scoped Tarn.Surface.WordOps

def act : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut xs := Array.replicate 4 (0 : Nat)
    xs[0] := loadWord 0
    let b := loadWord 32
{steps}    let z := xs[(loadWord 160) &&& 3]
    return [z]

def dispatch : Tx (List Nat) := Tarn.Tx.View.toTx (liftM act)
plain_kernel dispatch
")).unwrap();
    fs::write(dir.join("src/Statements.lean"), "import Main
import Witness
import Tarn.Tx.Segments
open Tarn.Tx
set_option Elab.async false
namespace Verified
tx_segments dispatch code witness cuts states
#print axioms Verified.bytecode
end Verified
").unwrap();
    let built = Command::new(env!("CARGO_BIN_EXE_tarn")).current_dir(dir)
        .args(["build", "--fast"]).env("TARN_SPLIT_LIMIT", "355").output().unwrap();
    let log = String::from_utf8_lossy(&built.stdout);
    assert!(built.status.success() && log.contains("[effects] 1 bodies, 3 calls"), "{log}");
    let proof = tarn_command(dir, &["build", "--proof-only"], true);
    assert!(proof.contains("Verified.bytecode Tx kernel type checked [propext, Quot.sound]"), "{proof}");
    let code = fs::read_to_string(dir.join("out/Witness.hex")).unwrap();
    let mut bad = evmrun::from_hex(code.trim());
    // Corrupt the shared store, leaving every relocation intact.
    let store = bad.iter().rposition(|&op| op == 0x52).unwrap();
    bad[store] = 0x53;
    let _changed = Changed::of(dir, &[("src/Witness.lean", code.trim(), &evmrun::to_hex(&bad))]);
    let replay = lake(&dir.join("src")).args(["build", "+Statements"]).output().unwrap();
    assert!(!replay.status.success());
    assert!(String::from_utf8_lossy(&replay.stdout).contains("blockOk"));
}

#[test]
#[ignore = "requires the pinned Lean library"]
fn a_kept_partition_is_laid_out_as_it_was() {
    let _guard = super::lake_guard();
    let tmp = project();
    let root = tmp.path();
    let build = |extra:&[&str]| tarn(root, &[&["build","--no-verify"][..], extra].concat(), true);
    let output = || {
        let mut files = std::collections::BTreeMap::new();
        for entry in fs::read_dir(root.join("out")).unwrap().flatten() {
            let file = entry.file_name().into_string().unwrap();
            if file.starts_with("Facet") || file.starts_with("Witness.") && !file.ends_with(".trace") {
                files.insert(file,fs::read(entry.path()).unwrap());
            }
        }
        files
    };
    let kept = "kept the partition of the last build";
    let source = root.join("src/Main.lean");
    let original = fs::read_to_string(&source).unwrap();
    build(&[]);
    let first = output();
    let codes = || fs::read_dir(root.join(".tarn/cache")).unwrap().flatten()
        .map(|e|e.path().join("codes")).find(|p|p.exists()).unwrap();
    let count = || fs::read_dir(codes()).unwrap().count();
    let n = count();
    assert!(n > 2);
    assert!(!build(&[]).contains(kept));
    assert!(first == output());
    assert_eq!(count(),n);

    let changed = original.replace("W-2","W-3");
    fs::write(&source,&changed).unwrap();
    let log = build(&[]);
    assert!(log.contains(kept),"{log}");
    let edited = output();
    assert!(!build(&["--no-cache"]).contains(kept));
    assert!(edited == output());
    // Model edits that made the saved facet too large or left too much
    // code on the router. The previous table is still a matching one.
    let path = root.join(".tarn/cache/facets.json");
    let saved: serde_json::Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    let ids: Vec<_> = saved["facets"].as_array().unwrap().iter()
        .flat_map(|g| g.as_array().unwrap()).cloned().collect();
    assert!(ids.len() > 1);
    for group in [ids.as_slice(), &ids[..1]] {
        let mut previous = saved.clone();
        previous["graph"] = "previous graph".into();
        previous["facets"] = serde_json::json!([group]);
        fs::write(&path, serde_json::to_vec(&previous).unwrap()).unwrap();
        let log = build(&[]);
        assert!(log.contains("the kept partition no longer fits") && !log.contains(kept), "{log}");
        assert!(edited == output());
    }
    fs::write(&source,&original).unwrap();
    assert!(!build(&["--rebalance-facets"]).contains(kept));
    assert!(first == output());
    fs::write(&source,original.replace("peek(address)","look(address)")).unwrap();
    assert!(!build(&[]).contains(kept));
}
