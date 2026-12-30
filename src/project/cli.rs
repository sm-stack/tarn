//! What a person types after `tarn`: the help texts, the options of each
//! command and where a removed command went. It runs nothing. The low-level
//! commands of compiler development are in main.rs, and no help lists them.
use super::*;

pub(super) const HELP: &str = "Usage: tarn <command> [options]

  init     Create a project (--tx for a stateful one)
  check    Elaborate the source and check that Tarn supports it. No code
  build    Compile, check the proof in Lean's kernel, write the ABI and Solidity files
  test     Run the [[test]] cases in revm, or the Forge tests of a stateful project
  audit    Replay the proof afresh and compare deployed bytes with it
  deploy   Check the proof and run the deployment script in Forge

  doctor   Check the tools, the pinned Lean version and the Tarn library

'tarn <command> --help' lists the options of one.";

const INIT: &str = "Usage: tarn init [--tx] <dir> [--rev REV | --local [path]]

Creates Tarn.toml and src/Main.lean, a stateless contract with two tests. The project takes
the Tarn library from GitHub: at the commit of the release if this is a release binary, and
at the tag of its version if this tarn was built from source.

  --tx            A stateful contract: Tarn.toml, a Lake package in formal/ and a Foundry test
  --rev REV       Another release tag or full commit of the library. Use the tarn of that revision
  --local [path]  The library of a Tarn checkout on this machine, for work on Tarn itself
                    tarn init --local <project>         the checkout this tarn was built in
                    tarn init --local <path> <project>  the checkout at <path>";

const CHECK: &str = "Usage: tarn check

Elaborates the entry and checks that Tarn supports it. Writes no bytecode and no proof.";

const BUILD: &str = "Usage: tarn build [options]

Compiles the entry, checks the theorem about the bytes in Lean's kernel and writes the
ABI and the Solidity files. Takes the cheapest layout that has a proof, and leaves no
output if none has.

  --fast             A small layout search for development, and no proof. For stateful projects
                     try one layout and fit it, then search fully before any split
  --no-verify        The whole search, and no proof
  --proof-only       Check and export the bytes of the last build. Compiles only if there are none
  --runs N           Expected calls over the contract's life, for this build
  --allow-oversize   Development only: let the runtime pass the EIP-170 limit of 24,576 B.
                     No chain deploys such code, and tarn audit and tarn deploy refuse it
  --strict-trials    Fail on an internal error in any trial, or on one that was stopped. A
                     stateful build always does, and with this fails on code that the
                     checker does not follow

Stateful projects only:
  --opt gas|size     The least gas or the fewest bytes, for this build

Stateless projects only:
  -j N               Concurrent Lean jobs (default CHECK_JOBS, or one for every 8 GiB of RAM)
  --opt-jobs N       Concurrent layout searches (default the CPUs, up to eight)
  --trial-memory MB  Memory for each process of a trial with other frames (default
                     TARN_TRIAL_MEMORY_MB, or 3500). Past it the build goes on without the trial
  --no-cache         Compile without Tarn's caches
  --verify-ir        Check the compiler's own IR at each stage
  --keep-failed      Keep refused trials under .tarn/failed, up to eight";

const TEST: &str = "Usage: tarn test [--fuzz N] [--trace] [--allow-oversize]
       tarn test --profile [--disasm [frame]] [--allow-oversize]
       tarn test [--fast] [--fuzz N] [--trace] [--allow-oversize] [-- <options of forge test>]

Builds with --fast and runs the [[test]] cases in revm, or checks [[profile]] inputs against
Lean. A case that fails is run once more: where it reverted in the Lean source, through
which functions and in which turn of a loop.

For a stateful project it runs forge test, after a build if the source changed since the
last one, and says where the contract reverted in the tests that failed. There --trace is
-vvvv of Forge, --fuzz N its --fuzz-runs N, and what follows -- goes to Forge as it is:
tarn test -- --match-test testIncrement

  --fast             For a stateful project, use the first layout and check its proof before
                     running Forge. An oversized layout gets the full search before splitting
  --trace            Say so of every case that reverts, and give the frames of each case with
                     their gas
  --fuzz N           Then compare N generated calls with the Lean definition
  --profile          Measure the bytes of the last build instead: gas, calls and guards of each
                     frame, in Main and in every satellite
  --disasm [frame]   With --profile, also each instruction
  --allow-oversize   Development only: run a runtime over the EIP-170 limit of 24,576 B";

const AUDIT: &str = "Usage: tarn audit [options] [file|0xHEX [rom-file|0xHEX]]
       tarn audit --summary [module]
       tarn audit --expanded [name]
       tarn audit --claim <Module.theorem> [--claim <Module.theorem> ...] [--strict-axioms]

Checks the library's pins, replays the proof afresh and compares the runtime, or the
deployed bytes given, with Verified.code. Refuses code over 24,576 B (EIP-170).

  --checker C        Kernel for the replay: leanchecker (default), leap or both
  -j N, --opt-jobs N, --no-cache
                     As in tarn build
  --ethlib[=assume]  Stateful projects: also carry the theorem to frames of Ethereum's EthLib.
                     With =assume, closed STATICCALLs and code copies stay premises
  --fork F           With --ethlib, osaka (default) or glamsterdam
  --invariant <Module.theorem>
                     With --ethlib, also carry an invariant that a Spec proves of the source
                     (Tarn.Tx.Upholds) to every message that EthLib runs

These read, and replay no proof:
  --summary          The ABI routing table, the entry, its axioms and safety notes. For a module
                     of a stateful project, its selectors and event topics
  --expanded         The entry as the macros left it, or the definition named
  --claim            Every definition that a theorem's statement reaches. Fails on any axiom
                     outside the allowed set. Repeated, it compiles once for all of them

In a bare Lake package, with no Tarn.toml:
  tarn audit --tx <entry> <runtime.hex> [--raw-entry]
  tarn audit --summary --tx [module]

'tarn ethlib fetch' downloads the pinned EthLib sources, once for each Tarn checkout.";

const DEPLOY: &str = "Usage: tarn deploy [--rpc-url URL --broadcast]
       tarn deploy [arguments] [--rpc-url URL --broadcast] [-- <options of forge script>]

Checks the proof of the last build and runs the CREATE2 deployment script in Forge, as a
local simulation without the two options. Refuses code over 24,576 B (EIP-170).

The second form is of a stateful project. It takes the constructor's arguments, writes
out/Deploy.s.sol over the library in out/<Name>Deploy.sol and runs it with CREATE. The
key is one of Forge's options: tarn deploy 41 --rpc-url URL --broadcast -- --account NAME
To simulate against a chain and send nothing: tarn deploy 41 -- --rpc-url URL";

const DOCTOR: &str = "Usage: tarn doctor

Reports elan, Lean, Lake, Cargo, Forge and the Tarn library that the project uses.";

/// The help of one command. `--help` alone gives `HELP`.
pub(super) fn help(cmd: &str) -> Option<&'static str> {
    Some(match cmd {
        "init" => INIT,
        "check" => CHECK,
        "build" => BUILD,
        "test" => TEST,
        "audit" => AUDIT,
        "deploy" => DEPLOY,
        "doctor" => DOCTOR,
        _ => return None,
    })
}

/// What to run in place of a command that is no more. It is not run.
pub(super) fn removed(cmd: &str) -> Option<&'static str> {
    Some(match cmd {
        "verify" => "'tarn build' compiles and checks the proof. For the bytes already built, run 'tarn build --proof-only'",
        "inspect" => "Run 'tarn audit --summary', or 'tarn audit --expanded' or 'tarn audit --claim <Module.theorem>'",
        "export" => "'tarn build' writes the ABI and the Solidity files once the proof is checked",
        "ship" => "Run 'tarn build', then 'tarn audit'",
        "profile" => "Run 'tarn test --profile'",
        _ => return None,
    })
}

/// An error in how `cmd` was called, with where its options are listed.
pub(super) fn misuse(cmd: &str, what: impl std::fmt::Display) -> Box<dyn std::error::Error> {
    usage(format!("{what}\nRun 'tarn {cmd} --help' for its options."))
}

/// Where `init` was told to find the library.
#[derive(Debug, PartialEq)]
pub(super) enum Source {
    /// The revision of the binary itself.
    Own,
    Rev(String),
    /// A checkout, or the one that the binary was built in.
    Local(Option<String>),
}

#[derive(Debug, PartialEq)]
pub(super) struct Init {
    pub(super) dir: PathBuf,
    pub(super) tx: bool,
    pub(super) source: Source,
}

impl Init {
    /// One word is the directory. With two the one right after `--local` is
    /// its path.
    pub(super) fn parse(args: &[String]) -> Result<Self> {
        let wrong = |what: &str| misuse("init", what);
        let (mut tx, mut rev, mut local, mut words) = (false, None, None, Vec::new());
        let mut args = args.iter().map(String::as_str).peekable();
        while let Some(arg) = args.next() {
            let again = match arg {
                "--tx" => std::mem::replace(&mut tx, true),
                "--rev" => {
                    let name = args.next().filter(|rev| !rev.is_empty() && !rev.starts_with('-'))
                        .ok_or_else(|| wrong("--rev expects a tag or a commit"))?;
                    // What every command of the project would refuse.
                    clone::named(name).map_err(|e| wrong(&e))?;
                    rev.replace(name.to_owned()).is_some()
                }
                "--local" => local.replace(args.peek().filter(|next| !next.starts_with('-')).map(|_| words.len())).is_some(),
                _ if arg.starts_with('-') => return Err(wrong(&format!("tarn init has no option {arg}"))),
                _ => {
                    words.push(arg.to_owned());
                    false
                }
            };
            if again {
                return Err(wrong(&format!("duplicate {arg}")));
            }
        }
        let path = match (words.len(), local) {
            (2, Some(Some(at))) => Some(words.remove(at)),
            // Else the new project would lie in the checkout.
            (1, Some(Some(_))) if is_checkout(Path::new(&words[0])) =>
                return Err(wrong(&format!("--local {} is a Tarn checkout. Name a directory for the project too", words[0]))),
            _ => None,
        };
        let [dir] = &words[..] else { return Err(wrong("expected one directory")) };
        let source = match (rev, local) {
            (Some(_), Some(_)) => return Err(wrong("--rev and --local exclude each other")),
            (Some(rev), None) => Source::Rev(rev),
            (None, Some(_)) => Source::Local(path),
            (None, None) => Source::Own,
        };
        Ok(Self { dir: dir.into(), tx, source })
    }

    pub(super) fn library(&self) -> Result<InitLibrary> {
        match &self.source {
            Source::Own => Ok(InitLibrary::git(None, release())),
            Source::Rev(rev) => Ok(InitLibrary::git(Some(rev), release())),
            Source::Local(path) => InitLibrary::local(path.as_deref(), env!("CARGO_MANIFEST_DIR"), release()),
        }
    }
}

/// The options of `build`, `test` and `audit`, and the arguments that are none.
#[derive(Debug, Default, PartialEq)]
pub(super) struct Options {
    pub(super) fast: bool,
    pub(super) no_verify: bool,
    pub(super) proof_only: bool,
    pub(super) allow_oversize: bool,
    pub(super) no_cache: bool,
    pub(super) strict_trials: bool,
    pub(super) keep_failed: bool,
    pub(super) reuse_lib: bool,
    pub(super) runs: Option<u64>,
    pub(super) opt: Option<tx::Goal>,
    pub(super) jobs: Option<usize>,
    pub(super) opt_jobs: Option<usize>,
    pub(super) trial_memory: Option<usize>,
    pub(super) checker: Option<audit::Checker>,
    pub(super) fuzz: Option<usize>,
    pub(super) trace: bool,
    pub(super) profile: bool,
    pub(super) disasm: Option<Option<String>>,
    pub(super) words: Vec<String>,
}

impl Options {
    pub(super) fn parse(cmd: &str, args: &[String]) -> Result<Self> {
        let mut o = Self::default();
        let mut args = args.iter().map(String::as_str).peekable();
        while let Some(arg) = args.next() {
            let positive = |value: Option<&str>| {
                value.and_then(|n| n.parse::<usize>().ok()).filter(|&n| n > 0)
                    .ok_or_else(|| misuse(cmd, format!("{arg} expects a positive integer")))
            };
            let again = match (cmd, arg) {
                ("build" | "test", "--fast") => std::mem::replace(&mut o.fast, true),
                ("build", "--no-verify") => std::mem::replace(&mut o.no_verify, true),
                ("build", "--proof-only") => std::mem::replace(&mut o.proof_only, true),
                ("build" | "test", "--allow-oversize") => std::mem::replace(&mut o.allow_oversize, true),
                ("build", "--strict-trials") => std::mem::replace(&mut o.strict_trials, true),
                ("build", "--keep-failed") => std::mem::replace(&mut o.keep_failed, true),
                ("build", "--runs") => {
                    let n = args.next().and_then(|n| n.parse().ok())
                        .ok_or_else(|| misuse(cmd, "--runs expects a nonnegative integer"))?;
                    o.runs.replace(n).is_some()
                }
                ("build", "--opt") => o.opt.replace(match args.next() {
                    Some("gas") => tx::Goal::Gas,
                    Some("size") => tx::Goal::Size,
                    _ => return Err(misuse(cmd, "--opt expects gas or size")),
                }).is_some(),
                ("build" | "audit", "--no-cache") => std::mem::replace(&mut o.no_cache, true),
                ("build" | "audit", "-j") => o.jobs.replace(positive(args.next())?).is_some(),
                ("build" | "audit", "--opt-jobs") => o.opt_jobs.replace(positive(args.next())?).is_some(),
                ("build", "--trial-memory") => {
                    let most = args.next().and_then(capacity::megabytes)
                        .ok_or_else(|| misuse(cmd, "--trial-memory expects a positive number of megabytes"))?;
                    o.trial_memory.replace(most).is_some()
                }
                ("audit", "--checker") => {
                    let name = args.next().unwrap_or_default();
                    let checker = audit::Checker::parse(name).map_err(|e| misuse(cmd, e))?;
                    o.checker.replace(checker).is_some()
                }
                // Internal regression harness only. No ambient configuration
                // (environment, manifest or cache) can select this mode.
                ("audit", "--test-reuse-lib") => std::mem::replace(&mut o.reuse_lib, true),
                ("test", "--fuzz") => o.fuzz.replace(positive(args.next())?).is_some(),
                ("test", "--trace") => std::mem::replace(&mut o.trace, true),
                ("test", "--profile") => std::mem::replace(&mut o.profile, true),
                ("test", "--disasm") => {
                    let frame = args.next_if(|next| !next.starts_with('-')).map(str::to_owned);
                    o.disasm.replace(frame).is_some()
                }
                _ if arg.starts_with('-') => return Err(misuse(cmd, format!("tarn {cmd} has no option {arg}"))),
                _ => {
                    o.words.push(arg.to_owned());
                    false
                }
            };
            if again {
                return Err(misuse(cmd, format!("duplicate {arg}")));
            }
        }
        // Only an audit takes bytes, those of a runtime and of its ROM.
        let most = if cmd == "audit" { 2 } else { 0 };
        if let Some(word) = o.words.get(most) {
            return Err(misuse(cmd, format!("tarn {cmd} does not take {word:?}")));
        }
        let both = |a: bool, b: bool, names: &str| if a && b { Err(misuse(cmd, format!("{names} exclude each other"))) } else { Ok(()) };
        both(o.proof_only, o.fast, "--proof-only and --fast")?;
        both(o.proof_only, o.no_verify, "--proof-only and --no-verify")?;
        both(o.proof_only, o.runs.is_some(), "--proof-only and --runs")?;
        both(o.proof_only, o.opt.is_some(), "--proof-only and --opt")?;
        both(o.profile, o.fast, "--profile and --fast")?;
        both(o.profile, o.fuzz.is_some(), "--profile and --fuzz")?;
        both(o.profile, o.trace, "--profile and --trace")?;
        if o.disasm.is_some() && !o.profile {
            return Err(misuse(cmd, "--disasm is for tarn test --profile"));
        }
        Ok(o)
    }

    /// Whether a build ends with its bytes, before any proof.
    pub(super) fn unproved(&self) -> bool {
        self.fast || self.no_verify
    }
}

/// The forms of `audit` that read and replay nothing.
pub(super) enum Look {
    /// The project's entry, or the tables of a module of a stateful one.
    Summary(Option<String>),
    /// The same for a module of the Lake package in this directory.
    Package(String),
    Expanded(Option<String>),
    Claim(closure::Request),
}

impl Look {
    pub(super) fn parse(args: &[String]) -> Result<Option<Self>> {
        if let Some(claim) = closure::request(args).map_err(|e| usage(e.to_string()))? {
            return Ok(Some(Self::Claim(claim)));
        }
        let asks = |s: &String| matches!(s.as_str(), "--summary" | "--expanded");
        if !args.iter().any(asks) {
            return Ok(None);
        }
        let name = |name: &[String]| match name {
            [] => Some(None),
            [name] if !name.starts_with('-') => Some(Some(name.clone())),
            _ => None,
        };
        let look = match args {
            [flag, tx, rest @ ..] if flag == "--summary" && tx == "--tx" => name(rest).map(|m| Self::Package(m.unwrap_or("Main".into()))),
            [flag, rest @ ..] if flag == "--summary" => name(rest).map(Self::Summary),
            [flag, rest @ ..] if flag == "--expanded" => name(rest).map(Self::Expanded),
            _ => None,
        };
        look.map(Some).ok_or_else(|| misuse("audit", "expected --summary [module], --summary --tx [module] or --expanded [name], and no other option"))
    }
}

/// `--allow-oversize` is for looking at a layout. What says or does something
/// about a deployed contract never takes it.
pub(super) fn oversize_refused(cmd: &str, args: &[String]) -> Result<()> {
    if matches!(cmd, "build" | "test") || !args.iter().any(|a| a.starts_with("--allow-oversize")) {
        return Ok(());
    }
    Err(usage(format!(
        "--allow-oversize is for 'tarn build' and 'tarn test' only. No chain deploys more than {CODE_LIMIT} B of code (EIP-170), so 'tarn {cmd}' has no way around it")))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn words(line: &str) -> Vec<String> {
        line.split_whitespace().map(str::to_owned).collect()
    }

    fn parse(line: &str) -> Result<Options> {
        let args = words(line);
        Options::parse(&args[0], &args[1..])
    }

    #[test]
    fn help_lists_the_six_commands_and_doctor_and_no_other() {
        let listed: Vec<_> = HELP.lines().filter_map(|l| l.strip_prefix("  "))
            .filter_map(|l| l.split_whitespace().next()).collect();

        assert_eq!(listed, ["init", "check", "build", "test", "audit", "deploy", "doctor"]);
        for cmd in listed {
            assert!(help(cmd).unwrap().starts_with(&format!("Usage: tarn {cmd}")), "{cmd}");
        }
        for hidden in ["evm", "fragment", "frame-plan", "mutants", "inject", "inline", "yul", "opcodes", "verify", "inspect", "ship", "export"] {
            assert!(!HELP.split(|c: char| !c.is_alphanumeric() && c != '-').any(|w| w == hidden), "{hidden}");
            assert!(help(hidden).is_none(), "{hidden}");
        }
    }

    #[test]
    fn a_removed_command_names_the_new_one_and_does_nothing() {
        for (old, new) in [
            ("verify", "tarn build --proof-only"), ("inspect", "tarn audit --summary"),
            ("export --sol", "tarn build"), ("ship", "tarn audit"), ("ship --help", "tarn audit"),
            ("profile --disasm", "tarn test --profile"),
        ] {
            let args = words(old);

            let e = execute(&args).unwrap_err();

            let (text, class) = diag::report(&*e);
            assert!(text.contains(&format!("'tarn {}' was removed", args[0])) && text.contains(new), "{old}: {text}");
            assert_eq!(class, Some(diag::Class::Usage), "{old}");
        }
    }

    #[test]
    fn each_option_belongs_to_its_commands() {
        let o = parse("build --no-verify --runs 7 -j 2 --opt-jobs 3 --allow-oversize").unwrap();
        assert!(o.unproved() && o.allow_oversize && !o.fast);
        assert_eq!((o.runs, o.jobs, o.opt_jobs), (Some(7), Some(2), Some(3)));
        assert_eq!(parse("build --trial-memory 8000 --proof-only").unwrap().trial_memory, Some(8000));
        assert!(parse("test --fast").unwrap().fast);
        let o = parse("test --profile --disasm Main").unwrap();
        assert_eq!((o.profile, o.disasm), (true, Some(Some("Main".into()))));
        assert_eq!(parse("test --disasm --profile").unwrap().disasm, Some(None));
        assert_eq!(parse("audit --checker both a.hex b.hex").unwrap().words, ["a.hex", "b.hex"]);

        for (line, why) in [
            ("build --fast --fast", "duplicate --fast"), ("build --runs", "--runs expects"),
            ("build --runs -1", "--runs expects"), ("build --runs 0 --runs 1", "duplicate --runs"),
            ("build --fuzz 5", "no option --fuzz"), ("build out.hex", "does not take \"out.hex\""),
            ("build --proof-only --fast", "exclude"), ("build --proof-only --no-verify", "exclude"),
            ("build --proof-only --runs 3", "exclude"), ("build -j 0", "-j expects a positive"),
            ("build --opt fast", "--opt expects"), ("build --opt", "--opt expects"),
            ("build --opt gas --opt size", "duplicate --opt"), ("build --proof-only --opt gas", "exclude"),
            ("build --trial-memory", "--trial-memory expects a positive"), ("build --trial-memory 0", "--trial-memory expects a positive"),
            ("build --trial-memory 8GB", "--trial-memory expects a positive"), ("build --trial-memory -1", "--trial-memory expects a positive"),
            ("build --trial-memory 1 --trial-memory 2", "duplicate --trial-memory"), ("audit --trial-memory 1", "no option --trial-memory"),
            ("audit --opt size", "no option --opt"),
            ("test --fast --fast", "duplicate --fast"), ("test --fast --profile", "exclude"), ("test --fuzz 0", "--fuzz expects a positive"),
            ("test --disasm", "--disasm is for"), ("test --profile --fuzz 2", "exclude"),
            ("test --trace --profile", "exclude"), ("build --trace", "no option --trace"),
            ("audit --fast", "no option --fast"), ("audit --checker", "--checker expects"),
            ("audit --checker bogus", "--checker expects"), ("audit --checker leap --checker both", "duplicate --checker"),
            ("audit a b c", "does not take \"c\""), ("audit --allow-oversize", "no option --allow-oversize"),
        ] {
            let e = parse(line).unwrap_err().to_string();
            assert!(e.contains(why) && e.contains("--help"), "{line}: {e}");
        }
    }

    #[test]
    fn init_takes_a_directory_and_one_place_of_the_library() {
        let init = |line: &str| Init::parse(&words(line));
        let local = |path: Option<&str>| Source::Local(path.map(str::to_owned));
        for (line, dir, tx, source) in [
            ("sum", "sum", false, Source::Own),
            ("--tx sum", "sum", true, Source::Own),
            ("sum --tx --rev v1.2.3", "sum", true, Source::Rev("v1.2.3".into())),
            ("--rev v0.1.0-beta.1 sum", "sum", false, Source::Rev("v0.1.0-beta.1".into())),
            ("sum --local", "sum", false, local(None)),
            ("--local sum", "sum", false, local(None)),
            ("--local --tx sum", "sum", true, local(None)),
            ("sum --local ../lib", "sum", false, local(Some("../lib"))),
            ("--local ../lib sum --tx", "sum", true, local(Some("../lib"))),
        ] {
            assert_eq!(init(line).unwrap(), Init { dir: dir.into(), tx, source }, "{line}");
        }

        let checkout = format!("--local {}", env!("CARGO_MANIFEST_DIR"));
        for (line, why) in [
            ("", "expected one directory"), ("--tx", "expected one directory"), ("a b", "expected one directory"),
            ("a b --local", "expected one directory"), ("a --local b c", "expected one directory"),
            ("a --rev", "--rev expects"), ("a --rev --tx", "--rev expects"), ("a --git x", "no option --git"),
            ("a --rev v1 --rev v2", "duplicate --rev"), ("a --rev main", "neither a release tag"), ("a --rev deadbeef", "nor a full commit"), ("a --local --local", "duplicate --local"),
            ("a --rev v1 --local", "exclude each other"), (&checkout, "Name a directory for the project too"),
        ] {
            let (text, class) = diag::report(&*init(line).unwrap_err());
            assert!(text.contains(why) && text.contains("tarn init --help"), "{line}: {text}");
            assert_eq!(class, Some(diag::Class::Usage), "{line}");
        }
    }

    #[test]
    fn nothing_but_build_and_test_takes_oversized_code() {
        for line in [
            "audit --allow-oversize", "audit --allow-oversize=1 code.hex", "audit --ethlib --allow-oversize",
            "audit --tx dispatch code.hex --allow-oversize", "audit --summary --allow-oversize",
            "deploy --allow-oversize", "deploy --rpc-url http://x --broadcast --allow-oversize",
            "check --allow-oversize", "init --allow-oversize", "doctor --allow-oversize",
        ] {
            let e = execute(&words(line)).unwrap_err();

            let (text, class) = diag::report(&*e);
            assert!(text.contains("--allow-oversize is for 'tarn build' and 'tarn test' only"), "{line}: {text}");
            assert_eq!(class, Some(diag::Class::Usage), "{line}");
        }
    }
}
