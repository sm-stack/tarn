//! Whole optimizer invocations. Hash the finite input set before starting the
//! child. The rewrite map and room file are removed before their first use,
//! so any subsequent read of either is of an output of this invocation.
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    env, fs,
    io::{self, Write},
    path::{Path, PathBuf},
    process::Command,
    sync::OnceLock,
};

const RECORD: &str = "TARN_CACHE_RECORD";
type Hash = [u8; 32];
type Action = (String, Option<Hash>);

#[derive(Serialize, Deserialize, PartialEq)]
struct Run {
    key: String,
    actions: Vec<Action>,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    code: i32,
}

fn key(args: &[String]) -> Option<String> {
    let mut hash = Sha256::new();
    let mut field = |v: &[u8]| {
        hash.update((v.len() as u64).to_le_bytes());
        hash.update(v);
    };
    let mut input = vec![("graph", PathBuf::from(&args[2]))];
    // The stem can occur in diagnostics and generated Lean.
    field(args[4].as_bytes());
    let flags = &args[5..];
    let mut it = flags.iter();
    while let Some(arg) = it.next() {
        field(arg.as_bytes());
        if matches!(arg.as_str(), "--region" | "--beside") {
            input.push((arg, it.next()?.into()));
        }
    }
    if super::flag(flags, "--replay") == Some("1") {
        input.push((
            "schedule",
            Path::new(&args[3]).join(format!("{}.schedule", args[4])),
        ));
    }
    let mut vars: Vec<_> = env::vars_os()
        .filter(|(k, _)| k.as_encoded_bytes().starts_with(b"TARN_"))
        .collect();
    vars.sort();
    for (k, v) in vars {
        match k.to_str()? {
            "TARN_CACHE" | "TARN_JOBS" | "TARN_SLOTS" | "TARN_BOUNDS" | "TARN_CACHE_MAX_MB"
            | "TARN_CACHE_VERIFY" => (),
            "TARN_HEAT_PROFILE" => input.push(("heat", v.into())),
            _ => {
                field(k.as_encoded_bytes());
                field(v.as_encoded_bytes());
            }
        }
    }
    for (role, path) in input {
        field(role.as_bytes());
        match fs::read(path) {
            Ok(bytes) => field(&Sha256::digest(bytes)),
            Err(e) if e.kind() == io::ErrorKind::NotFound => field(&[]),
            _ => return None,
        }
    }
    Some(format!("{:x}", hash.finalize()))
}

fn blob(hash: &Hash) -> String {
    super::to_hex(hash)
}

/// The journal and blobs live in a private dot directory. An incomplete
/// journal must never be published, even if a disk fills halfway through.
pub fn record(path: &Path, bytes: Option<&[u8]>) {
    static DIR: OnceLock<Option<PathBuf>> = OnceLock::new();
    let Some(dir) = DIR.get_or_init(|| env::var_os(RECORD).map(PathBuf::from)) else {
        return;
    };
    let append = || -> io::Result<()> {
        let hash = if let Some(bytes) = bytes {
            let h = Sha256::digest(bytes).into();
            fs::write(dir.join(blob(&h)), bytes)?;
            Some(h)
        } else {
            None
        };
        let name = path
            .file_name()
            .and_then(|s| s.to_str())
            .ok_or(io::ErrorKind::InvalidInput)?;
        let mut f = fs::File::options()
            .create(true)
            .append(true)
            .open(dir.join("journal"))?;
        writeln!(f, "{}", serde_json::to_string(&(name, hash))?)
    };
    if append().is_err() {
        let _ = fs::remove_file(dir.join("ready"));
    }
}

fn lookup(dir: &Path, key: &str, stem: &str) -> Option<Run> {
    let bytes = fs::read(dir.join("manifest")).ok()?;
    if fs::read(dir.join("digest")).ok()? != Sha256::digest(&bytes)[..] {
        return None;
    }
    let run: Run = serde_json::from_slice(&bytes).ok()?;
    if run.key != key || !matches!(run.code, 0 | 1) {
        return None;
    }
    for (name, data) in &run.actions {
        if Path::new(name).file_name()?.to_str()? != name
            || !name.strip_prefix(stem)?.starts_with('.')
        {
            return None;
        }
        if let Some(h) = data {
            if Sha256::digest(fs::read(dir.join(blob(h))).ok()?)[..] != *h {
                return None;
            }
        }
    }
    Some(run)
}

fn show(out: &[u8], err: &[u8], code: i32) -> ! {
    let _ = io::stdout().write_all(out);
    let _ = io::stderr().write_all(err);
    std::process::exit(code)
}

pub fn run(args: &[String]) {
    if env::var_os(RECORD).is_some()
        || env::var_os("TARN_TIME").is_some()
        || env::var_os("TARN_PROBE").is_some()
    {
        return;
    }
    let Some(root) = env::var_os("TARN_CACHE") else {
        return;
    };
    let Some(key) = key(args) else { return };
    let codes = Path::new(&root).join("codes");
    let dir = codes.join(&key);
    let hit = lookup(&dir, &key, &args[4]);
    if let Some(old) = &hit {
        if env::var("TARN_CACHE_VERIFY").as_deref() != Ok("1") {
            super::make_dir(&args[3]);
            for (name, data) in &old.actions {
                let path = format!("{}/{name}", args[3]);
                match data {
                    Some(h) => super::write(
                        &path,
                        super::on_disk(fs::read(dir.join(blob(h))), "read", &dir),
                    ),
                    None => super::remove(&path),
                }
            }
            show(&old.stdout, &old.stderr, old.code);
        }
    }
    if fs::create_dir_all(&codes).is_err() {
        return;
    }
    let Ok(tmp) = tempfile::tempdir_in(&codes) else {
        return;
    };
    let work = tmp.path();
    if fs::write(work.join("ready"), []).is_err() {
        return;
    }
    let Ok(exe) = env::current_exe() else { return };
    let output = Command::new(exe)
        .args(&args[1..])
        .env(RECORD, work)
        .output()
        .unwrap_or_else(|e| super::refuse(e));
    let code = output.status.code().unwrap_or_else(|| {
        #[cfg(unix)]
        {
            use std::os::unix::process::ExitStatusExt;
            128 + output.status.signal().unwrap_or(1)
        }
        #[cfg(not(unix))]
        {
            101
        }
    });
    let mut run = Run {
        key,
        code,
        actions: vec![],
        stdout: output.stdout,
        stderr: output.stderr,
    };
    if matches!(code, 0 | 1) && work.join("ready").is_file() {
        let publish = || -> io::Result<()> {
            run.actions = fs::read_to_string(work.join("journal"))?
                .lines()
                .map(serde_json::from_str)
                .collect::<Result<_, _>>()?;
            if let Some(old) = hit {
                assert!(old == run, "whole cache mismatch {}", run.key);
                return Ok(());
            }
            let bytes = serde_json::to_vec(&run)?;
            fs::write(work.join("digest"), Sha256::digest(&bytes))?;
            fs::write(work.join("manifest"), bytes)?;
            fs::rename(work, dir)
        };
        let _ = publish();
    }
    drop(tmp);
    show(&run.stdout, &run.stderr, code)
}
