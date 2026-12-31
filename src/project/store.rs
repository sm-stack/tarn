//! Cache location for verified repository revisions.
use super::*;
const VARIABLE: &str = "TARN_STORE";
/// Where `clone` notes the commits that the library's repository has. It is
/// outside the project, and there without a store too.
pub(super) fn notes() -> Result<Option<PathBuf>> {
    let shared = root_from(|name| env::var_os(name).filter(|v| !v.is_empty()))?;
    Ok(shared.map(|root| root.join("official")))
}

fn root_from(var: impl Fn(&str) -> Option<std::ffi::OsString>) -> Result<Option<PathBuf>> {
    for (name, below) in [(VARIABLE, ""), ("XDG_CACHE_HOME", "tarn/lib"), ("HOME", ".cache/tarn/lib")] {
        let Some(path) = var(name).filter(|v| !v.is_empty()).map(PathBuf::from) else { continue };
        if name == VARIABLE && path.as_os_str() == "0" {
            return Ok(None);
        }
        if !path.is_absolute() {
            return Err(format!("{name} must be an absolute path. {VARIABLE}=0 disables the cache").into());
        }
        return Ok(Some(if below.is_empty() { path } else { path.join(below) }));
    }
    Ok(None)
}
