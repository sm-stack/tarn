//! Standalone Forge imports generated from the same ABI as the JSON artifact.
use super::*;
use super::deploy::creation;
use super::interface::Arguments;
use evmrun::{keccak, to_hex};
use serde_json::Value;

const HEADER: &str = "// SPDX-License-Identifier: UNLICENSED\npragma solidity ^0.8.20;\n\n";

pub(super) fn contract_name(project: &str) -> String {
    let mut name = project.replace('-', "_");
    if name.as_bytes()[0].is_ascii_digit() {
        name.insert(0, 'C');
    }
    name[..1].make_ascii_uppercase();
    name
}

#[derive(Default)]
struct Interface {
    structs: String,
    tuples: usize,
}

impl Interface {
    /// Those of a method, with the names that `own` says are not made up.
    fn params(&mut self, params: &Value, location: &str) -> Result<String> {
        let mut fields = Vec::new();
        let names = own(params);
        for (i, param) in params
            .as_array()
            .ok_or("invalid ABI parameters")?
            .iter()
            .enumerate()
        {
            let ty = param["type"].as_str().ok_or("missing ABI type")?;
            let mut text = if let Some(name) = structure(param) {
                self.declare(name, param)?;
                name.into()
            } else if let Some(suffix) = ty.strip_prefix("tuple") {
                let fields = self.params(&param["components"], "")?;
                self.tuples += 1;
                let name = format!("Tuple{}", self.tuples);
                self.structs += &format!("    struct {name} {{ {fields}; }}\n");
                format!("{name}{suffix}")
            } else {
                ty.to_string()
            };
            if location.is_empty() {
                text += &format!(" field{i}");
            } else if ty.contains('[')
                || ty.starts_with("tuple")
                || matches!(ty, "bytes" | "string")
            {
                text += location;
            }
            if let (false, Some(name)) = (location.is_empty(), names.get(i)) {
                text += &format!(" {name}");
            }
            fields.push(text);
        }
        Ok(fields.join(if location.is_empty() { "; " } else { ", " }))
    }

    /// The parameters of an event or an error, without names where one of
    /// Lean's is none in Solidity. The JSON keeps them all.
    fn declared(&mut self, params: &[Value]) -> Result<String> {
        let names: Vec<_> = params.iter().map(|p| p["name"].as_str().unwrap_or_default()).collect();
        let named = nameable(&names);
        let mut all = vec![];
        for (p, name) in params.iter().zip(names) {
            let ty = match structure(p) {
                Some(name) => {
                    self.declare(name, p)?;
                    name
                }
                None => p["type"].as_str().unwrap_or_default(),
            };
            let indexed = if p["indexed"] == true { " indexed" } else { "" };
            let name = if named { format!(" {name}") } else { String::new() };
            all.push(format!("{ty}{indexed}{name}"));
        }
        Ok(all.join(", "))
    }

    /// Declare the struct of `param`, once, after those of its members. `name`
    /// ends in `[]` or `[2]` for an array of them. The caller has compared structs that
    /// have one name.
    fn declare(&mut self, name: &str, param: &Value) -> Result<()> {
        let head = format!("    struct {} {{ ", name.split('[').next().unwrap_or(name));
        if self.structs.contains(&head) {
            return Ok(());
        }
        let members = param["components"].as_array().ok_or("missing tuple components")?;
        let names: Vec<_> = members.iter().map(|m| m["name"].as_str().unwrap_or_default()).collect();
        let named = names.iter().all(|name| usable(name));
        let mut text = head;
        for (i, member) in members.iter().enumerate() {
            let ty = match structure(member) {
                Some(name) => {
                    self.declare(name, member)?;
                    name
                }
                None => member["type"].as_str().ok_or("missing ABI type")?,
            };
            let name = if named { names[i].to_string() } else { format!("field{i}") };
            text += &format!("{ty} {name}; ");
        }
        self.structs += &text;
        self.structs += "}\n";
        Ok(())
    }

    fn render(mut self, name: &str, abi: &[Value]) -> Result<String> {
        let mut methods = String::new();
        for error in abi.iter().filter(|f| f["type"] == "error") {
            let name = error["name"].as_str().ok_or("missing error name")?;
            let args = self.declared(error["inputs"].as_array().ok_or("missing error arguments")?)?;
            methods += &format!("    error {name}({args});\n");
        }
        for event in abi.iter().filter(|f| f["type"] == "event") {
            let name = event["name"].as_str().ok_or("missing event name")?;
            let args = self.declared(event["inputs"].as_array().ok_or("missing event parameters")?)?;
            methods += &format!("    event {name}({args});\n");
        }
        for f in abi.iter().filter(|f| f["type"] == "function") {
            let method = f["name"].as_str().ok_or("missing ABI name")?;
            let inputs = self.params(&f["inputs"], " calldata")?;
            let outputs = self.params(&f["outputs"], " memory")?;
            let mode = match f["stateMutability"].as_str() {
                Some("pure") => " pure",
                Some("view") => " view",
                Some("payable") => " payable",
                Some("nonpayable") => "",
                _ => return Err("missing or unknown stateMutability in the ABI".into()),
            };
            methods += &format!("    function {method}({inputs}) external{mode}");
            if !outputs.is_empty() {
                methods += &format!(" returns ({outputs})");
            }
            methods += ";\n";
        }
        for door in abi.iter().filter(|f| f["type"] == "receive" || f["type"] == "fallback") {
            let mode = if door["stateMutability"] == "payable" { " payable" } else { "" };
            methods += &format!("    {}() external{mode};\n", door["type"].as_str().unwrap_or_default());
        }
        Ok(format!(
            "{HEADER}interface I{name} {{\n{}{methods}}}\n",
            self.structs
        ))
    }
}

fn library(name: &str, main: &[u8], dependencies: &[&[u8]]) -> Result<String> {
    let mut src = format!("{HEADER}import {{I{name}}} from \"./I{name}.sol\";\n\n");
    if dependencies.is_empty() {
        let init = to_hex(&creation(main, dependencies)?);
        src += &format!(
            r#"library {name}Deploy {{
    function deploy() internal returns (I{name}) {{
        bytes memory init = hex"{init}";
        address deployed;
        assembly {{
            deployed := create(0, add(init, 32), mload(init))
        }}
        require(deployed != address(0), "Tarn CREATE failed");
        return I{name}(deployed);
    }}
}}
"#
        );
    } else {
        src += &format!("{}\n\nlibrary {name}Deploy {{\n{}\n    function deploy() internal returns (I{name}) {{\n{}", cheats(name), INSTALL, proxied(name));
        for code in dependencies {
            src += &format!("        {};\n", install(code, &[])?);
        }
        src += &format!("        return I{name}({});\n    }}\n}}\n", install(main, dependencies)?);
    }
    Ok(src)
}

/// What puts code on the proxy's account where a chain has none. Only a test
/// or a simulation has the account that it calls.
fn cheats(name: &str) -> String {
    format!("interface I{name}Vm {{\n    function etch(address target, bytes calldata code) external;\n}}")
}

/// Deploys a dependency at the address that the code of Main has for it.
const INSTALL: &str = r#"    address constant PROXY = 0x4e59b44847b379578588920cA78FbF26c0B4956C;

    function install(bytes memory init, bytes32 expected) private returns (address place) {
        place = address(uint160(uint256(keccak256(abi.encodePacked(hex"ff", PROXY, bytes32(0), keccak256(init))))));
        if (place.code.length == 0) {
            (bool ok,) = PROXY.call(abi.encodePacked(bytes32(0), init));
            require(ok, "Tarn CREATE2 failed");
        }
        require(place.codehash == expected, "Tarn runtime mismatch");
    }
"#;

/// Runtime addresses are pinned to the canonical deterministic deployer. On a
/// blank Forge chain install the same proxy as evmrun.
fn proxied(name: &str) -> String {
    format!(r#"        bytes memory proxy = hex"{proxy}";
        if (PROXY.code.length == 0) {{
            I{name}Vm(address(uint160(uint256(keccak256("hevm cheat code"))))).etch(PROXY, proxy);
        }}
        require(PROXY.codehash == keccak256(proxy), "unexpected CREATE2 proxy");
"#, proxy = evmrun::PROXY_CODE)
}

/// The call that installs `code`, whose creation looks for `pins` first.
fn install(code: &[u8], pins: &[&[u8]]) -> Result<String> {
    Ok(format!("install(hex\"{}\", hex\"{}\")", to_hex(&creation(code, pins)?), to_hex(&keccak(code))))
}

/// The file with a check of every code that the theorem about a bundle
/// assumes: Main, and each dependency at the address that Main calls.
pub(super) fn codes_file(project: &str) -> String {
    format!("{}Codes.sol", contract_name(project))
}

/// `names` are of the dependencies, which have a fixed address each. Main
/// can be at any, since nothing in the bundle names its own. A ROM is data
/// that Main copies from, and the only dependency where there is one.
fn codes(project: &str, main: &[u8], dependencies: &[&[u8]], names: &[String]) -> Result<String> {
    let name = contract_name(project);
    let n = dependencies.len();
    assert_eq!(n, names.len(), "each dependency has one name");
    let rom = names == ["rom"];
    let (what, reads, others) = if rom {
        ("the ROM", "copies from", "the ROM at its address")
    } else {
        ("each contract", "calls", "the others where it calls them")
    };
    let (each, listed) = if rom { ("the ROM", "The ROM") } else { ("each of them", "The contracts") };
    let (mut pins, mut checks) = (String::new(), String::new());
    for (i, (code, file)) in dependencies.iter().zip(names).enumerate() {
        let at = to_hex(evmrun::create2_address(evmrun::PROXY, &[0; 32], &creation(code, &[])?).as_slice());
        pins += &format!("        at[{i}] = address(bytes20(hex\"{at}\"));\n");
        checks += &format!("        expect(\"{file}\", given[{i}], at[{i}], hex\"{}\");\n", to_hex(&keccak(code)));
    }
    let hash = to_hex(&keccak(main));
    Ok(format!(
        r#"{HEADER}/// The theorem about {name} assumes the code of {what} that Main {reads},
/// at the address in Main's code. `verify` reads EXTCODEHASH of Main and of
/// {each}, and reverts unless every one is the code that was built.
/// The hashes match the built bytecode. That this bytecode computes the source
/// is what `tarn build` and `tarn audit` certify, not this library.
library {name}Codes {{
    /// `account` was to be the contract `name` with code hash `expected`, which
    /// Main {reads} at `pinned`. An account that is empty has the hash 0, and
    /// one with a balance or a nonce but no code has `keccak256("")`. Neither is
    /// the hash of a runtime that has code.
    error CodeMismatch(string name, address account, address pinned, bytes32 expected, bytes32 actual);

    /// {listed} that Main {reads}.
    function satellites() internal pure returns (address[{n}] memory at) {{
{pins}    }}

    /// Main at `main`, and {others}.
    function verify(address main) internal view {{
        verify(main, satellites());
    }}

    /// The same for the addresses that a deployment recorded. One that Main
    /// does not use is a mismatch, whatever code it has.
    function verify(address main, address[{n}] memory given) internal view {{
        address[{n}] memory at = satellites();
        expect("{project}", main, main, hex"{hash}");
{checks}    }}

    function expect(string memory name, address account, address pinned, bytes32 expected) private view {{
        bytes32 actual = account.codehash;
        if (account != pinned || actual != expected) {{
            revert CodeMismatch(name, account, pinned, expected, actual);
        }}
    }}
}}
"#
    ))
}

/// What a build says of code that nothing it writes deploys.
pub(super) const OVERSIZE: &str = "Over the EIP-170 limit: no deployment code was written, and tarn audit and tarn deploy refuse these bytes";

/// The interface alone, for code that no chain deploys.
pub(super) fn interface_only(project: &str, abi: &[Value]) -> Result<()> {
    let name = contract_name(project);
    write_changed(&format!("../out/I{name}.sol"), &Interface::default().render(&name, abi)?)?;
    let library = format!("../out/{name}Deploy.sol");
    if Path::new(&library).exists() {
        fs::remove_file(library)?;
    }
    Ok(())
}

pub(super) fn emit(
    project: &str,
    abi: &[Value],
    main: &[u8],
    dependencies: &[&[u8]],
    names: &[String],
) -> Result<()> {
    let name = contract_name(project);
    write_changed(
        &format!("../out/I{name}.sol"),
        &Interface::default().render(&name, abi)?,
    )?;
    write_changed(
        &format!("../out/{name}Deploy.sol"),
        &library(&name, main, dependencies)?,
    )?;
    let checked = format!("../out/{}", codes_file(project));
    if !dependencies.is_empty() {
        write_changed(&checked, &codes(project, main, dependencies, names)?)?;
    } else if Path::new(&checked).exists() {
        fs::remove_file(checked)?;
    }
    Ok(())
}

/// What a parameter cannot be called in Solidity, or in the library below.
const RESERVED: &str = "abi abstract address after alias anonymous apply as assembly auto block bool \
    break byte bytes calldata case catch constant constructor continue contract copyof days default \
    define delete deploy do else emit enum ether event external fallback false final finney fixed for \
    function gwei hex hours if immutable implements import in indexed inline int interface internal \
    is let library macro mapping match memory minutes modifier msg mutable new now null of override \
    partial payable pragma private promise public pure receive reference relocatable require return \
    returns run sealed seconds sizeof static storage string struct super supports switch szabo this \
    throw true try tx type typedef typeof ufixed uint unchecked unicode using var view virtual weeks \
    while years";

/// The struct of a parameter, where the ABI names one, with `[]` for an array.
fn structure(param: &Value) -> Option<&str> {
    param["internalType"].as_str()?.strip_prefix("struct ")
}

/// Whether Solidity takes `name` for a parameter.
fn usable(name: &str) -> bool {
    let stem = name.trim_end_matches(|c: char| c.is_ascii_digit() || c == 'x');
    let sized = stem.len() < name.len() && ["bytes", "fixed", "int", "ufixed", "uint"].contains(&stem);
    !name.is_empty() && !name.as_bytes()[0].is_ascii_digit()
        && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
        && !name.starts_with("tarn") && !sized && !RESERVED.split_whitespace().any(|word| word == name)
}

/// Whether these can be the names of one list of parameters.
fn nameable(names: &[&str]) -> bool {
    names.iter().enumerate().all(|(i, name)| usable(name) && !names[..i].contains(name))
}

/// The names of a method's parameters or results, or none where Solidity
/// refuses one or they are the `a0, a1, ..` and `r0, r1, ..` of a signature.
fn own(params: &Value) -> Vec<&str> {
    let names: Vec<_> = params.as_array().into_iter().flatten().map(|p| p["name"].as_str().unwrap_or_default()).collect();
    let made = |letter| names.iter().enumerate().all(|(i, name)| *name == format!("{letter}{i}"));
    if nameable(&names) && !made('a') && !made('r') { names } else { vec![] }
}

/// The names of a constructor's parameters, or `arg0, arg1, ..` where Lean's
/// are none in Solidity.
fn parameters(names: &[&str]) -> Vec<String> {
    let named = nameable(names);
    names.iter().enumerate().map(|(i, name)| if named { name.to_string() } else { format!("arg{i}") }).collect()
}

/// A library that creates the contract from `init`, the creation code before
/// any arguments. The `facets` that it calls are deployed first, those that the
/// chain does not have yet: `init` reverts where one is missing.
fn tx_library(name: &str, init: &[u8], facets: &[&[u8]], arguments: &Arguments) -> Result<String> {
    let (declared, passed) = match arguments {
        Arguments::Raw => ("bytes memory args".into(), "args".into()),
        Arguments::Typed(args) if args.is_empty() => (String::new(), "\"\"".into()),
        Arguments::Typed(args) => {
            let names = parameters(&args.iter().map(|(_, name)| name.as_str()).collect::<Vec<_>>());
            let declared: Vec<_> = args.iter().zip(&names).map(|((ty, _), name)| format!("{ty} {name}")).collect();
            (declared.join(", "), format!("abi.encode({})", names.join(", ")))
        }
    };
    let note = if *arguments == Arguments::Raw {
        "    /// The constructor reads `args` itself. They follow the creation code as they are.\n"
    } else {
        ""
    };
    let (vm, installs, first) = if facets.is_empty() { Default::default() } else {
        let calls = facets.iter().map(|code| Ok(format!("        {};\n", install(code, &[])?))).collect::<Result<String>>()?;
        (cheats(name) + "\n\n", format!("{INSTALL}\n    /// Each facet, unless the chain has it. Anyone may deploy them, once.\n    function tarnFacets() internal {{\n{}{calls}    }}\n\n", proxied(name)),
            "        tarnFacets();\n")
    };
    // An address has to be payable to become a contract with a payable
    // receive or fallback.
    Ok(format!(
        r#"{HEADER}import {{I{name}}} from "./I{name}.sol";

{vm}library {name}Deploy {{
{installs}{note}    function deploy({declared}) internal returns (I{name}) {{
{first}        return tarnCreate({passed});
    }}

    function tarnCreate(bytes memory args) private returns (I{name}) {{
        bytes memory init = abi.encodePacked(hex"{init}", args);
        address deployed;
        assembly {{
            deployed := create(0, add(init, 32), mload(init))
        }}
        require(deployed != address(0), "Tarn CREATE failed");
        return I{name}(payable(deployed));
    }}
}}
"#,
        init = to_hex(init)
    ))
}

/// The files that `tarn build` writes for a Tx project once it is proved.
pub(super) fn tx_files(project: &str) -> [String; 3] {
    let name = contract_name(project);
    [format!("{name}.abi.json"), format!("I{name}.sol"), format!("{name}Deploy.sol")]
}

/// Remove the files of an export, as many as can be.
pub(super) fn tx_remove(project: &str, dir: &Path) -> Result<()> {
    let mut failed = Ok(());
    for file in tx_files(project) {
        match fs::remove_file(dir.join(file)) {
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => failed = Err(e.into()),
            _ => {}
        }
    }
    failed
}

/// Write all the files or, after an error, none. Without creation code there
/// is no library to deploy it.
pub(super) fn tx_emit(project: &str, dir: &Path, abi: &[Value], init: Option<&[u8]>, facets: &[&[u8]], arguments: &Arguments) -> Result<Vec<String>> {
    let name = contract_name(project);
    // Render all before the first is written.
    let mut texts = vec![serde_json::to_string_pretty(abi)? + "\n", Interface::default().render(&name, abi)?];
    texts.extend(init.map(|init| tx_library(&name, init, facets, arguments)).transpose()?);
    let files: Vec<_> = tx_files(project).into_iter().take(texts.len()).collect();
    for (file, text) in files.iter().zip(texts) {
        if let Err(e) = write_new(dir.join(file), text) {
            // The first error is the one to report.
            let _ = tx_remove(project, dir);
            return Err(e);
        }
    }
    Ok(files)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_bundle_checks_main_and_each_satellite_where_main_calls_it() {
        let (main, last, first): (&[u8], &[u8], &[u8]) = (&[0x00], &[0x01, 0x00], &[0x02, 0x00]);
        let names = ["sat_1".to_owned(), "sat_0".to_owned()];

        let s = codes("my-sums", main, &[last, first], &names).unwrap();

        assert!(s.contains("library My_sumsCodes {") && s.contains("returns (address[2] memory at)"), "{s}");
        let hash = |code: &[u8]| to_hex(&keccak(code));
        assert!(s.contains(&format!("expect(\"my-sums\", main, main, hex\"{}\");", hash(main))), "{s}");
        for (i, (code, name)) in [(last, "sat_1"), (first, "sat_0")].into_iter().enumerate() {
            let at = evmrun::create2_address(evmrun::PROXY, &[0; 32], &creation(code, &[]).unwrap());
            let pin = format!("at[{i}] = address(bytes20(hex\"{}\"));", to_hex(at.as_slice()));
            let check = format!("expect(\"{name}\", given[{i}], at[{i}], hex\"{}\");", hash(code));
            assert!(s.contains(&pin) && s.contains(&check), "{pin}\n{check}\nin\n{s}");
        }
        assert!(s.contains("each contract that Main calls,") && !s.contains("ROM"), "{s}");
    }

    #[test]
    fn a_rom_is_checked_as_what_main_copies_from() {
        let (main, rom): (&[u8], &[u8]) = (&[0x00], &[0x00, 0x2a]);

        let s = codes("twiddle", main, &[rom], &["rom".to_owned()]).unwrap();

        let at = evmrun::create2_address(evmrun::PROXY, &[0; 32], &creation(rom, &[]).unwrap());
        for line in [
            format!("at[0] = address(bytes20(hex\"{}\"));", to_hex(at.as_slice())),
            format!("expect(\"twiddle\", main, main, hex\"{}\");", to_hex(&keccak(main))),
            format!("expect(\"rom\", given[0], at[0], hex\"{}\");", to_hex(&keccak(rom))),
            "the code of the ROM that Main copies from,".into(),
            "/// Main copies from at `pinned`.".into(),
        ] {
            assert!(s.contains(&line), "{line} in\n{s}");
        }
        assert!(!s.contains("calls"), "{s}");
    }

    /// The facets go first, each with its own hash, and a contract without any
    /// has nothing of them in its library.
    #[test]
    fn the_library_of_a_router_installs_its_facets_before_it() {
        let (one, two): (&[u8], &[u8]) = (&[0x01, 0x00], &[0x02, 0x00]);
        let arguments = Arguments::Typed(vec![("uint256".into(), "cap".into())]);

        let s = tx_library("Desk", &[0x5f, 0xf3], &[one, two], &arguments).unwrap();
        let alone = tx_library("Desk", &[0x5f, 0xf3], &[], &arguments).unwrap();

        let call = |code: &[u8]| format!("install(hex\"{}\", hex\"{}\");", to_hex(&creation(code, &[]).unwrap()), to_hex(&keccak(code)));
        let order = [call(one), call(two), "function deploy(uint256 cap)".into(), "tarnFacets();\n        return tarnCreate(abi.encode(cap));".into()];
        let places: Vec<_> = order.iter().map(|text| s.find(text.as_str()).unwrap_or_else(|| panic!("{text} in\n{s}"))).collect();
        assert!(places.is_sorted(), "{s}");
        assert!(!alone.contains("PROXY") && !alone.contains("tarnFacets") && !alone.contains("etch"), "{alone}");
    }

    #[test]
    #[should_panic(expected = "each dependency has one name")]
    fn a_dependency_without_a_name_is_not_left_out() {
        let _ = codes("sums", &[0x00], &[&[0x01], &[0x02]], &["sat_0".to_owned()]);
    }

    #[test]
    fn stateful_items() {
        let word = |name: &str| serde_json::json!({"type":"uint256", "name":name});
        let f = |name: &str, mode: &str| serde_json::json!({"type":"function", "name":name, "stateMutability":mode,
            "inputs":[word("a0")], "outputs":[]});
        let method = |name: &str, names: &[&str]| serde_json::json!({"type":"function", "name":name,
            "stateMutability":"nonpayable", "outputs":[],
            "inputs":names.iter().map(|name| serde_json::json!({"type":"bytes", "name":name})).collect::<Vec<_>>()});
        let abi = [
            f("set", "nonpayable"), f("pay", "payable"), f("get", "view"),
            method("move", &["from", "to"]), method("twice", &["x", "x"]), method("wait", &["who", "days"]),
            serde_json::json!({"type":"event", "name":"Paid", "inputs":[
                {"type":"address", "name":"", "indexed":true}, {"type":"uint256", "name":"", "indexed":false}]}),
            serde_json::json!({"type":"error", "name":"Short", "inputs":[word(""), word("")]}),
            serde_json::json!({"type":"event", "name":"Sent", "inputs":[
                {"type":"address", "name":"from", "indexed":true}, {"type":"uint256", "name":"amount", "indexed":false}]}),
            serde_json::json!({"type":"event", "name":"Late", "inputs":[
                {"type":"address", "name":"who", "indexed":true}, {"type":"uint256", "name":"days", "indexed":false}]}),
            serde_json::json!({"type":"error", "name":"Named", "inputs":[word("a"), word("b")]}),
            serde_json::json!({"type":"receive", "stateMutability":"payable"}),
            serde_json::json!({"type":"fallback", "stateMutability":"nonpayable"}),
        ];

        let s = Interface::default().render("Example", &abi).unwrap();

        for line in [
            "function set(uint256) external;", "function pay(uint256) external payable;",
            "function get(uint256) external view;", "event Paid(address indexed, uint256);",
            "function move(bytes calldata from, bytes calldata to) external;",
            "function twice(bytes calldata, bytes calldata) external;",
            "function wait(bytes calldata, bytes calldata) external;",
            "event Sent(address indexed from, uint256 amount);", "event Late(address indexed, uint256);",
            "error Short(uint256, uint256);", "error Named(uint256 a, uint256 b);",
            "    receive() external payable;", "    fallback() external;",
        ] {
            assert!(s.contains(&format!("{line}\n")), "{line} in\n{s}");
        }
    }

    #[test]
    fn a_struct_is_declared_once_by_its_name() {
        let of = |member: &str| serde_json::json!({"type":"tuple", "name":"pair", "internalType":"struct Pair",
            "components":[{"type":"address", "name":"who"}, {"type":"uint256", "name":member}]});
        let items = |member: &str| [
            serde_json::json!({"type":"function", "name":"put", "stateMutability":"nonpayable", "inputs":[of(member)], "outputs":[]}),
            serde_json::json!({"type":"event", "name":"Put", "inputs":[of(member)]}),
            serde_json::json!({"type":"error", "name":"Bad", "inputs":[of(member)]}),
        ];

        let s = Interface::default().render("Example", &items("amount")).unwrap();

        for line in ["struct Pair { address who; uint256 amount; }", "function put(Pair calldata pair) external;",
            "event Put(Pair pair);", "error Bad(Pair pair);"] {
            assert_eq!(s.matches(line).count(), 1, "{line} in\n{s}");
        }
        // A name that Solidity refuses, and all members are numbered.
        let s = Interface::default().render("Example", &items("days")).unwrap();
        assert!(s.contains("struct Pair { address field0; uint256 field1; }"), "{s}");
    }

    #[test]
    fn a_struct_comes_after_those_within_it() {
        let item = |name: &str, list: &str| serde_json::json!({"type":format!("tuple{list}"), "name":name,
            "internalType":format!("struct Item{list}"), "components":[{"type":"uint256", "name":"id"}]});
        let order = |list: &str| serde_json::json!({"type":format!("tuple{list}"), "name":"order", "internalType":format!("struct Order{list}"),
            "components":[item("items", "[]"), item("fee", ""), {"type":"bytes", "name":"note"}]});
        let method = |name: &str, list: &str| serde_json::json!(
            {"type":"function", "name":name, "stateMutability":"view", "inputs":[order(list)], "outputs":[]});

        let s = Interface::default().render("Example", &[method("all", "[]"), method("one", "")]).unwrap();

        let structs = "    struct Item { uint256 id; }\n    struct Order { Item[] items; Item fee; bytes note; }\n";
        assert_eq!((s.matches(structs).count(), s.matches("struct ").count()), (1, 2), "{s}");
        assert!(s.contains("function all(Order[] calldata order) external view;"), "{s}");
        assert!(s.contains("function one(Order calldata order) external view;"), "{s}");
    }

    #[test]
    fn a_mutability_that_is_missing_or_unknown_is_refused() {
        for mode in [Value::Null, "constant".into()] {
            let f = serde_json::json!({"type":"function", "name":"f", "stateMutability":mode, "inputs":[], "outputs":[]});
            assert!(Interface::default().render("Example", &[f]).is_err());
        }
    }

    #[test]
    fn a_failed_write_leaves_no_file() {
        let raw = Arguments::Raw;
        for blocked in tx_files("example") {
            let dir = tempfile::tempdir().unwrap();
            // Nothing can be written over a directory.
            fs::create_dir(dir.path().join(&blocked)).unwrap();

            let error = tx_emit("example", dir.path(), &[], Some(&[0xf3]), &[], &raw).unwrap_err().to_string();

            assert!(error.contains(&blocked), "{error}");
            assert!(tx_files("example").iter().all(|f| !dir.path().join(f).is_file()), "{blocked}");
        }
        let dir = tempfile::tempdir().unwrap();
        tx_emit("example", dir.path(), &[], Some(&[0xf3]), &[], &raw).unwrap();
        assert!(tx_files("example").iter().all(|f| dir.path().join(f).is_file()));
    }

    #[test]
    fn a_stateful_export_without_creation_code_deploys_nothing() {
        let dir = tempfile::tempdir().unwrap();

        let files = tx_emit("example", dir.path(), &[], None, &[], &Arguments::Raw).unwrap();

        assert_eq!(files, ["Example.abi.json", "IExample.sol"]);
        assert!(!dir.path().join("ExampleDeploy.sol").exists());
    }

    #[test]
    fn constructor_arguments() {
        let typed = |names: &[&str]| Arguments::Typed(names.iter().map(|n| ("uint256".into(), n.to_string())).collect());

        for (arguments, signature, passed) in [
            (typed(&["cap", "amount"]), "deploy(uint256 cap, uint256 amount)", "(abi.encode(cap, amount))"),
            // One name that Solidity refuses, and all are numbered.
            (typed(&["cap", "memory"]), "deploy(uint256 arg0, uint256 arg1)", "(abi.encode(arg0, arg1))"),
            (typed(&["uint8"]), "deploy(uint256 arg0)", "(abi.encode(arg0))"),
            (typed(&["x'"]), "deploy(uint256 arg0)", "(abi.encode(arg0))"),
            (typed(&["tarnCreate"]), "deploy(uint256 arg0)", "(abi.encode(arg0))"),
            (typed(&["abi"]), "deploy(uint256 arg0)", "(abi.encode(arg0))"),
            (typed(&[]), "deploy()", "(\"\")"),
            (Arguments::Raw, "deploy(bytes memory args)", "(args)"),
        ] {
            let s = tx_library("Example", &[0x5f, 0xf3], &[], &arguments).unwrap();
            assert!(s.contains(&format!("function {signature} internal")), "{s}");
            assert!(s.contains(&format!("return tarnCreate{passed};")) && s.contains("hex\"5ff3\""), "{s}");
        }
    }

    #[test]
    fn nested_dynamic_tuple() {
        let abi = serde_json::json!({"type":"function","name":"read","stateMutability":"pure",
            "inputs":[{"type":"tuple[]","components":[{"type":"address"},{"type":"uint32"}]}],
            "outputs":[{"type":"bytes"},{"type":"bool"}]});
        let s = Interface::default().render("Example", &[abi]).unwrap();
        assert!(s.contains("struct Tuple1 { address field0; uint32 field1; }"));
        assert!(s.contains("read(Tuple1[] calldata) external pure returns (bytes memory, bool)"));
    }
}
