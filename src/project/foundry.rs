//! Standalone Forge imports generated from the same ABI as the JSON artifact.
use super::*;
use super::deploy::creation;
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
    fn params(&mut self, params: &Value, location: &str) -> Result<String> {
        let mut fields = Vec::new();
        for (i, param) in params
            .as_array()
            .ok_or("invalid ABI parameters")?
            .iter()
            .enumerate()
        {
            let ty = param["type"].as_str().ok_or("missing ABI type")?;
            let mut text = if let Some(suffix) = ty.strip_prefix("tuple") {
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
            fields.push(text);
        }
        Ok(fields.join(if location.is_empty() { "; " } else { ", " }))
    }

    fn render(mut self, name: &str, abi: &[Value]) -> Result<String> {
        let mut methods = String::new();
        for error in abi.iter().filter(|f| f["type"] == "error") {
            let name = error["name"].as_str().ok_or("missing error name")?;
            let args = error["inputs"].as_array().ok_or("missing error arguments")?
                .iter().map(|p| format!("{} {}", p["type"].as_str().unwrap_or_default(),
                    p["name"].as_str().unwrap_or_default())).collect::<Vec<_>>().join(", ");
            methods += &format!("    error {name}({args});\n");
        }
        for f in abi.iter().filter(|f| f["type"] == "function") {
            let method = f["name"].as_str().ok_or("missing ABI name")?;
            let inputs = self.params(&f["inputs"], " calldata")?;
            let outputs = self.params(&f["outputs"], " memory")?;
            let mode = match f["stateMutability"].as_str() {
                Some("pure") => "pure",
                Some("view") => "view",
                _ => return Err("expected view or pure ABI".into()),
            };
            methods += &format!("    function {method}({inputs}) external {mode}");
            if !outputs.is_empty() {
                methods += &format!(" returns ({outputs})");
            }
            methods += ";\n";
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
        require(deployed != address(0), "Adder CREATE failed");
        return I{name}(deployed);
    }}
}}
"#
        );
    } else {
        // Runtime addresses are pinned to the canonical deterministic deployer.
        // On a blank Forge chain install the same proxy as evmrun.
        let proxy = evmrun::PROXY_CODE;
        src += &format!(
            r#"interface I{name}Vm {{
    function etch(address target, bytes calldata code) external;
}}

library {name}Deploy {{
    address constant PROXY = 0x4e59b44847b379578588920cA78FbF26c0B4956C;

    function install(bytes memory init, bytes32 expected) private returns (address at) {{
        at = address(uint160(uint256(keccak256(abi.encodePacked(hex"ff", PROXY, bytes32(0), keccak256(init))))));
        if (at.code.length == 0) {{
            (bool ok,) = PROXY.call(abi.encodePacked(bytes32(0), init));
            require(ok, "Adder CREATE2 failed");
        }}
        require(at.codehash == expected, "Adder runtime mismatch");
    }}

    function deploy() internal returns (I{name}) {{
        bytes memory proxy = hex"{proxy}";
        if (PROXY.code.length == 0) {{
            I{name}Vm(address(uint160(uint256(keccak256("hevm cheat code"))))).etch(PROXY, proxy);
        }}
        require(PROXY.codehash == keccak256(proxy), "unexpected CREATE2 proxy");
"#
        );
        let install = |code: &[u8], pins: &[&[u8]]| -> Result<String> {
            Ok(format!(
                "install(hex\"{}\", hex\"{}\")",
                to_hex(&creation(code, pins)?),
                to_hex(&keccak(code))
            ))
        };
        for code in dependencies {
            src += &format!("        {};\n", install(code, &[])?);
        }
        src += &format!("        return I{name}({});\n    }}\n}}\n", install(main, dependencies)?);
    }
    Ok(src)
}

pub(super) fn emit(
    project: &str,
    abi: &[Value],
    main: &[u8],
    dependencies: &[&[u8]],
) -> Result<()> {
    let name = contract_name(project);
    write_changed(
        &format!("out/I{name}.sol"),
        &Interface::default().render(&name, abi)?,
    )?;
    write_changed(
        &format!("out/{name}Deploy.sol"),
        &library(&name, main, dependencies)?,
    )?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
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
