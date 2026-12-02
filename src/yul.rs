//! The Yul side of the `verbatim` output form: a wrapper object around a
//! fragment, replacing a function body in solc's IR, and running solc on Yul.

use std::io::Write;
use std::process::{Command, Stdio};

/// A runtime Yul object with the kernel as one `verbatim`: it reads the inputs
/// at their calldata offsets and returns the outputs as words. solc compiles
/// it but does not look inside the fragment.
pub fn wrapper(name: &str, inputs: &[u32], outputs: usize, fragment_hex: &str) -> String {
    let outs: Vec<String> = (0..outputs).map(|i| format!("o{i}")).collect();
    let args: String = inputs.iter().map(|offset| format!(", calldataload({offset})")).collect();
    let inputs = inputs.len();
    let stores: String = outs.iter().enumerate().map(|(i, o)| format!("        mstore({}, {o})\n", 32 * i)).collect();
    format!(
        "object \"{name}\" {{\n    code {{\n        let {} := verbatim_{inputs}i_{outputs}o(hex\"{fragment_hex}\"{args})\n{stores}        return(0, {})\n    }}\n}}\n",
        outs.join(", "),
        32 * outputs
    )
}

pub struct Inlined {
    pub source: String,
    pub function: String,
    pub inputs: usize,
    pub outputs: usize,
}

fn names(list: &str) -> Vec<&str> {
    list.split(',').map(str::trim).filter(|name| !name.is_empty()).collect()
}

/// Replace the body of the one function whose name starts with `prefix` by a
/// `verbatim` holding the fragment. Name and signature stay, so callers are
/// untouched. The function must return something.
pub fn inline(source: &str, prefix: &str, fragment_hex: &str) -> Result<Inlined, String> {
    let needle = format!("function {prefix}");
    let mut found = None;
    for (at, _) in source.match_indices(&needle) {
        let name_at = at + "function ".len();
        let rest = &source[name_at..];
        let Some(open) = rest.find('(') else { continue };
        if !rest[..open].chars().all(|c| c.is_alphanumeric() || c == '_') {
            continue;
        }
        let Some(close) = rest.find(')') else { continue };
        let Some(brace) = rest.find('{') else { continue };
        let Some(returns) = rest[close + 1..brace].trim().strip_prefix("->") else { continue };
        if found.is_some() {
            return Err(format!("more than one function matches {prefix}"));
        }
        found = Some((&rest[..open], names(&rest[open + 1..close]), names(returns), name_at + brace + 1));
    }
    let (function, args, returns, body_at) = found.ok_or(format!("no function matches {prefix}"))?;

    // The body ends at the brace that closes the one the header opened.
    let mut depth = 1;
    let mut end = body_at;
    for (offset, c) in source[body_at..].char_indices() {
        depth += match c {
            '{' => 1,
            '}' => -1,
            _ => 0,
        };
        if depth == 0 {
            end = body_at + offset + 1;
            break;
        }
    }
    if depth != 0 {
        return Err(format!("{function}: unbalanced braces"));
    }
    let call = format!("verbatim_{}i_{}o(hex\"{fragment_hex}\", {})", args.len(), returns.len(), args.join(", "));
    let body = format!("\n                {} := {call}\n            }}", returns.join(", "));
    Ok(Inlined {
        source: format!("{}{body}{}", &source[..body_at], &source[end..]),
        function: function.to_string(),
        inputs: args.len(),
        outputs: returns.len(),
    })
}

/// Compile a Yul object with solc (optimizer on, 500 runs, osaka) and return
/// its runtime bytecode as hex: the deployed object if there is one, else the
/// object itself.
pub fn compile(solc: &str, source: &str) -> Result<String, String> {
    let request = serde_json::json!({
        "language": "Yul",
        "sources": { "in.yul": { "content": source } },
        "settings": {
            "optimizer": { "enabled": true, "runs": 500 },
            "evmVersion": "osaka",
            "outputSelection": { "*": { "*": ["evm.bytecode.object", "evm.deployedBytecode.object"] } },
        },
    });
    let mut child = Command::new(solc)
        .arg("--standard-json")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|why| format!("cannot run {solc}: {why}"))?;
    child.stdin.take().expect("stdin").write_all(request.to_string().as_bytes()).map_err(|why| why.to_string())?;
    let output = child.wait_with_output().map_err(|why| why.to_string())?;
    let reply: serde_json::Value = serde_json::from_slice(&output.stdout).map_err(|why| format!("solc output: {why}"))?;

    let errors: Vec<&str> = reply["errors"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|error| error["severity"] == "error")
        .filter_map(|error| error["formattedMessage"].as_str())
        .collect();
    if !errors.is_empty() {
        return Err(errors.join("\n"));
    }
    let contracts = reply["contracts"]["in.yul"].as_object().ok_or("solc returned no contract")?;
    let evm = &contracts.values().next().ok_or("solc returned no contract")?["evm"];
    let code = match evm["deployedBytecode"]["object"].as_str() {
        Some(code) if !code.is_empty() => code,
        _ => evm["bytecode"]["object"].as_str().ok_or("solc returned no bytecode")?,
    };
    Ok(code.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    const IR: &str = "object \"C\" {\n    code {\n        function fun_keep_1(a) -> r {\n            r := add(a, 1)\n        }\n        function fun_hash_7(x, y) -> out {\n            if x { out := y }\n            out := add(x, y)\n        }\n    }\n}\n";

    #[test]
    fn inline_replaces_only_the_named_body() {
        let fragment = "0102";

        let inlined = inline(IR, "fun_hash_", fragment).expect("one match");

        assert_eq!((inlined.function.as_str(), inlined.inputs, inlined.outputs), ("fun_hash_7", 2, 1));
        assert!(inlined.source.contains("out := verbatim_2i_1o(hex\"0102\", x, y)"));
        assert!(!inlined.source.contains("if x"));
        assert!(inlined.source.contains("r := add(a, 1)"));
        assert_eq!(inlined.source.matches('{').count(), inlined.source.matches('}').count());
    }

    #[test]
    fn inline_refuses_an_ambiguous_prefix() {
        let prefix = "fun_";

        let result = inline(IR, prefix, "00");

        assert!(result.is_err());
    }

    #[test]
    fn inline_refuses_a_missing_function() {
        let prefix = "fun_absent_";

        let result = inline(IR, prefix, "00");

        assert!(result.is_err());
    }

    #[test]
    fn wrapper_loads_inputs_and_stores_outputs_in_order() {
        let fragment = "5b";

        let source = wrapper("K", &[0, 32], 2, fragment);

        assert!(source.contains("let o0, o1 := verbatim_2i_2o(hex\"5b\", calldataload(0), calldataload(32))"));
        assert!(source.contains("mstore(0, o0)\n        mstore(32, o1)\n        return(0, 64)"));
    }
}
