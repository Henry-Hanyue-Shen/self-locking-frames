use self_locking_frames::{construction, graph, record, reproduce, verifier};
use serde_json::{json, Value};
use std::{
    env, fs,
    io::{self, Read},
    path::PathBuf,
    process::ExitCode,
};
fn read(path: &str) -> Result<Value, String> {
    let text = if path == "-" {
        let mut s = String::new();
        io::stdin()
            .read_to_string(&mut s)
            .map_err(|e| e.to_string())?;
        s
    } else {
        fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?
    };
    serde_json::from_str(&text).map_err(|e| e.to_string())
}
const HELP:&str="self-locking-frames\n\nconstruct <frame>\nverify-design <record> [--retain-input | --model-only]\nsolid [--search] <frame> [--k K] [--budget N] [--root PATH]\nblocks <frame>\ntable [--root PATH]\nverify [--root PATH]\n\nJSON output uses exact rational strings. Use - to read JSON from standard input.\nThe default repository root is the current directory.\nSolid generation finishes saved assignments for eight bundled frames.\n--search uses deterministic catalogue and take-apart search with a node budget.\nverify writes docs/VERIFY.md and returns nonzero for any unresolved comparison.";
fn crate_budget() -> u64 {
    self_locking_frames::search::DEFAULT_NODE_BUDGET
}
fn run() -> Result<bool, String> {
    let mut args: Vec<_> = env::args().skip(1).collect();
    if args.is_empty() || args.iter().any(|a| a == "--help" || a == "-h") {
        println!("{HELP}");
        return Ok(true);
    }
    let mut root = PathBuf::from(".");
    if let Some(i) = args.iter().position(|a| a == "--root") {
        root = PathBuf::from(args.get(i + 1).ok_or("--root needs a path")?);
        args.drain(i..=i + 1);
    }
    let command = args.remove(0);
    let search_mode = if command == "solid" {
        if let Some(i) = args.iter().position(|a| a == "--search") {
            args.remove(i);
            true
        } else {
            false
        }
    } else {
        false
    };
    let mut search_k = None;
    let mut node_budget = crate_budget();
    if search_mode {
        for flag in ["--k", "--budget"] {
            if let Some(i) = args.iter().position(|a| a == flag) {
                let value = args
                    .get(i + 1)
                    .ok_or("search option needs a positive integer")?
                    .parse::<u64>()
                    .map_err(|_| "search option needs a positive integer")?;
                if value == 0 {
                    return Err("search option needs a positive integer".into());
                }
                if flag == "--k" {
                    search_k = Some(u32::try_from(value).map_err(|_| "K is too large")?)
                } else {
                    node_budget = value
                }
                args.drain(i..=i + 1);
            }
        }
    }
    match command.as_str() {
        "table" | "verify" => {
            if !args.is_empty() {
                return Err("unexpected argument".into());
            }
            if command == "verify" {
                let ok = reproduce::verify_repository(&root)?;
                println!("Wrote {}", root.join("docs/VERIFY.md").display());
                Ok(ok)
            } else {
                println!("frame,n,blocks,keys,parts,boxes");
                for row in reproduce::table(&root)? {
                    println!(
                        "{},{},{},{},{},{}",
                        row["frame"].as_str().unwrap(),
                        row["n"],
                        row["blocks"],
                        row["keys"],
                        row["parts"],
                        row["boxes"]
                    );
                }
                Ok(true)
            }
        }
        "construct" | "solid" | "blocks" | "verify-design" => {
            if args.is_empty() {
                return Err("missing input file".into());
            }
            let path = args.remove(0);
            if command != "verify-design" && !args.is_empty() {
                return Err("unexpected argument".into());
            }
            if args
                .iter()
                .any(|a| a != "--retain-input" && a != "--model-only")
                || args.len() > 1
            {
                return Err("choose at most one retention option".into());
            }
            let input = if command == "solid" && reproduce::FRAMES.contains(&path.as_str()) {
                reproduce::load(&root.join(format!("data/frames/{path}.json")))?
            } else {
                read(&path)?
            };
            match command.as_str() {
                "construct" => {
                    println!(
                        "{}",
                        reproduce::canonical(&construction::construct_record(&input)?)
                    );
                    Ok(true)
                }
                "solid" => {
                    if search_mode {
                        let result = reproduce::search_record(
                            &root,
                            &input,
                            search_k.unwrap_or_else(|| reproduce::catalogue_k(&input)),
                            node_budget,
                        )?;
                        if let Some(d) = result.design {
                            println!("{}", reproduce::canonical(&d));
                            return Ok(true);
                        }
                        println!("{}", json!({"ok":false,"search":result.statistics}));
                        return Ok(false);
                    }
                    println!(
                        "{}",
                        reproduce::canonical(&reproduce::solid_record(&root, &input)?)
                    );
                    Ok(true)
                }
                "blocks" => {
                    let frame = if input["frame"].is_object() {
                        &input["frame"]
                    } else {
                        &input
                    };
                    let result = graph::describe(frame)?;
                    let ok = result["connected"] == true && result["endpoint_contacts"] == true;
                    println!("{result}");
                    Ok(ok)
                }
                _ => {
                    let retention = match args.first().map(String::as_str) {
                        Some("--retain-input") => true,
                        Some("--model-only") => false,
                        _ => input.get("solids").is_some(),
                    };
                    let report = match record::adapt(&input) {
                        Ok(native) => verifier::verify(&native, true, retention),
                        Err(e) => json!({"ok":false,"checks":{"schema":false},"errors":[e]}),
                    };
                    println!("{}", reproduce::canonical(&report));
                    Ok(report["ok"] == true)
                }
            }
        }
        _ => Err(format!("unknown command {command}")),
    }
}
fn main() -> ExitCode {
    match run() {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}
