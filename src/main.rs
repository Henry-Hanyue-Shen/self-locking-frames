use self_locking_frames::{graph, record, verifier};
use serde_json::{json, Value};
use std::{
    env, fs,
    io::{self, Read},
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
        fs::read_to_string(path).map_err(|e| e.to_string())?
    };
    serde_json::from_str(&text).map_err(|e| e.to_string())
}
fn run() -> Result<bool, String> {
    let args: Vec<_> = env::args().skip(1).collect();
    if args.is_empty() || args[0] == "--help" {
        println!("self-locking-frames\n\nverify-design <record> [--retain-input | --model-only]\nblocks <frame>");
        return Ok(true);
    }
    let input = read(args.get(1).ok_or("missing input file")?)?;
    match args[0].as_str() {
        "verify-design" => {
            let retention = if args.iter().any(|s| s == "--retain-input") {
                true
            } else if args.iter().any(|s| s == "--model-only") {
                false
            } else {
                input.get("solids").is_some()
            };
            let report = match record::adapt(&input) {
                Ok(native) => verifier::verify(&native, true, retention),
                Err(e) => json!({"ok":false,"checks":{"schema":false},"errors":[e]}),
            };
            println!("{}", serde_json::to_string(&report).unwrap());
            Ok(report["ok"] == true)
        }
        "blocks" => {
            let frame = if input.get("frame").is_some() {
                &input["frame"]
            } else {
                &input
            };
            println!("{}", graph::describe(frame)?);
            Ok(true)
        }
        s => Err(format!("unknown command {s}")),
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
