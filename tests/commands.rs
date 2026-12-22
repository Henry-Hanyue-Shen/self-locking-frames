use self_locking_frames::{exact::q, reproduce};
use serde_json::{json, Value};
use std::{
    fs,
    io::Write,
    path::Path,
    process::{Command, Stdio},
};
fn binary() -> Command {
    Command::new(env!("CARGO_BIN_EXE_self-locking-frames"))
}
#[test]
fn invalid_design_has_nonzero_exit() {
    let mut child = binary()
        .args(["verify-design", "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(br#"{"h":0}"#)
        .unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(!output.status.success());
    let r: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(r["checks"]["schema"], false);
}
#[test]
fn unknown_flags_fail() {
    assert!(!binary()
        .args(["blocks", "-", "--unexpected"])
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .unwrap()
        .success());
}
#[test]
fn verification_names_an_introduced_difference() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let temp = root
        .join("target")
        .join(format!("comparison-test-{}", std::process::id()));
    if temp.exists() {
        fs::remove_dir_all(&temp).unwrap();
    }
    fs::create_dir_all(&temp).unwrap();
    fn copy(source: &Path, dest: &Path) {
        fs::create_dir_all(dest).unwrap();
        for entry in fs::read_dir(source).unwrap() {
            let e = entry.unwrap();
            let target = dest.join(e.file_name());
            if e.path().is_dir() {
                copy(&e.path(), &target)
            } else {
                fs::copy(e.path(), target).unwrap();
            }
        }
    }
    copy(&root.join("reference"), &temp.join("reference"));
    copy(&root.join("data"), &temp.join("data"));
    let path = temp.join("reference/paper_table.json");
    let mut d = reproduce::load(&path).unwrap();
    d[0]["boxes"] = json!(245);
    fs::write(path, reproduce::canonical(&d)).unwrap();
    let status = binary()
        .arg("verify")
        .arg("--root")
        .arg(&temp)
        .stdout(Stdio::null())
        .status()
        .unwrap();
    assert!(!status.success());
    let report = fs::read_to_string(temp.join("docs/VERIFY.md")).unwrap();
    assert!(
        report.contains("table[0].boxes (244 versus 245)"),
        "{report}"
    );
    fs::remove_dir_all(temp).unwrap();
}
#[test]
fn decimal_strings_remain_exact() {
    assert_eq!(
        self_locking_frames::exact::parse(&json!("1.25e-2")).unwrap(),
        q(1) / q(80)
    );
}
#[test]
fn missing_reference_replaces_the_report_with_failure() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let temp = root
        .join("target")
        .join(format!("missing-reference-test-{}", std::process::id()));
    fs::create_dir_all(temp.join("docs")).unwrap();
    fs::write(temp.join("docs/VERIFY.md"), "stale success").unwrap();
    assert!(!reproduce::verify_repository(&temp).unwrap());
    let report = fs::read_to_string(temp.join("docs/VERIFY.md")).unwrap();
    assert!(report.contains("Input comparison failed"));
    assert!(!report.contains("stale success"));
    fs::remove_dir_all(temp).unwrap();
}

#[test]
fn search_command_reports_budget_exhaustion() {
    let result = binary()
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args(["solid", "--search", "cab1_10", "--k", "3", "--budget", "1"])
        .output()
        .unwrap();
    assert!(!result.status.success());
    let d: Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(d["ok"], false);
    assert_eq!(d["search"]["nodes"], 1);
    assert_eq!(d["search"]["status"], "budget");
    assert!(d.get("solids").is_none());
}
#[test]
fn saved_pinwheel_command_accepts_a_frame_name() {
    let result = binary()
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args(["solid", "pinwheel_cage"])
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let d: Value = serde_json::from_slice(&result.stdout).unwrap();
    let expected = reproduce::load(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("reference/solid_pinwheel_cage.json"),
    )
    .unwrap();
    assert_eq!(d, expected);
}
