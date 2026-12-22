use crate::{construction, exact::*, graph, record, solid, verifier};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{fs, path::Path};

pub const FRAMES: [&str; 8] = [
    "closedbox",
    "openbox",
    "shelf_unit",
    "cab1_10",
    "pinwheel_cage",
    "twostep_sidewall",
    "bowtie",
    "staircase",
];
pub fn load(path: &Path) -> Result<Value, String> {
    let s = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    serde_json::from_str(&s).map_err(|e| format!("{}: {e}", path.display()))
}
pub fn canonical(d: &Value) -> String {
    serde_json::to_string(d).unwrap()
}
pub fn hash(d: &Value) -> String {
    format!("{:x}", Sha256::digest(canonical(d).as_bytes()))
}
pub fn solid_record(root: &Path, frame: &Value) -> Result<Value, String> {
    let name = label(&frame["name"])?;
    if !FRAMES.contains(&name.as_str()) {
        return Err("solid generation uses saved joint assignments for the bundled frames; catalogue search is not ported".into());
    }
    let text =
        fs::read_to_string(root.join("reference/solid_inputs.jsonl")).map_err(|e| e.to_string())?;
    for line in text.lines().filter(|l| !l.trim().is_empty()) {
        let seed: Value = serde_json::from_str(line).map_err(|e| e.to_string())?;
        if seed["frame"] == name {
            return solid::finish(frame, &seed);
        }
    }
    Err("saved solid joint assignment not found".into())
}
pub fn table(root: &Path) -> Result<Vec<Value>, String> {
    let mut out = Vec::new();
    for name in FRAMES {
        let f = load(&root.join(format!("data/frames/{name}.json")))?;
        let d = construction::construct(&f)?;
        let blocks = graph::describe(&f)?;
        out.push(json!({"frame":name,"n":arr(&d["frame"]["panels"])?.len(),"blocks":blocks["block_count"],"keys":arr(&d["keys"])?.len(),"parts":arr(&d["parts"])?.len(),"boxes":arr(&d["parts"])?.iter().map(|p|p["boxes"].as_array().unwrap().len()).sum::<usize>()}));
    }
    Ok(out)
}
pub fn first_difference(a: &Value, b: &Value, path: &str) -> Option<String> {
    if a == b {
        return None;
    }
    match (a, b) {
        (Value::Object(a), Value::Object(b)) => {
            for k in a.keys().chain(b.keys()) {
                match (a.get(k), b.get(k)) {
                    (Some(a), Some(b)) => {
                        if let Some(d) = first_difference(a, b, &format!("{path}.{k}")) {
                            return Some(d);
                        }
                    }
                    _ => return Some(format!("{path}.{k} (missing field)")),
                }
            }
        }
        (Value::Array(a), Value::Array(b)) => {
            if a.len() != b.len() {
                return Some(format!("{path}.length ({} versus {})", a.len(), b.len()));
            }
            for (i, (a, b)) in a.iter().zip(b).enumerate() {
                if let Some(d) = first_difference(a, b, &format!("{path}[{i}]")) {
                    return Some(d);
                }
            }
        }
        _ => {}
    }
    Some(format!("{path} ({a} versus {b})"))
}
fn compare(a: &Value, b: &Value, where_: &str, differences: &mut Vec<String>) -> bool {
    if let Some(d) = first_difference(a, b, where_) {
        differences.push(d);
        false
    } else {
        true
    }
}
/// Recompute geometry and reports. Every unresolved comparison makes this return false.
pub fn verify_repository(root: &Path) -> Result<bool, String> {
    match verify_inner(root) {
        Ok(ok) => Ok(ok),
        Err(e) => {
            fs::create_dir_all(root.join("docs")).map_err(|e| e.to_string())?;
            let text = format!("# Verification results\n\nResult incomplete. The command returns 1.\n\nInput comparison failed\n\n{}\n",e.replace(root.to_string_lossy().as_ref(),"."));
            fs::write(root.join("docs/VERIFY.md"), text).map_err(|e| e.to_string())?;
            Ok(false)
        }
    }
}
fn verify_inner(root: &Path) -> Result<bool, String> {
    let manifest = load(&root.join("reference/manifest.json"))?;
    let mut seen = std::collections::BTreeSet::new();
    for m in arr(&manifest)? {
        let family = label(&m["family"])?;
        let name = label(&m["frame"])?;
        if !["construction", "solid"].contains(&family.as_str())
            || !FRAMES.contains(&name.as_str())
            || !seen.insert((family.clone(), name))
        {
            return Err("manifest contains an unknown or duplicate design".into());
        }
        if m["require_containment"] != json!(family == "solid") {
            return Err("manifest retention mode differs from the design family".into());
        }
    }
    if seen.len() != 16 {
        return Err("manifest must contain the sixteen distinct designs".into());
    }
    let mut differences = Vec::new();
    let mut rows = Vec::new();
    let mut report_equal = 0;
    let mut records_equal = 0;
    let mut construct_equal = 0;
    let mut solid_equal = 0;
    let mut raw_equal = 0;
    let mut block_equal = 0;
    let mut retained = 0;
    for m in arr(&manifest)? {
        let family = label(&m["family"])?;
        let name = label(&m["frame"])?;
        let record_path = format!("data/designs/{family}/{name}.json");
        let reference_path = format!("reference/{family}_{name}.json");
        let d = load(&root.join(&record_path))?;
        let baseline = load(&root.join(&reference_path))?;
        let expected_report = load(&root.join(format!("reference/{family}_{name}_report.json")))?;
        let native = record::adapt(&d)?;
        let retention = m["require_containment"]
            .as_bool()
            .ok_or("missing containment mode")?;
        let report = verifier::verify(&native, true, retention);
        let report_match = compare(
            &report,
            &expected_report,
            &format!("{record_path} report"),
            &mut differences,
        );
        report_equal += usize::from(report_match);
        if report["ok"] != true {
            differences.push(format!("{record_path} failed design checks"));
        }
        if retention {
            retained += report["containment"]
                .as_object()
                .unwrap()
                .values()
                .filter(|v| v["ok"] == true)
                .count();
        }
        let published_equal = compare(&d, &baseline, &record_path, &mut differences)
            && compare(
                &json!(hash(&d)),
                &m["published_sha256"],
                &format!("{record_path} published_sha256"),
                &mut differences,
            );
        records_equal += usize::from(published_equal);
        let frame = load(&root.join(format!("data/frames/{name}.json")))?;
        let block_report = graph::describe(&frame)?;
        let block_match = compare(
            &block_report["block_count"],
            &expected_report["block_count"],
            &format!("{name} block_count"),
            &mut differences,
        ) && compare(
            &block_report["blocks"],
            &expected_report["blocks"],
            &format!("{name} blocks"),
            &mut differences,
        ) && compare(
            &block_report["graph_edges"],
            &expected_report["graph_edges"],
            &format!("{name} graph_edges"),
            &mut differences,
        );
        block_equal += usize::from(block_match);
        let generated = if family == "construction" {
            construction::construct_record(&frame)
        } else {
            solid_record(root, &frame)
        };
        let generated_match = match generated {
            Ok(g) => {
                let equal = compare(&g, &baseline, &format!("{family} {name}"), &mut differences);
                if family == "construction" {
                    construct_equal += usize::from(equal);
                    let source_match = json!(hash(&g)) == m["original_sha256"];
                    raw_equal += usize::from(source_match);
                    if !source_match {
                        differences.push(format!("{family} {name} original_sha256 differs after public metadata and identifier changes"));
                    }
                } else {
                    solid_equal += usize::from(equal)
                }
                equal
            }
            Err(e) => {
                differences.push(format!("{family} {name}: {e}"));
                false
            }
        };
        rows.push(format!(
            "| {family} | {name} | {} | {} | {} |",
            if report_match { "equal" } else { "different" },
            if published_equal {
                "equal"
            } else {
                "different"
            },
            if generated_match {
                "equal"
            } else {
                "unresolved"
            }
        ));
    }
    if arr(&manifest)?.len() != 16 {
        differences.push("reference/manifest.json must contain sixteen records".into())
    }
    let counts = table(root)?;
    let expected_table = load(&root.join("reference/paper_table.json"))?;
    let table_equal = compare(&json!(counts), &expected_table, "table", &mut differences);
    differences.push("solid catalogue assignment and take-apart search are not ported; seven outputs are finished from saved joint assignments".into());
    let ok = differences.is_empty();
    let mut text=format!("# Verification results\n\nResult {}. The command returns {}.\n\nThe program uses arbitrary-precision rational arithmetic. Reports compare every check, count, pair freedom, key ray, split count and retention value. Construction records use the mathematical model; solid records also require retention of the input rectangles outside the open thickness strips.\n\n| Family | Frame | Python report | Published record and hash | Generated record |\n|---|---|---|---|---|\n{}\n\nReports equal {report_equal}/16. Saved public records and hashes equal {records_equal}/16. Construction outputs equal {construct_equal}/8. Solid finishing outputs equal {solid_equal}/8. Contact graphs and blocks equal {block_equal}/16. Retention passes for {retained} solid input panels. The paper table {}.\n\nOriginal construction byte hashes equal {raw_equal}/8. Public records change key labels, schema and routing field names, provenance paths and the arithmetic label. Geometry, schedules and rational coordinates are retained. Both original and public hashes are in `reference/manifest.json`.\n\n## Open comparisons\n\n",if ok{"complete"}else{"incomplete"},if ok{0}else{1},rows.join("\n"),if table_equal{"matches all eight rows"}else{"differs"});
    for d in differences {
        text.push_str(&format!("- {d}\n"));
    }
    text.push_str("\n## Reproduce\n\n```sh\ncargo run --release --locked -j 12 -- verify\n```\n");
    fs::create_dir_all(root.join("docs")).map_err(|e| e.to_string())?;
    fs::write(root.join("docs/VERIFY.md"), text).map_err(|e| e.to_string())?;
    Ok(ok)
}
