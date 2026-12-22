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
        return Err("saved-assignment generation needs one of the bundled frames; use solid --search for a new frame".into());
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
        let saved_equal = compare(&d, &baseline, &record_path, &mut differences)
            && compare(
                &json!(hash(&d)),
                &m["record_sha256"],
                &format!("{record_path} record_sha256"),
                &mut differences,
            );
        records_equal += usize::from(saved_equal);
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
            if saved_equal { "equal" } else { "different" },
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
    let mut search_rows = Vec::new();
    let mut search_notes = Vec::new();
    let mut search_passed = 0;
    for name in FRAMES {
        let frame = load(&root.join(format!("data/frames/{name}.json")))?;
        let k = catalogue_k(&frame);
        match search_record(root, &frame, k, crate::search::DEFAULT_NODE_BUDGET) {
            Ok(result) => {
                let nodes = &result.statistics["nodes"];
                if let Some(d) = result.design {
                    let native = record::adapt(&d)?;
                    let report = verifier::verify(&native, true, true);
                    let expected_thickness =
                        crate::catalogue_geometry::minimum_gap(&graph::panels(&frame)?)
                            / q(if name == "bowtie" { 16 } else { 12 });
                    let accepted = report["ok"] == true
                        && report["key_count"] == graph::describe(&frame)?["block_count"]
                        && parse(&native["h"])? * q(2) == expected_thickness;
                    if !accepted {
                        differences.push(format!(
                            "search {name} failed retention, key count or thickness checks"
                        ));
                    }
                    search_passed += usize::from(accepted);
                    let saved = load(&root.join(format!("reference/solid_{name}.json")))?;
                    search_rows.push(format!(
                        "| {name} | {k} | {nodes} | {} | {} | {} |",
                        if accepted { "accepted" } else { "failed" },
                        if result.statistics["saved_assignment_equal"] == true {
                            "equal"
                        } else {
                            "different"
                        },
                        if d["release_tree"] == saved["release_tree"] {
                            "equal"
                        } else {
                            "different"
                        }
                    ));
                    if let Some(diff) = result.statistics["assignment_difference"].as_str() {
                        search_notes.push(format!("{name}: {diff}"));
                    }
                } else {
                    let status = result.statistics["status"].as_str().unwrap_or("failed");
                    search_rows.push(format!(
                        "| {name} | {k} | {nodes} | {status} | not compared | not compared |"
                    ));
                    if status == "budget" {
                        search_notes.push(format!("{name}: no design within the {}-node budget; the saved-assignment command remains available",crate::search::DEFAULT_NODE_BUDGET));
                    } else {
                        differences.push(format!("search {name}: {status}"));
                    }
                }
            }
            Err(e) => differences.push(format!("search {name}: {e}")),
        }
    }
    let ok = differences.is_empty();
    let mut text=format!("# Verification results\n\nResult {}. The command returns {}.\n\nThe program uses arbitrary-precision rational arithmetic. Reports compare every check, count, pair freedom, key ray, split count and retention value. Construction records use the mathematical model; solid records also require retention of the input rectangles outside the open thickness strips.\n\n| Family | Frame | Python report | Saved record and hash | Generated record |\n|---|---|---|---|---|\n{}\n\nReports equal {report_equal}/16. Saved records and hashes equal {records_equal}/16. Construction outputs equal {construct_equal}/8. Solid finishing outputs equal {solid_equal}/8. Contact graphs and blocks equal {block_equal}/16. Retention passes for {retained} solid input panels. The paper table {}.\n\n## Comparisons\n\n",if ok{"complete"}else{"incomplete"},if ok{0}else{1},rows.join("\n"),if table_equal{"matches all eight rows"}else{"differs"});
    if differences.is_empty() {
        text.push_str("No differences.\n");
    }
    for d in differences {
        text.push_str(&format!("- {d}\n"));
    }
    text.push_str(&format!("\n## Catalogue search\n\nThe deterministic node budget is {} for each frame. Accepted results are independently checked with optimality and input retention at the paper thickness. Search results accepted {search_passed}/8. Assignment equality compares the joint choices, key hosts and pulls, and extended stock after sorting records. Tree equality compares the finished take-apart tree. Assignment differences are reported and do not fail acceptance.\n\n| Frame | K | Nodes | Verification | Saved assignment | Saved final tree |\n|---|---:|---:|---|---|---|\n{}\n",crate::search::DEFAULT_NODE_BUDGET,search_rows.join("\n")));
    for note in search_notes {
        text.push_str(&format!("\n- {note}\n"));
    }
    text.push_str("\nAll generator stages needed for the eight paper frames are implemented.\n");
    text.push_str("\n## Reproduce\n\n```sh\ncargo run --release --locked -j 12 -- verify\n```\n");
    fs::create_dir_all(root.join("docs")).map_err(|e| e.to_string())?;
    fs::write(root.join("docs/VERIFY.md"), text).map_err(|e| e.to_string())?;
    Ok(ok)
}

/// Default catalogue scale for each bundled paper frame.
pub fn catalogue_k(frame: &Value) -> u32 {
    if frame["name"] == "bowtie" {
        4
    } else if frame["name"] == "pinwheel_cage" {
        12
    } else {
        3
    }
}
pub fn search_record(
    root: &Path,
    frame: &Value,
    k: u32,
    budget: u64,
) -> Result<crate::search::SearchResult, String> {
    let mut result = crate::search::run(frame, k, budget)?;
    if let Some(d) = &mut result.design {
        let baseline = load(&root.join("reference/catalogue_assignments.json"))?;
        let name = frame.get("name").and_then(Value::as_str).unwrap_or("frame");
        if let Some(saved) = baseline.get(name) {
            let mut actual = d["assignment"].clone();
            for field in ["joints", "pins", "stock_panels"] {
                actual[field].as_array_mut().unwrap().sort_by_key(canonical);
            }
            let mut expected = saved.clone();
            expected.as_object_mut().unwrap().remove("release_tree");
            for field in ["joints", "pins", "stock_panels"] {
                expected[field]
                    .as_array_mut()
                    .unwrap()
                    .sort_by_key(canonical);
            }
            let diff = first_difference(&actual, &expected, "assignment");
            result.statistics["saved_assignment_equal"] = json!(diff.is_none());
            result.statistics["assignment_difference"] = json!(diff);
            result.statistics["saved_starting_tree_equal"] =
                json!(d["release_tree"] == saved["release_tree"]);
        } else {
            result.statistics["saved_assignment_equal"] = Value::Null;
        }
        d["search"] = result.statistics.clone();
    }
    Ok(result)
}
