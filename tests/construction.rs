use self_locking_frames::{construction, exact::*, graph, ordering, reproduce, routing, verifier};
use serde_json::{json, Value};
use std::{collections::BTreeSet, path::Path};
fn panel(name: &str, n: usize, c: i64, intervals: [[i64; 2]; 3]) -> Value {
    json!({"id":name,"normal":n,"support":c,"bounds":(0..3).map(|a|if a==n{vec![c,c]}else{intervals[a].to_vec()}).collect::<Vec<_>>()})
}
fn simple(name: &str, n: usize) -> Value {
    panel(name, n, 0, [[0, 1]; 3])
}
fn valid(p: Vec<Value>, b: usize) -> Value {
    let d = construction::construct(&json!({"panels":p})).unwrap();
    let r = verifier::verify(&d, true, false);
    assert_eq!(r["ok"], true, "{r}");
    assert_eq!(r["block_count"], b);
    d
}
#[test]
fn eight_construction_records_and_hashes_match() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let manifest = reproduce::load(&root.join("reference/manifest.json")).unwrap();
    for name in reproduce::FRAMES {
        let f = reproduce::load(&root.join(format!("data/frames/{name}.json"))).unwrap();
        let d = construction::construct_record(&f).unwrap();
        let expected =
            reproduce::load(&root.join(format!("reference/construction_{name}.json"))).unwrap();
        assert_eq!(d, expected, "{name}");
        let row = manifest
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["family"] == "construction" && r["frame"] == name)
            .unwrap();
        assert_eq!(json!(reproduce::hash(&d)), row["published_sha256"]);
    }
}
#[test]
fn seven_solid_finishing_records_match() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    for name in reproduce::FRAMES {
        let f = reproduce::load(&root.join(format!("data/frames/{name}.json"))).unwrap();
        let result = reproduce::solid_record(root, &f);
        if name == "pinwheel_cage" {
            assert!(result.unwrap_err().contains("not ported"));
            continue;
        }
        let d = result.unwrap();
        let expected = reproduce::load(&root.join(format!("reference/solid_{name}.json"))).unwrap();
        assert_eq!(d, expected, "{name}");
        assert_eq!(
            verifier::verify(&self_locking_frames::record::adapt(&d).unwrap(), true, true)["ok"],
            true
        );
    }
}
#[test]
fn paper_table_matches() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    assert_eq!(
        json!(reproduce::table(root).unwrap()),
        reproduce::load(&root.join("reference/paper_table.json")).unwrap()
    );
}
#[test]
fn singleton_bridge_and_axis_permutation() {
    valid(vec![simple("alone", 2)], 0);
    valid(vec![simple("X", 0), simple("Y", 1)], 1);
    valid(vec![simple("Y", 1), simple("Z", 2)], 1);
}
#[test]
fn four_root_types() {
    let mut types = BTreeSet::new();
    for names in [
        ["B", "A", "C"],
        ["C", "A", "B"],
        ["B", "C", "A"],
        ["C", "B", "A"],
    ] {
        let d = valid((0..3).map(|n| simple(names[n], n)).collect(), 1);
        for p in d["parts"].as_array().unwrap() {
            if let Some(t) = p.get("type") {
                types.insert(t.as_str().unwrap().to_string());
            }
        }
    }
    assert_eq!(
        types,
        ["Z/X", "Z/Y", "Y/X", "Y/Z"]
            .map(str::to_string)
            .into_iter()
            .collect()
    );
}
#[test]
fn two_normal_cycle_and_repeated_supports() {
    let p = (0..2)
        .flat_map(|n| {
            (0..2).map(move |c| panel(&format!("{}{}", ["X", "Y"][n], c), n, c, [[0, 1]; 3]))
        })
        .collect();
    valid(p, 1);
    valid(
        vec![
            simple("X0", 0),
            simple("X1", 0),
            simple("Y0", 1),
            simple("Y1", 1),
        ],
        1,
    );
    valid(
        vec![
            simple("X", 0),
            simple("Y", 1),
            simple("Z", 2),
            simple("Xcopy", 0),
        ],
        1,
    );
}
#[test]
fn two_blocks_share_one_panel() {
    valid(
        vec![
            simple("X", 0),
            simple("Y", 1),
            panel("Z", 2, 0, [[0, 11], [0, 11], [0, 1]]),
            panel("A", 0, 10, [[0, 1], [10, 11], [0, 1]]),
            panel("B", 1, 10, [[10, 11], [0, 1], [0, 1]]),
        ],
        2,
    );
}
#[test]
fn ordinary_bridge_menus() {
    for n in [0, 1] {
        let mut iv = [[10, 11]; 3];
        iv[2] = [0, 1];
        let d = valid(
            vec![
                simple("X", 0),
                simple("Y", 1),
                panel("Z", 2, 0, [[0, 11], [0, 11], [0, 1]]),
                panel("P", n, 10, iv),
            ],
            2,
        );
        assert!(d["parts"]
            .as_array()
            .unwrap()
            .iter()
            .any(|p| p["type"] == if n == 0 { "XZ" } else { "YZ" }));
    }
    valid(
        vec![
            panel("X", 0, 0, [[0, 1], [0, 1], [0, 4]]),
            simple("Y", 1),
            panel("Z", 2, 3, [[0, 1]; 3]),
        ],
        2,
    );
}
#[test]
fn ear_order_has_earlier_and_later_neighbours() {
    let es: Vec<_> = [("a", "b"), ("b", "c"), ("c", "d"), ("d", "a"), ("a", "c")]
        .into_iter()
        .map(|(a, b)| (a.into(), b.into()))
        .collect();
    let o = ordering::st_order(&es, "a", "b").unwrap();
    assert_eq!(o.first().unwrap(), "a");
    assert_eq!(o.last().unwrap(), "b");
    let g = graph::adjacency(o.clone(), &es);
    for (i, v) in o.iter().enumerate().skip(1).take(o.len() - 2) {
        assert!(g[v]
            .iter()
            .any(|u| o.iter().position(|x| x == u).unwrap() < i));
        assert!(g[v]
            .iter()
            .any(|u| o.iter().position(|x| x == u).unwrap() > i));
    }
}
fn gates(word: &str) -> Vec<Value> {
    word.chars().enumerate().map(|(i,c)|{let z=(i*10) as i64;json!({"label":c.to_string(),"box":[[0,1],[z-1,z+1]],"point":[0,z],"side":"-0","strip":true})}).collect()
}
#[test]
fn nested_routes_are_disjoint_and_alternating_words_fail() {
    assert!(routing::route(&gates("ABAB"), None)
        .unwrap_err_text()
        .contains("alternates"));
    let r = routing::route(&gates("ABBA"), None).unwrap();
    assert!(r.clearance > q(0));
    for a in &r.rectangles["A"] {
        for b in &r.rectangles["B"] {
            assert!((0..2).any(|i| a[i][1] < b[i][0] || b[i][1] < a[i][0]));
        }
    }
}
trait ErrorText {
    fn unwrap_err_text(self) -> String;
}
impl ErrorText for Result<routing::Route, String> {
    fn unwrap_err_text(self) -> String {
        match self {
            Err(e) => e,
            Ok(_) => panic!("expected invalid gate word"),
        }
    }
}
