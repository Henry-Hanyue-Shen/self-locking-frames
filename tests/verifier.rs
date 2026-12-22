use self_locking_frames::{construction, exact::*, graph, record, reproduce, verifier};
use serde_json::{json, Value};
use std::path::Path;
fn panel(id: &str, n: usize) -> Value {
    json!({"id":id,"normal":n,"support":0,"bounds":(0..3).map(|i|if i==n{vec![0,0]}else{vec![0,1]}).collect::<Vec<_>>()})
}
fn bridge() -> Value {
    construction::construct(&json!({"panels":[panel("X",0),panel("Y",1)]})).unwrap()
}
fn singleton() -> Value {
    construction::construct(&json!({"panels":[panel("A",2)]})).unwrap()
}
fn reject(d: &Value, check: &str, retention: bool) -> Value {
    let r = verifier::verify(d, true, retention);
    assert_eq!(r["checks"][check], false, "{r}");
    assert_eq!(r["ok"], false);
    assert!(r["violations"]
        .as_array()
        .unwrap()
        .iter()
        .any(|v| v["check"] == check));
    r
}
#[test]
fn all_sixteen_python_reports() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let manifest = reproduce::load(&root.join("reference/manifest.json")).unwrap();
    assert_eq!(manifest.as_array().unwrap().len(), 16);
    for m in manifest.as_array().unwrap() {
        let family = m["family"].as_str().unwrap();
        let name = m["frame"].as_str().unwrap();
        let d = reproduce::load(&root.join(format!("data/designs/{family}/{name}.json"))).unwrap();
        let expected =
            reproduce::load(&root.join(format!("reference/{family}_{name}_report.json"))).unwrap();
        let report = verifier::verify(
            &record::adapt(&d).unwrap(),
            true,
            m["require_containment"].as_bool().unwrap(),
        );
        assert_eq!(report, expected, "{family} {name}");
        assert_eq!(report["ok"], true);
    }
}
#[test]
fn schema_rejects_inexact_and_malformed_coordinates() {
    for bad in [
        json!(0.1),
        json!(true),
        json!("1/0"),
        json!("invalid"),
        json!(0),
    ] {
        let mut d = bridge();
        d["h"] = bad;
        reject(&d, "schema", false);
    }
    let mut d = bridge();
    d["parts"][0]["boxes"][0][0] = json!([1, 1]);
    reject(&d, "schema", false);
}
#[test]
fn input_frame_rejects_disconnection_and_crossings() {
    let mut d = bridge();
    d["frame"]["panels"][1]["bounds"][0] = json!([2, 3]);
    reject(&d, "input_frame", false);
    let mut d = bridge();
    d["frame"]["panels"][0]["bounds"][1] = json!([-1, 1]);
    d["frame"]["panels"][1]["bounds"][0] = json!([-1, 1]);
    reject(&d, "input_frame", false);
}
#[test]
fn partial_thickness_and_point_join_fail() {
    let mut d = bridge();
    let h = parse(&d["h"]).unwrap();
    for b in d["parts"][0]["boxes"].as_array_mut().unwrap() {
        b[0][1] = js(&(parse(&b[0][1]).unwrap() - &h / q(2)));
    }
    reject(&d, "flat_plates", false);
    let mut d = singleton();
    let h = parse(&d["h"]).unwrap();
    d["parts"][0]["boxes"].as_array_mut().unwrap().push(json!([
        [1, 2],
        [1, 2],
        [js(&(-&h)), js(&h)]
    ]));
    reject(&d, "flat_plates", true);
}
#[test]
fn normal_subdivision_preserves_plate() {
    let mut d = bridge();
    let mut boxes = Vec::new();
    for b in d["parts"][0]["boxes"].as_array().unwrap() {
        let mut a = b.clone();
        let mut b = b.clone();
        a[0][1] = json!(0);
        b[0][0] = json!(0);
        boxes.extend([a, b]);
    }
    d["parts"][0]["boxes"] = json!(boxes);
    assert_eq!(verifier::verify(&d, true, false)["ok"], true);
}
#[test]
fn intersecting_interiors_fail() {
    let mut d = bridge();
    let b = d["parts"][0]["boxes"][0].clone();
    d["parts"][1]["boxes"].as_array_mut().unwrap().push(b);
    reject(&d, "disjoint_interiors", false);
}
#[test]
fn missing_original_contact_fails() {
    let mut d = bridge();
    let h = parse(&d["h"]).unwrap();
    d["parts"][0]["boxes"] = json!([[[js(&(-&h)), js(&h)], [100, 101], [100, 101]]]);
    reject(&d, "graph_contacts", false);
}
#[test]
fn simple_face_contact_is_not_a_real_joint() {
    let mut d = bridge();
    let h = parse(&d["h"]).unwrap();
    d["parts"][0]["boxes"] = json!([[[js(&(-&h)), js(&h)], [0, 1], [0, 1]]]);
    d["parts"][1]["boxes"] = json!([[[js(&h), 1], [js(&(-&h)), js(&h)], [0, 1]]]);
    let r = reject(&d, "real_joints", false);
    assert_eq!(r["checks"]["graph_contacts"], true);
}
#[test]
fn invalid_wedge_host_fails() {
    let mut d = bridge();
    d["parts"][2]["host"] = json!(["X", "X"]);
    reject(&d, "wedges", false);
}
#[test]
fn undesignated_auxiliary_part_fails() {
    let mut d = bridge();
    d["keys"] = json!([]);
    reject(&d, "wedges", false);
}
#[test]
fn removing_key_exposes_a_locally_free_cut() {
    let mut d = bridge();
    d["parts"].as_array_mut().unwrap().pop();
    d["keys"] = json!([]);
    d["schedule"] = d["schedule"]["children"][1].clone();
    reject(&d, "local_lock", false);
}
#[test]
fn key_requires_exactly_one_free_ray() {
    let mut d = bridge();
    for b in d["parts"][2]["boxes"].as_array_mut().unwrap() {
        for endpoint in b[0].as_array_mut().unwrap() {
            *endpoint = js(&(parse(endpoint).unwrap() + q(100)));
        }
    }
    reject(&d, "keys", false);
}
#[test]
fn recessed_key_front_fails_shape() {
    let mut d = bridge();
    let h = parse(&d["h"]).unwrap();
    let band = d["parts"][2]["boxes"][0][2].clone();
    d["parts"][2]["boxes"].as_array_mut().unwrap().push(json!([
        [js(&(q(2) * &h)), js(&(q(3) * &h))],
        [js(&(q(3) * &h)), js(&(q(5) * &h))],
        band
    ]));
    let r = reject(&d, "key_shape", false);
    assert_eq!(r["checks"]["keys"], true);
}
#[test]
fn closed_front_includes_zero_area_boundary() {
    let mut d = bridge();
    let h = parse(&d["h"]).unwrap();
    let top = parse(&d["parts"][2]["boxes"][0][2][1]).unwrap();
    d["parts"][1]["boxes"].as_array_mut().unwrap().push(json!([
        [10, 11],
        [js(&(-&h)), js(&h)],
        [js(&top), js(&(&top + q(1)))]
    ]));
    let r = reject(&d, "key_front", false);
    assert_eq!(r["checks"]["keys"], true);
}
#[test]
fn wrong_path_and_missing_tail_fail() {
    let mut d = bridge();
    d["schedule"]["path"][0]["sign"] = json!(-1);
    let r = reject(&d, "full_disassembly", false);
    assert!(r["violations"]
        .as_array()
        .unwrap()
        .iter()
        .any(|v| v["check"] == "full_disassembly" && v.get("open_collision_interval").is_some()));
    let mut d = bridge();
    d["schedule"]["path"][0]["distance"] = json!(1);
    reject(&d, "full_disassembly", false);
}
#[test]
fn duplicate_schedule_leaves_fail() {
    let mut d = bridge();
    d["schedule"]["children"][1] = d["schedule"]["children"][0].clone();
    reject(&d, "full_disassembly", false);
}
#[test]
fn extra_key_fails_optimality() {
    let mut d = bridge();
    d["keys"].as_array_mut().unwrap().push(json!("X"));
    reject(&d, "optimal_count", false);
}
#[test]
fn complement_motion_is_valid() {
    let mut d = bridge();
    d["schedule"]["moving"] = json!(["X", "Y"]);
    d["schedule"]["children"].as_array_mut().unwrap().reverse();
    d["schedule"]["path"][0]["sign"] = json!(-1);
    assert_eq!(verifier::verify(&d, true, false)["ok"], true);
}
#[test]
fn a_hole_fails_retention_with_exact_area() {
    let mut d = singleton();
    let h = parse(&d["h"]).unwrap();
    let rs = [
        [[q(0), frac(1, 3)], [q(0), q(1)]],
        [[frac(2, 3), q(1)], [q(0), q(1)]],
        [[frac(1, 3), frac(2, 3)], [q(0), frac(1, 3)]],
        [[frac(1, 3), frac(2, 3)], [frac(2, 3), q(1)]],
    ];
    d["parts"][0]["boxes"] = json!(rs
        .iter()
        .map(|r| box_json(&extrude(r, 2, &q(0), &h)))
        .collect::<Vec<_>>());
    let r = reject(&d, "containment", true);
    assert_eq!(r["containment"]["A"]["coverage_fraction"], "8/9");
    assert_eq!(
        r["containment"]["A"]["uncovered_point"],
        json!(["1/2", "1/2", "0"])
    );
    assert_eq!(verifier::verify(&d, true, false)["ok"], true);
}
#[test]
fn retention_tests_open_strips_and_closed_boundaries() {
    let r = [[q(0), q(1)], [q(0), q(1)]];
    let strip = [[-frac(1, 4), frac(1, 4)], [-frac(1, 4), frac(5, 4)]];
    let full = [[frac(1, 4), q(1)], [q(0), q(1)]];
    let (required, covered, w) = verifier::profile_coverage(&r, &[full], &[strip.clone()]);
    assert_eq!((required, covered, w), (frac(3, 4), frac(3, 4), None));
    let gap = parse_str("1/1000000000000000000000000000000").unwrap();
    let narrow = [[frac(1, 4) + &gap, q(1)], [q(0), q(1)]];
    let (required, covered, w) = verifier::profile_coverage(&r, &[narrow], &[strip]);
    assert_eq!(required - covered, gap);
    assert_eq!(w.unwrap(), [frac(1, 4), q(0)]);
}
#[test]
fn retention_detects_a_missing_boundary_when_area_is_zero() {
    let r = [[q(0), q(1)], [q(0), q(1)]];
    let strip = [[q(0), q(1)], [-q(1), q(2)]];
    let (required, covered, w) = verifier::profile_coverage(&r, &[], &[strip]);
    assert_eq!(required, q(0));
    assert_eq!(covered, q(0));
    assert_eq!(w, Some([q(0), q(0)]));
}
#[test]
fn translation_intervals_include_midsegment_and_unbounded_tail() {
    let a = box3(&json!([[0, 1], [0, 1], [0, 1]]), false).unwrap();
    let b = box3(&json!([[2, 3], [0, 1], [0, 1]]), false).unwrap();
    assert!(
        verifier::segment_collision(&[a.clone()], &[b.clone()], 0, 1, Some(&q(4)), &zeros())
            .is_some()
    );
    assert!(verifier::segment_collision(&[a.clone()], &[b], 0, 1, Some(&q(1)), &zeros()).is_none());
    let far = parse_str("1000000000000000000000000000000").unwrap();
    let b = [[far.clone(), &far + q(1)], [q(0), q(1)], [q(0), q(1)]];
    assert!(verifier::segment_collision(&[a.clone()], &[b], 0, 1, None, &zeros()).is_some());
    let b = [[q(2), q(3)], [q(1), q(2)], [q(0), q(1)]];
    assert!(verifier::segment_collision(&[a], &[b], 0, 1, None, &zeros()).is_none());
}
#[test]
fn solid_adapter_rejects_inconsistent_key_steps() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut d = reproduce::load(&root.join("data/designs/solid/closedbox.json")).unwrap();
    d["validations"]["raysafe"]["steps"][0]["stationary"] = json!([]);
    assert!(record::adapt(&d).is_err());
}
#[test]
fn blocks_include_bridges_and_exclude_isolated_vertices() {
    let es = vec![
        ("a".into(), "b".into()),
        ("b".into(), "c".into()),
        ("c".into(), "a".into()),
        ("c".into(), "d".into()),
    ];
    let g = graph::adjacency(["a", "b", "c", "d", "e"].map(str::to_string), &es);
    assert_eq!(
        graph::blocks(&g),
        vec![
            vec!["a".to_string(), "b".into(), "c".into()],
            vec!["c".into(), "d".into()]
        ]
    );
}
#[test]
fn block_traversal_handles_a_long_path_without_recursion() {
    let n = 10000;
    let es: Vec<_> = (1..n)
        .map(|i| (format!("{i:05}"), format!("{:05}", i - 1)))
        .collect();
    let g = graph::adjacency((0..n).map(|i| format!("{i:05}")), &es);
    assert_eq!(graph::blocks(&g).len(), n - 1);
}
#[test]
fn solid_adapter_requires_integer_scale_and_coordinates() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let original = reproduce::load(&root.join("data/designs/solid/closedbox.json")).unwrap();
    let mut d = original.clone();
    d["integer_scale"] = json!("1440");
    assert!(record::adapt(&d).is_err());
    let mut d = original;
    d["solids"]["W0"][0][0][0] = json!("1/3");
    assert!(record::adapt(&d).is_err());
}
