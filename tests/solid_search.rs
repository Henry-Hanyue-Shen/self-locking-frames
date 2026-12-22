use self_locking_frames::{
    catalogue_geometry as cg, exact::*, graph, record, reproduce, search, solid, verifier,
};
use serde_json::{json, Value};
use std::path::Path;
fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}
fn frame(name: &str) -> Value {
    reproduce::load(&root().join(format!("data/frames/{name}.json"))).unwrap()
}
#[test]
fn eight_searches_are_deterministic_and_accepted() {
    for name in reproduce::FRAMES {
        let f = frame(name);
        let k = reproduce::catalogue_k(&f);
        let a = search::run(&f, k, search::DEFAULT_NODE_BUDGET).unwrap();
        let b = search::run(&f, k, search::DEFAULT_NODE_BUDGET).unwrap();
        assert_eq!(a.statistics, b.statistics, "{name}");
        assert_eq!(a.design, b.design, "{name}");
        assert_eq!(
            a.statistics["status"], "accepted",
            "{name}: {}",
            a.statistics
        );
        assert!(a.statistics["nodes"].as_u64().unwrap() <= search::DEFAULT_NODE_BUDGET);
        let d = a.design.unwrap();
        let native = record::adapt(&d).unwrap();
        let r = verifier::verify(&native, true, true);
        assert_eq!(r["ok"], true, "{name}: {r}");
        assert_eq!(r["key_count"], graph::describe(&f).unwrap()["block_count"]);
        assert_eq!(
            parse(&native["h"]).unwrap() * q(2),
            cg::minimum_gap(&graph::panels(&f).unwrap())
                / q(if name == "bowtie" { 16 } else { 12 })
        );
    }
}
#[test]
fn saved_assignment_comparisons_are_explicit() {
    for name in reproduce::FRAMES {
        let f = frame(name);
        let a = reproduce::search_record(
            root(),
            &f,
            reproduce::catalogue_k(&f),
            search::DEFAULT_NODE_BUDGET,
        )
        .unwrap();
        assert_eq!(
            a.statistics["saved_assignment_equal"],
            name != "staircase",
            "{name}"
        );
        let d = a.design.unwrap();
        let saved =
            reproduce::load(&root().join(format!("data/designs/solid/{name}.json"))).unwrap();
        assert_eq!(d["release_tree"], saved["release_tree"], "{name}");
        if name == "staircase" {
            assert!(a.statistics["assignment_difference"]
                .as_str()
                .unwrap()
                .contains("pins[0].name"));
        }
    }
}
#[test]
fn budgets_count_nodes_and_never_return_a_partial_design() {
    for budget in [1, 2, 20, 100] {
        let a = search::run(&frame("cab1_10"), 3, budget).unwrap();
        let b = search::run(&frame("cab1_10"), 3, budget).unwrap();
        assert!(a.design.is_none());
        assert_eq!(a.statistics["status"], "budget");
        assert_eq!(a.statistics["nodes"], budget);
        assert_eq!(a.statistics, b.statistics);
    }
    assert!(search::run(&frame("closedbox"), 0, 10).is_err());
    assert!(search::run(&frame("closedbox"), 3, 0).is_err());
}
#[test]
fn catalogue_gadgets_have_their_exact_direction_masks() {
    let epsilon = q(1);
    let origin = zeros();
    let test = |a: &str, b: &str, mask: u8| {
        let a = cg::placed_gadget(a, [0, 1, 2], [1, 1, 1], &origin, &epsilon);
        let b = cg::placed_gadget(b, [0, 1, 2], [1, 1, 1], &origin, &epsilon);
        let distance = frac(1, 10000);
        let mut found = 0;
        for d in 0..6 {
            if verifier::segment_collision(
                &a,
                &b,
                d / 2,
                if d % 2 == 0 { 1 } else { -1 },
                Some(&distance),
                &zeros(),
            )
            .is_none()
            {
                found |= 1 << d
            }
        }
        assert_eq!(found, mask);
    };
    test("tenon", "mortise", 1 << 2);
    test("tenon", "notchNormal", (1 << 2) | 1);
    test("tenon", "notchNormalNeg", (1 << 2) | 2);
    test("tenon", "notchAxial", (1 << 2) | (1 << 4));
    test("tenon", "notchAxialNeg", (1 << 2) | (1 << 5));
    test("lapA", "lapB", 1 << 4);
    test("fingerA", "fingerB", 2 | (1 << 2));
    test("tuskPin", "tuskTenon", 1);
    test("tuskPin", "tuskMortise", 63 ^ (1 << 2));
}
#[test]
fn cyclic_ports_follow_coordinates_axes_and_labels() {
    let f = frame("pinwheel_cage");
    let text = std::fs::read_to_string(root().join("reference/solid_inputs.jsonl")).unwrap();
    let seed: Value = text
        .lines()
        .map(|s| serde_json::from_str::<Value>(s).unwrap())
        .find(|d| d["frame"] == "pinwheel_cage")
        .unwrap();
    for axes in [[0, 1, 2], [2, 0, 1], [1, 0, 2]] {
        let offsets = [frac(17, 3), q(-5), frac(2, 7)];
        let mut p = graph::panels(&f).unwrap();
        for (i, v) in p.iter_mut().enumerate() {
            let old = v.clone();
            v.id = format!("panel{i}");
            v.normal = axes.iter().position(|&a| a == old.normal).unwrap();
            v.bounds = std::array::from_fn(|a| {
                [
                    &old.bounds[axes[a]][0] + &offsets[a],
                    &old.bounds[axes[a]][1] + &offsets[a],
                ]
            });
            v.support = v.bounds[v.normal][0].clone();
        }
        let f = json!({"name":"pinwheel_cage","panels":p.iter().map(graph::panel_json).collect::<Vec<_>>()});
        let mut source = seed.clone();
        source["input_panels"] = cg::panel_records(&p);
        let d = solid::finish(&f, &source).unwrap();
        let r = verifier::verify(&record::adapt(&d).unwrap(), true, true);
        assert_eq!(r["ok"], true, "{r}");
    }
}
#[test]
fn cyclic_ports_reject_a_missing_overhang() {
    let f = frame("pinwheel_cage");
    let mut p = graph::panels(&f).unwrap();
    let axis = 1;
    let inner = p
        .iter()
        .filter(|p| p.normal == axis)
        .map(|p| p.support.clone())
        .min()
        .unwrap();
    let v = p.iter_mut().find(|p| p.normal == 0).unwrap();
    v.bounds[axis][0] = inner;
    let f = json!({"panels":p.iter().map(graph::panel_json).collect::<Vec<_>>()});
    let seed = json!({"validations":{"local_masks":{"epsilon":"1/15"}}});
    assert!(self_locking_frames::exterior::build(&f, &seed).is_err());
}

#[test]
fn search_constructs_an_unnamed_two_panel_frame() {
    let f = json!({"panels":[{"id":"A","normal":0,"support":0,"bounds":[[0,0],[0,1],[0,1]]},{"id":"B","normal":1,"support":0,"bounds":[[0,1],[0,0],[0,1]]}]});
    let result = search::run(&f, 3, 20000).unwrap();
    assert_eq!(result.statistics["status"], "accepted");
    let d = result.design.unwrap();
    assert_eq!(d["frame"], "frame");
    assert_eq!(
        verifier::verify(&record::adapt(&d).unwrap(), true, true)["ok"],
        true
    );
}
