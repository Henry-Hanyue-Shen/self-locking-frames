//! Exact finishing of saved solid-panel joint assignments.
use crate::{exact::*, graph, record, verifier};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::One;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

pub fn grid_profile(positive: &[Rect], negative: &[Rect]) -> (Vec<Rect>, usize) {
    if positive.is_empty() {
        return (vec![], 0);
    }
    let grid: Vec<Vec<_>> = (0..2)
        .map(|k| {
            positive
                .iter()
                .chain(negative)
                .flat_map(|r| r[k].clone())
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect()
        })
        .collect();
    let mut kept = BTreeMap::new();
    for (i, x) in grid[0].windows(2).enumerate() {
        for (j, y) in grid[1].windows(2).enumerate() {
            let covers = |r: &&Rect| {
                r[0][0] <= x[0] && x[1] <= r[0][1] && r[1][0] <= y[0] && y[1] <= r[1][1]
            };
            if positive.iter().any(|r| covers(&r)) && !negative.iter().any(|r| covers(&r)) {
                kept.insert(
                    (i as i64, j as i64),
                    [[x[0].clone(), x[1].clone()], [y[0].clone(), y[1].clone()]],
                );
            }
        }
    }
    let mut remaining: BTreeSet<_> = kept.keys().copied().collect();
    let mut components = 0;
    while let Some(start) = remaining.pop_first() {
        components += 1;
        let mut todo = vec![start];
        while let Some((i, j)) = todo.pop() {
            for p in [(i - 1, j), (i + 1, j), (i, j - 1), (i, j + 1)] {
                if remaining.remove(&p) {
                    todo.push(p)
                }
            }
        }
    }
    (kept.into_values().collect(), components)
}
pub fn merge_rectangles(mut rects: Vec<Rect>) -> Vec<Rect> {
    for axis in [0, 1] {
        // Preserve first appearance of groups, as in the reference grid sweep.
        let mut groups: Vec<(Interval, Vec<Interval>)> = Vec::new();
        for r in rects {
            let fixed = &r[1 - axis];
            if let Some((_, spans)) = groups.iter_mut().find(|(f, _)| f == fixed) {
                spans.push(r[axis].clone())
            } else {
                groups.push((fixed.clone(), vec![r[axis].clone()]));
            }
        }
        rects = Vec::new();
        for (fixed, spans) in groups {
            for span in verifier::merge_intervals(spans) {
                rects.push(if axis == 0 {
                    [span, fixed.clone()]
                } else {
                    [fixed.clone(), span]
                });
            }
        }
    }
    rects
}
pub(crate) fn rational_solids(d: &Value) -> Result<BTreeMap<String, Vec<Box3>>, String> {
    let scale = parse(&d["integer_scale"])?;
    let mut out = BTreeMap::new();
    for (name, bs) in d["solids"].as_object().ok_or("missing solids")? {
        out.insert(
            name.clone(),
            arr(bs)?
                .iter()
                .map(|b| {
                    let b = box3(b, false)?;
                    Ok(std::array::from_fn(|i| {
                        [&b[i][0] / &scale, &b[i][1] / &scale]
                    }))
                })
                .collect::<Result<Vec<_>, String>>()?,
        );
    }
    Ok(out)
}
pub(crate) fn put_solids(
    d: &mut Value,
    solids: &BTreeMap<String, Vec<Box3>>,
) -> Result<(), String> {
    let epsilon = parse(&d["validations"]["local_masks"]["epsilon"])?;
    let mut merged = BTreeMap::new();
    for (name, boxes) in solids {
        let p = &d["profiles"][name];
        let n = axis(&p["normal"])?;
        let c = parse(&p["centre"])?;
        let (rs, count) = grid_profile(
            &boxes.iter().map(|b| projection(b, n)).collect::<Vec<_>>(),
            &[],
        );
        let rs = merge_rectangles(rs);
        merged.insert(
            name.clone(),
            rs.iter()
                .map(|r| extrude(r, n, &c, &(&epsilon / q(2))))
                .collect::<Vec<_>>(),
        );
        d["profiles"][name]["rectangles"] = json!(rs.iter().map(rect_json).collect::<Vec<_>>());
        d["profiles"][name]["interior_components"] = json!(count);
        d["profiles"][name]["common_thickness"] = js(&epsilon);
    }
    let mut scale = BigInt::one();
    for b in merged.values().flatten() {
        for v in b.iter().flatten() {
            scale = scale.lcm(v.denom());
        }
    }
    let scale_q = Q::from_integer(scale.clone());
    let mut integer = serde_json::Map::new();
    for (name, boxes) in merged {
        integer.insert(
            name,
            json!(boxes
                .iter()
                .map(|b| b
                    .iter()
                    .map(|iv| iv
                        .iter()
                        .map(|v| serde_json::from_str::<Value>(
                            &((v * &scale_q).to_integer().to_string())
                        )
                        .unwrap())
                        .collect::<Vec<_>>())
                    .collect::<Vec<_>>())
                .collect::<Vec<_>>()),
        );
    }
    d["integer_scale"] = serde_json::from_str(&scale.to_string()).unwrap();
    d["solids"] = Value::Object(integer);
    Ok(())
}
fn forward_fill(d: &mut Value) -> Result<(), String> {
    let mut solids = rational_solids(d)?;
    let epsilon = parse(&d["validations"]["local_masks"]["epsilon"])?;
    for pin in arr(&d["pins"])? {
        let name = label(&pin["name"])?;
        let ray = label(&pin["pull"])?;
        let axis = b"xyz"
            .iter()
            .position(|x| *x == ray.as_bytes()[1])
            .ok_or("invalid pull axis")?;
        let plus = ray.starts_with('+');
        let end_index = usize::from(plus);
        let mut relevant: Vec<Q> = solids
            .iter()
            .filter(|(n, _)| **n != name)
            .flat_map(|(_, bs)| bs.iter())
            .filter(|b| {
                solids[&name].iter().any(|a| {
                    (0..3).all(|k| k == axis || (a[k][0] <= b[k][1] && b[k][0] <= a[k][1]))
                })
            })
            .map(|b| b[axis][end_index].clone())
            .collect();
        relevant.extend(solids[&name].iter().map(|b| b[axis][end_index].clone()));
        let end = if plus {
            relevant.into_iter().max().unwrap() + &epsilon
        } else {
            relevant.into_iter().min().unwrap() - &epsilon
        };
        for b in solids.get_mut(&name).unwrap() {
            b[axis][end_index] = end.clone();
        }
    }
    put_solids(d, &solids)
}
fn required_solids(d: &Value) -> Result<BTreeMap<String, Vec<Box3>>, String> {
    let native = record::adapt(d)?;
    let p = graph::panels(&native["frame"])?;
    let es = graph::edges(&p);
    let map: BTreeMap<_, _> = p.iter().map(|p| (p.id.clone(), p)).collect();
    let epsilon = parse(&d["validations"]["local_masks"]["epsilon"])?;
    let mut out = BTreeMap::new();
    for v in &p {
        let strips: Vec<Rect> = es
            .iter()
            .filter(|(a, b)| *a == v.id || *b == v.id)
            .map(|(a, b)| {
                let s = projection(&overlap(&map[a].bounds, &map[b].bounds), v.normal);
                std::array::from_fn(|i| [&s[i][0] - &epsilon, &s[i][1] + &epsilon])
            })
            .collect();
        let (rs, _) = grid_profile(&[projection(&v.bounds, v.normal)], &strips);
        out.insert(
            v.id.clone(),
            rs.iter()
                .map(|r| extrude(r, v.normal, &v.support, &(&epsilon / q(2))))
                .collect(),
        );
    }
    Ok(out)
}
fn retain_required(d: &mut Value, trim: bool) -> Result<(), String> {
    let mut solids = rational_solids(d)?;
    let required = required_solids(d)?;
    let epsilon = parse(&d["validations"]["local_masks"]["epsilon"])?;
    for (name, boxes) in &required {
        solids.get_mut(name).unwrap().extend(boxes.iter().cloned());
    }
    if trim {
        for name in required.keys() {
            let p = &d["profiles"][name];
            let n = axis(&p["normal"])?;
            let c = parse(&p["centre"])?;
            let h = &epsilon / q(2);
            let band = [&c - &h, &c + &h];
            let cuts: Vec<_> = required
                .iter()
                .filter(|(other, _)| *other != name)
                .flat_map(|(_, bs)| bs.iter())
                .filter(|b| b[n][0] < band[1] && band[0] < b[n][1])
                .map(|b| projection(b, n))
                .collect();
            let (rs, _) = grid_profile(
                &solids[name]
                    .iter()
                    .map(|b| projection(b, n))
                    .collect::<Vec<_>>(),
                &cuts,
            );
            solids.insert(
                name.clone(),
                merge_rectangles(rs)
                    .iter()
                    .map(|r| extrude(r, n, &c, &h))
                    .collect(),
            );
        }
    }
    put_solids(d, &solids)
}
fn clear_foreign_contacts(d: &mut Value) -> Result<(), String> {
    let mut solids = rational_solids(d)?;
    let epsilon = parse(&d["validations"]["local_masks"]["epsilon"])?;
    let clearance = &epsilon / q(160);
    let mut edits = Vec::new();
    for pin in arr(&d["pins"])? {
        let key = label(&pin["name"])?;
        for name in arr(&d["part_order"])? {
            let name = label(name)?;
            if name == key
                || pin["tenon"] == name
                || pin["mortise"] == name
                || arr(&d["keys"])?.contains(&json!(name))
            {
                continue;
            }
            if !solids[&key]
                .iter()
                .any(|a| solids[&name].iter().any(|b| touch(a, b)))
            {
                continue;
            }
            let p = &d["profiles"][&name];
            let n = axis(&p["normal"])?;
            let c = parse(&p["centre"])?;
            let h = &epsilon / q(2);
            let band = [&c - &h, &c + &h];
            let cuts: Vec<Rect> = solids[&key]
                .iter()
                .filter(|b| b[n][0] <= band[1] && band[0] <= b[n][1])
                .map(|b| {
                    let r = projection(b, n);
                    std::array::from_fn(|k| [&r[k][0] - &clearance, &r[k][1] + &clearance])
                })
                .collect();
            let (rs, _) = grid_profile(
                &solids[&name]
                    .iter()
                    .map(|b| projection(b, n))
                    .collect::<Vec<_>>(),
                &cuts,
            );
            solids.insert(
                name.clone(),
                merge_rectangles(rs)
                    .iter()
                    .map(|r| extrude(r, n, &c, &h))
                    .collect(),
            );
            edits.push(json!({"key":key,"panel":name,"clearance":js(&clearance)}));
        }
    }
    d["foreign_key_clearance"] = json!(edits);
    put_solids(d, &solids)
}
fn labels(v: &Value) -> Result<Vec<String>, String> {
    arr(v)?.iter().map(label).collect()
}
pub(crate) fn refresh_steps(d: &mut Value, order: &[String]) -> Result<(), String> {
    let solids = rational_solids(d)?;
    let mut steps = Vec::new();
    fn step(
        moving: &[String],
        fixed: &[String],
        ray: &str,
        kind: &str,
        parent: Option<usize>,
        solids: &BTreeMap<String, Vec<Box3>>,
        steps: &mut Vec<Value>,
    ) -> Result<(), String> {
        let axis = b"xyz"
            .iter()
            .position(|x| *x == ray.as_bytes()[1])
            .ok_or("invalid ray")?;
        let sign = if ray.starts_with('+') { 1 } else { -1 };
        let mut failures = Vec::new();
        let mut pairs = 0;
        for a in moving {
            for b in fixed {
                pairs += solids[a].len() * solids[b].len();
                if verifier::segment_collision(&solids[a], &solids[b], axis, sign, None, &zeros())
                    .is_some()
                {
                    failures.push([a.clone(), b.clone()]);
                }
            }
        }
        let mut present: Vec<_> = moving.iter().chain(fixed).cloned().collect();
        present.sort();
        steps.push(json!({"kind":kind,"parent":parent,"present":present,"moving":moving,"stationary":fixed,"dir":ray,"passed":failures.is_empty(),"box_pairs_checked":pairs,"failure":if failures.is_empty(){Value::Null}else{json!(failures)}}));
        Ok(())
    }
    let mut remaining = order.to_vec();
    for pin in arr(&d["pins"])? {
        let name = label(&pin["name"])?;
        step(
            &[name.clone()],
            &remaining
                .iter()
                .filter(|q| **q != name)
                .cloned()
                .collect::<Vec<_>>(),
            &label(&pin["pull"])?,
            "key",
            None,
            &solids,
            &mut steps,
        )?;
        remaining.retain(|q| *q != name);
    }
    fn walk(
        node: &Value,
        parent: Option<usize>,
        solids: &BTreeMap<String, Vec<Box3>>,
        steps: &mut Vec<Value>,
    ) -> Result<(), String> {
        if node.get("leaf").is_some() {
            return Ok(());
        }
        let index = steps.len();
        step(
            &labels(&node["moving"])?,
            &labels(&node["stationary"])?,
            &label(&node["dir"])?,
            "split",
            parent,
            solids,
            steps,
        )?;
        walk(&node["left"], Some(index), solids, steps)?;
        walk(&node["right"], Some(index), solids, steps)
    }
    walk(&d["release_tree"], None, &solids, &mut steps)?;
    d["validations"]["raysafe"] = json!({"passed":steps.iter().all(|s|s["passed"]==true),"steps":steps,"convention":"each child continues in its separated workspace"});
    Ok(())
}
pub fn finish(frame: &Value, source: &Value) -> Result<Value, String> {
    let name = label(&source["frame"])?;
    let native = record::adapt(source)?;
    let input = graph::panels(frame)?
        .iter()
        .map(graph::panel_json)
        .collect::<Vec<_>>();
    if input != arr(&native["frame"]["panels"])?.clone() {
        return Err("input frame differs from the saved joint assignment".into());
    }
    let mut d = if name == "pinwheel_cage" {
        crate::exterior::build(frame, source)?
    } else {
        source.clone()
    };
    let order = labels(&d["part_order"])?;
    forward_fill(&mut d)?;
    if name == "bowtie" || name == "twostep_sidewall" {
        retain_required(&mut d, name == "twostep_sidewall")?
    }
    clear_foreign_contacts(&mut d)?;
    refresh_steps(&mut d, &order)?;
    let report = verifier::verify(&record::adapt(&d)?, true, true);
    if report["ok"] != true {
        return Err(format!("solid finishing failed: {}", report["errors"]));
    }
    let panels = graph::panels(&native["frame"])?;
    let mut gaps = Vec::new();
    for k in 0..3 {
        let coords: Vec<_> = panels
            .iter()
            .flat_map(|p| p.bounds[k].clone())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        gaps.extend(coords.windows(2).map(|w| &w[1] - &w[0]));
    }
    let delta = gaps.into_iter().min().unwrap_or(q(1));
    let epsilon = parse(&d["validations"]["local_masks"]["epsilon"])?;
    let masks:Vec<_>=arr(&report["pair_freedoms"])?.iter().map(|r|{let actual:u64=r["free_from_first"].as_array().unwrap().iter().map(|v|{let ray=v.as_str().unwrap();let a=b"xyz".iter().position(|x|*x==ray.as_bytes()[1]).unwrap();1u64<<(a*2+usize::from(ray.starts_with('-')))}).sum();json!({"pair":r["pair"],"actual":actual,"free_from_first":r["free_from_first"],"overlap":null})}).collect();
    let mut result = json!({});
    for k in [
        "frame",
        "input_panels",
        "keys",
        "pins",
        "integer_scale",
        "solids",
        "profiles",
        "release_tree",
    ] {
        result[k] = d[k].clone();
    }
    result["panels"] = source["input_panels"].clone();
    for p in result["profiles"].as_object_mut().unwrap().values_mut() {
        p.as_object_mut().unwrap().retain(|k, _| {
            [
                "normal",
                "centre",
                "rectangles",
                "interior_components",
                "common_thickness",
            ]
            .contains(&k.as_str())
        });
    }
    let fields = json!({"schema":"solid-panel-gallery-current-v1","ok":true,"mode":"extractable","key_count":report["key_count"],"b_G":report["block_count"],"reaches_b_G":true,"delta":js(&delta),"thickness":js(&epsilon),"thickness_ratio":js(&(&epsilon/&delta)),"source_provenance":{"file":"results/solid_inputs.jsonl","line":source["source_line"],"sha256":source["source_sha256"],"input_panels_unchanged":true,"old_envelope":source["envelope"]},"validations":{"abstract_lock":{"passed":true,"locked_except_keys":true},"local_masks":{"passed":true,"epsilon":js(&epsilon),"all_pair_masks":masks},"current_checks":report["checks"]},"repair":{"method":{"construction":"fill forward key fibres, clear foreign contacts, restore required material where needed"},"foreign_key_clearance":d["foreign_key_clearance"],"required_material_restored":name=="bowtie"||name=="twostep_sidewall","stock_extensions_trimmed":name=="twostep_sidewall"},"convention":"solid panels with full-width forward key shafts and exact current-rule checks"});
    for (k, v) in fields.as_object().unwrap() {
        result[k] = v.clone();
    }
    if let Some(method) = d.get("repair_method") {
        result["repair"]["method"] = method.clone();
    }
    refresh_steps(&mut result, &order)?;
    Ok(result)
}
