//! Independent checks of complete box unions, closed fronts, and translation paths.
use crate::exact::*;
use crate::graph::{self, Graph, Panel};
use num_traits::Zero;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

pub const CHECKS: [&str; 13] = [
    "schema",
    "input_frame",
    "flat_plates",
    "containment",
    "disjoint_interiors",
    "graph_contacts",
    "real_joints",
    "wedges",
    "local_lock",
    "keys",
    "key_shape",
    "key_front",
    "full_disassembly",
];
pub fn ray_name(ray: usize) -> String {
    format!(
        "{}{}",
        if ray % 2 == 1 { '+' } else { '-' },
        ['x', 'y', 'z'][ray / 2]
    )
}
pub fn merge_intervals(mut intervals: Vec<Interval>) -> Vec<Interval> {
    intervals.sort();
    let mut out: Vec<Interval> = Vec::new();
    for iv in intervals {
        if let Some(last) = out.last_mut() {
            if iv[0] <= last[1] {
                last[1] = last[1].clone().max(iv[1].clone());
                continue;
            }
        }
        out.push(iv)
    }
    out
}
pub fn projected_cells(boxes: &[Box3], axis: usize) -> Vec<(Rect, Vec<Interval>)> {
    let axes: Vec<_> = (0..3).filter(|i| *i != axis).collect();
    let cuts: Vec<Vec<Q>> = axes
        .iter()
        .map(|&i| {
            boxes
                .iter()
                .flat_map(|b| b[i].clone())
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect()
        })
        .collect();
    let mut out = Vec::new();
    for x in cuts[0].windows(2) {
        let active: Vec<_> = boxes
            .iter()
            .filter(|b| b[axes[0]][0] <= x[0] && x[1] <= b[axes[0]][1])
            .collect();
        if active.is_empty() {
            continue;
        }
        for y in cuts[1].windows(2) {
            let ivs: Vec<_> = active
                .iter()
                .filter(|b| b[axes[1]][0] <= y[0] && y[1] <= b[axes[1]][1])
                .map(|b| b[axis].clone())
                .collect();
            if !ivs.is_empty() {
                out.push((
                    [[x[0].clone(), x[1].clone()], [y[0].clone(), y[1].clone()]],
                    merge_intervals(ivs),
                ))
            }
        }
    }
    out
}
pub fn profile_connected(rs: &[Rect]) -> bool {
    if rs.is_empty() {
        return false;
    }
    let mut seen = vec![false; rs.len()];
    seen[0] = true;
    let mut todo = vec![0];
    while let Some(i) = todo.pop() {
        for (j, b) in rs.iter().enumerate() {
            if seen[j] {
                continue;
            }
            let a = &rs[i];
            let widths: [Q; 2] = std::array::from_fn(|k| {
                a[k][1].clone().min(b[k][1].clone()) - a[k][0].clone().max(b[k][0].clone())
            });
            if widths.iter().all(|x| *x >= q(0)) && widths.iter().any(|x| *x > q(0)) {
                seen[j] = true;
                todo.push(j)
            }
        }
    }
    seen.iter().all(|x| *x)
}
fn coordinate_cells(cuts: BTreeSet<Q>) -> Vec<Interval> {
    let mut out = Vec::new();
    let mut prev = None;
    for x in cuts {
        if let Some(p) = prev {
            out.push([p, x.clone()])
        }
        out.push([x.clone(), x.clone()]);
        prev = Some(x)
    }
    out
}
pub fn profile_coverage(rect: &Rect, profile: &[Rect], strips: &[Rect]) -> (Q, Q, Option<[Q; 2]>) {
    let clipped: Vec<Rect> = profile
        .iter()
        .map(|b| {
            std::array::from_fn(|i| {
                [
                    b[i][0].clone().max(rect[i][0].clone()),
                    b[i][1].clone().min(rect[i][1].clone()),
                ]
            })
        })
        .filter(|b: &Rect| b.iter().all(|iv| iv[0] <= iv[1]))
        .collect();
    let mut xs = BTreeSet::from(rect[0].clone());
    for r in clipped.iter().chain(strips) {
        for x in &r[0] {
            if rect[0][0] < *x && *x < rect[0][1] {
                xs.insert(x.clone());
            }
        }
    }
    let mut required = q(0);
    let mut covered = q(0);
    let mut witness = None;
    for xi in coordinate_cells(xs) {
        let x = midpoint(&xi);
        let active: Vec<_> = clipped
            .iter()
            .filter(|b| b[0][0] <= x && x <= b[0][1])
            .map(|b| b[1].clone())
            .collect();
        let open: Vec<_> = strips
            .iter()
            .filter(|b| b[0][0] < x && x < b[0][1])
            .map(|b| b[1].clone())
            .collect();
        let mut ys = BTreeSet::from(rect[1].clone());
        for iv in active.iter().chain(&open) {
            for y in iv {
                if rect[1][0] < *y && *y < rect[1][1] {
                    ys.insert(y.clone());
                }
            }
        }
        for yi in coordinate_cells(ys) {
            let y = midpoint(&yi);
            if open.iter().any(|iv| iv[0] < y && y < iv[1]) {
                continue;
            }
            let area = (&xi[1] - &xi[0]) * (&yi[1] - &yi[0]);
            required += &area;
            if active.iter().any(|iv| iv[0] <= y && y <= iv[1]) {
                covered += area
            } else if witness.is_none() {
                witness = Some([x.clone(), y]);
            }
        }
    }
    (required, covered, witness)
}
pub fn collision_interval(
    a: &Box3,
    b: &Box3,
    axis: usize,
    sign: i64,
    offset: &[Q; 3],
) -> Option<Interval> {
    let a = shift(a, offset);
    if (0..3).any(|i| i != axis && (a[i][0] >= b[i][1] || b[i][0] >= a[i][1])) {
        return None;
    }
    Some(if sign == 1 {
        [&b[axis][0] - &a[axis][1], &b[axis][1] - &a[axis][0]]
    } else {
        [&a[axis][0] - &b[axis][1], &a[axis][1] - &b[axis][0]]
    })
}
pub fn segment_collision(
    moving: &[Box3],
    fixed: &[Box3],
    axis: usize,
    sign: i64,
    distance: Option<&Q>,
    offset: &[Q; 3],
) -> Option<Value> {
    // Reject separated projected bounds before considering individual boxes.
    let ab = shift(&bounds(moving), offset);
    let bb = bounds(fixed);
    if (0..3).any(|i| i != axis && (ab[i][0] >= bb[i][1] || bb[i][0] >= ab[i][1])) {
        return None;
    }
    for (ia, a) in moving.iter().enumerate() {
        for (ib, b) in fixed.iter().enumerate() {
            if let Some([lo, hi]) = collision_interval(a, b, axis, sign, offset) {
                let t = if distance.is_some_and(|d| d.is_zero()) {
                    if !(lo < q(0) && q(0) < hi) {
                        continue;
                    }
                    q(0)
                } else {
                    let left = lo.clone().max(q(0));
                    let right = distance.map_or_else(|| hi.clone(), |d| hi.clone().min(d.clone()));
                    if left >= right {
                        continue;
                    }
                    (&left + &right) / q(2)
                };
                let mut displacement = offset.clone();
                displacement[axis] += q(sign) * &t;
                return Some(
                    json!({"moving_box":ia,"fixed_box":ib,"t":t.to_string(),"open_collision_interval":[lo.to_string(),hi.to_string()],"displacement":displacement.iter().map(ToString::to_string).collect::<Vec<_>>(),"point":point(&overlap(&shift(a,&displacement),b))}),
                );
            }
        }
    }
    None
}
#[derive(Default)]
struct PairData {
    touch: Option<Value>,
    area: Option<Value>,
    penetration: Option<Value>,
    blocked: BTreeSet<usize>,
}
fn pair_data(aa: &[Box3], bb: &[Box3]) -> PairData {
    let mut data = PairData::default();
    if !touch(&bounds(aa), &bounds(bb)) {
        return data;
    }
    for (ia, a) in aa.iter().enumerate() {
        for (ib, b) in bb.iter().enumerate() {
            if !touch(a, b) {
                continue;
            }
            let o = overlap(a, b);
            let widths: [Q; 3] = std::array::from_fn(|i| &o[i][1] - &o[i][0]);
            let witness = json!({"boxes":[ia,ib],"point":point(&o)});
            if data.touch.is_none() {
                data.touch = Some(witness.clone())
            }
            if data.area.is_none() && widths.iter().filter(|x| **x > q(0)).count() >= 2 {
                data.area = Some(witness.clone())
            }
            if data.penetration.is_none() && widths.iter().all(|x| *x > q(0)) {
                data.penetration = Some(witness)
            }
            for axis in 0..3 {
                if (0..3).any(|i| i != axis && widths[i] <= q(0)) {
                    continue;
                }
                for sign in [-1, 1] {
                    let [lo, hi] = if sign == 1 {
                        [&b[axis][0] - &a[axis][1], &b[axis][1] - &a[axis][0]]
                    } else {
                        [&a[axis][0] - &b[axis][1], &a[axis][1] - &b[axis][0]]
                    };
                    if lo <= q(0) && q(0) < hi {
                        data.blocked.insert(axis * 2 + usize::from(sign == 1));
                    }
                }
            }
        }
    }
    data
}
#[derive(Clone)]
struct Part {
    id: String,
    normal: usize,
    support: Q,
    boxes: Vec<Box3>,
    host: Value,
}
struct Parsed {
    h: Q,
    frame: Vec<Panel>,
    parts: Vec<Part>,
    keys: BTreeSet<String>,
}
fn parse_design(d: &Value) -> Result<Parsed, String> {
    let h = parse(&d["h"])?;
    if h <= q(0) {
        return Err("h must be positive".into());
    }
    let frame = graph::panels(&d["frame"])?;
    let mut parts = Vec::new();
    let mut seen = BTreeSet::new();
    for p in arr(&d["parts"])? {
        let id = label(&p["id"])?;
        if !seen.insert(id.clone()) {
            return Err(format!("duplicate part id: {id}"));
        }
        let boxes = arr(&p["boxes"])?
            .iter()
            .map(|b| box3(b, false))
            .collect::<Result<Vec<_>, _>>()?;
        if boxes.is_empty() {
            return Err(format!("empty part: {id}"));
        }
        parts.push(Part {
            id,
            normal: axis(&p["normal"])?,
            support: parse(&p["support"])?,
            boxes,
            host: p["host"].clone(),
        })
    }
    let missing: Vec<_> = frame
        .iter()
        .filter(|p| !seen.contains(&p.id))
        .map(|p| p.id.clone())
        .collect();
    if !missing.is_empty() {
        return Err(format!("missing original panels: {missing:?}"));
    }
    let raw = arr(&d["keys"])?;
    let keys = raw.iter().map(label).collect::<Result<BTreeSet<_>, _>>()?;
    if keys.len() != raw.len() || !keys.is_subset(&seen) {
        return Err("keys must be distinct existing part ids".into());
    }
    Ok(Parsed {
        h,
        frame,
        parts,
        keys,
    })
}
fn error(report: &mut Value, check: &str, message: String, witness: Value) {
    report["checks"][check] = json!(false);
    report["errors"]
        .as_array_mut()
        .unwrap()
        .push(json!(message));
    let mut v = json!({"check":check,"message":message});
    if let Some(obj) = witness.as_object() {
        for (k, x) in obj {
            v[k] = x.clone()
        }
    }
    report["violations"].as_array_mut().unwrap().push(v);
}
fn names(g: &BTreeSet<String>) -> Vec<String> {
    g.iter().cloned().collect()
}

pub fn verify(design: &Value, require_optimal: bool, require_containment: bool) -> Value {
    let mut report = json!({"ok":false,"errors":[],"violations":[],"checks":{},"arithmetic":"exact rational","key_rays":{},"pair_freedoms":[],"schedule_splits":0,"require_containment":require_containment,"containment":{}});
    for check in CHECKS {
        report["checks"][check] = json!(true)
    }
    if !require_containment {
        report["checks"]["containment"] = Value::Null
    }
    if require_optimal {
        report["checks"]["optimal_count"] = json!(true)
    }
    let d = match parse_design(design) {
        Ok(d) => d,
        Err(e) => {
            error(
                &mut report,
                "schema",
                format!("invalid design schema: {e}"),
                json!({}),
            );
            for c in CHECKS {
                if c != "schema" {
                    report["checks"][c] = Value::Null
                }
            }
            return report;
        }
    };
    let originals: BTreeSet<_> = d.frame.iter().map(|p| p.id.clone()).collect();
    let labels: BTreeSet<_> = d.parts.iter().map(|p| p.id.clone()).collect();
    let wedges: BTreeSet<_> = labels.difference(&originals).cloned().collect();
    let f: BTreeMap<_, _> = d.frame.iter().map(|p| (p.id.clone(), p)).collect();
    let parts: BTreeMap<_, _> = d.parts.iter().map(|p| (p.id.clone(), p)).collect();
    report["key_count"] = json!(d.keys.len());
    report["part_count"] = json!(d.parts.len());
    report["wedge_count"] = json!(wedges.len());
    let edges = graph::edges(&d.frame);
    let graph = graph::adjacency(originals.iter().cloned(), &edges);
    let blocks = graph::blocks(&graph);
    for (a, b) in &edges {
        let u = f[a];
        let v = f[b];
        if !v.bounds[u.normal].contains(&u.support) && !u.bounds[v.normal].contains(&v.support) {
            error(
                &mut report,
                "input_frame",
                format!("input edge {a}--{b} has two crossings, not an endpoint"),
                json!({"pair":[a,b]}),
            )
        }
    }
    report["graph_edges"] = json!(edges);
    report["blocks"] = json!(blocks);
    report["block_count"] = json!(blocks.len());
    if graph::reachable(&graph, originals.first().unwrap()).len() != originals.len() {
        error(
            &mut report,
            "input_frame",
            "input contact graph is disconnected".into(),
            json!({}),
        )
    }
    if require_optimal && d.keys.len() != blocks.len() {
        error(
            &mut report,
            "optimal_count",
            format!(
                "key count {} differs from b(G)={}",
                d.keys.len(),
                blocks.len()
            ),
            json!({}),
        )
    }
    for p in &d.parts {
        let id = &p.id;
        let axis = p.normal;
        let band = [&p.support - &d.h, &p.support + &d.h];
        if f.get(id)
            .is_some_and(|v| v.normal != axis || v.support != p.support)
        {
            error(
                &mut report,
                "flat_plates",
                format!("original {id} changes its fixed support or normal"),
                json!({"part":id}),
            )
        }
        if p.boxes
            .iter()
            .any(|b| b[axis][0] < band[0] || b[axis][1] > band[1])
        {
            error(
                &mut report,
                "flat_plates",
                format!("part {id} extends outside the common thickness band"),
                json!({"part":id}),
            )
        }
        if !p.boxes.iter().all(|b| b[axis] == band) {
            for (cell, fibres) in projected_cells(&p.boxes, axis) {
                if fibres != vec![band.clone()] {
                    error(
                        &mut report,
                        "flat_plates",
                        format!("part {id} is not a uniform full-thickness extrusion"),
                        json!({"part":id,"projection_cell":rect_json(&cell),"fibres":fibres.iter().map(iv_json).collect::<Vec<_>>(),"band":iv_json(&band)}),
                    );
                    break;
                }
            }
        }
        if !profile_connected(
            &p.boxes
                .iter()
                .map(|b| projection(b, axis))
                .collect::<Vec<_>>(),
        ) {
            error(
                &mut report,
                "flat_plates",
                format!(
                    "part {id} has disconnected planar interior (point joins do not connect it)"
                ),
                json!({"part":id}),
            )
        }
    }
    if require_containment {
        let epsilon = &d.h * q(2);
        for v in &originals {
            let frame = f[v];
            let axes: Vec<_> = (0..3).filter(|i| *i != frame.normal).collect();
            let rect = projection(&frame.bounds, frame.normal);
            let profile: Vec<_> = parts[v]
                .boxes
                .iter()
                .map(|b| projection(b, frame.normal))
                .collect();
            let strips: Vec<Rect> = edges
                .iter()
                .filter(|(a, b)| a == v || b == v)
                .map(|(a, b)| {
                    let segment = overlap(&f[a].bounds, &f[b].bounds);
                    std::array::from_fn(|k| {
                        [
                            &segment[axes[k]][0] - &epsilon,
                            &segment[axes[k]][1] + &epsilon,
                        ]
                    })
                })
                .collect();
            let (required, covered, witness) = profile_coverage(&rect, &profile, &strips);
            let pt = witness.as_ref().map(|w| {
                let mut p = std::array::from_fn::<_, 3, _>(|_| frame.support.clone());
                for (i, x) in axes.iter().zip(w) {
                    p[*i] = x.clone()
                }
                p.map(|x| x.to_string())
            });
            report["containment"][v] = json!({"ok":witness.is_none(),"epsilon":epsilon.to_string(),"required_area":required.to_string(),"covered_area":covered.to_string(),"uncovered_area":(&required-&covered).to_string(),"coverage_fraction":if required.is_zero(){None}else{Some((&covered/&required).to_string())},"uncovered_point":pt});
            if witness.is_some() {
                error(
                    &mut report,
                    "containment",
                    format!("original {v} omits a point outside the open joint strips"),
                    json!({"part":v,"point":pt,"epsilon":epsilon.to_string()}),
                )
            }
        }
    }
    let empty = || {
        labels
            .iter()
            .map(|p| (p.clone(), BTreeSet::new()))
            .collect::<Graph>()
    };
    let mut blocking: [Graph; 6] = std::array::from_fn(|_| empty());
    let mut touching = empty();
    let ordered: Vec<_> = labels.iter().cloned().collect();
    for (i, a) in ordered.iter().enumerate() {
        for b in &ordered[i + 1..] {
            let pd = pair_data(&parts[a].boxes, &parts[b].boxes);
            if pd.touch.is_some() {
                touching.get_mut(a).unwrap().insert(b.clone());
                touching.get_mut(b).unwrap().insert(a.clone());
            }
            if let Some(mut w) = pd.penetration {
                w["pair"] = json!([a, b]);
                error(
                    &mut report,
                    "disjoint_interiors",
                    format!("parts {a} and {b} have intersecting interiors"),
                    w,
                )
            }
            for ray in &pd.blocked {
                blocking[*ray].get_mut(a).unwrap().insert(b.clone());
                blocking[*ray ^ 1].get_mut(b).unwrap().insert(a.clone());
            }
            let free: Vec<_> = (0..6)
                .filter(|d| !pd.blocked.contains(d))
                .map(ray_name)
                .collect();
            report["pair_freedoms"]
                .as_array_mut()
                .unwrap()
                .push(json!({"pair":[a,b],"free_from_first":free}));
            if originals.contains(a) && originals.contains(b) {
                if edges.binary_search(&(a.clone(), b.clone())).is_ok() {
                    if pd.area.is_none() {
                        error(
                            &mut report,
                            "graph_contacts",
                            format!("original edge {a}--{b} has no positive-area face contact"),
                            json!({"pair":[a,b]}),
                        )
                    }
                    if free.is_empty()
                        || pd
                            .blocked
                            .iter()
                            .map(|r| r / 2)
                            .collect::<BTreeSet<_>>()
                            .len()
                            < 2
                    {
                        error(
                            &mut report,
                            "real_joints",
                            format!("original edge {a}--{b} violates the real-joint freedom rule"),
                            json!({"pair":[a,b],"free":free}),
                        )
                    }
                } else if let Some(mut w) = pd.touch.clone() {
                    w["pair"] = json!([a, b]);
                    error(
                        &mut report,
                        "graph_contacts",
                        format!("nonadjacent original panels {a} and {b} touch"),
                        w,
                    )
                }
            }
            if d.keys.contains(a) && d.keys.contains(b) {
                if let Some(mut w) = pd.touch {
                    w["pair"] = json!([a, b]);
                    error(&mut report, "keys", format!("keys {a} and {b} touch"), w)
                }
            }
        }
    }
    for w in &wedges {
        if !d.keys.contains(w) {
            error(
                &mut report,
                "wedges",
                format!("wedge {w} is not a designated key"),
                json!({"part":w}),
            )
        }
        let host = parts[w]
            .host
            .as_array()
            .filter(|a| a.len() == 2 && a.iter().all(Value::is_string));
        let mut hs = host
            .map(|a| {
                a.iter()
                    .map(|v| v.as_str().unwrap().to_string())
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        hs.sort();
        if hs.len() != 2
            || edges
                .binary_search(&(hs[0].clone(), hs[1].clone()))
                .is_err()
        {
            error(
                &mut report,
                "wedges",
                format!("wedge {w} has no valid original host edge"),
                json!({"part":w}),
            );
            continue;
        }
        let foreign: Vec<_> = touching[w]
            .iter()
            .filter(|p| !hs.contains(p))
            .cloned()
            .collect();
        if !foreign.is_empty() {
            error(
                &mut report,
                "wedges",
                format!("wedge {w} touches parts outside its host pair"),
                json!({"part":w,"foreign":foreign}),
            )
        }
    }
    let nonkeys: BTreeSet<_> = labels.difference(&d.keys).cloned().collect();
    if nonkeys.len() > 1 {
        let root = nonkeys.first().unwrap();
        for (ray, g) in blocking.iter().enumerate() {
            let reach = graph::reachable(g, root);
            let witness = if !nonkeys.is_subset(&reach) {
                reach
            } else {
                let mut reverse = empty();
                for (p, qs) in g {
                    for q in qs {
                        reverse.get_mut(q).unwrap().insert(p.clone());
                    }
                }
                let back = graph::reachable(&reverse, root);
                if nonkeys.is_subset(&back) {
                    continue;
                }
                graph::reachable(g, nonkeys.difference(&back).next().unwrap())
            };
            error(
                &mut report,
                "local_lock",
                format!(
                    "a cut with non-keys on both shores is locally free along {}",
                    ray_name(ray)
                ),
                json!({"ray":ray_name(ray),"moving":names(&witness),"fixed":labels.difference(&witness).cloned().collect::<Vec<_>>()}),
            )
        }
    }
    for k in &d.keys {
        let free: Vec<_> = (0..6).filter(|r| blocking[*r][k].is_empty()).collect();
        if free.len() != 1 {
            error(
                &mut report,
                "keys",
                format!(
                    "key {k} has {} locally free rays instead of one",
                    free.len()
                ),
                json!({"part":k,"free":free.iter().map(|r|ray_name(*r)).collect::<Vec<_>>()}),
            );
            continue;
        }
        let ray = free[0];
        let axis = ray / 2;
        let plus = ray % 2 == 1;
        report["key_rays"][k] = json!(ray_name(ray));
        let mut faces = Vec::new();
        let mut levels = BTreeSet::new();
        let mut multiple = false;
        for (cell, fibres) in projected_cells(&parts[k].boxes, axis) {
            multiple |= fibres.len() != 1;
            for iv in fibres {
                let level = iv[usize::from(plus)].clone();
                levels.insert(level.clone());
                faces.push((cell.clone(), level));
            }
        }
        if multiple || levels.len() != 1 {
            let mut texts: Vec<_> = levels.iter().map(ToString::to_string).collect();
            texts.sort();
            error(
                &mut report,
                "key_shape",
                format!("key {k} does not have one front face containing every cross-section"),
                json!({"part":k,"ray":ray_name(ray),"front_levels":texts,"disconnected_axial_fibre":multiple}),
            )
        } else if !profile_connected(&faces.iter().map(|(c, _)| c.clone()).collect::<Vec<_>>()) {
            error(
                &mut report,
                "key_shape",
                format!("key {k}'s front face has disconnected relative interior"),
                json!({"part":k}),
            )
        }
        let other: Vec<_> = (0..3).filter(|i| *i != axis).collect();
        for p in &d.parts {
            if p.id == *k {
                continue;
            }
            let mut obstruction = None;
            'face: for (cell, level) in &faces {
                for (j, b) in p.boxes.iter().enumerate() {
                    let planar: Rect = std::array::from_fn(|r| {
                        [
                            cell[r][0].clone().max(b[other[r]][0].clone()),
                            cell[r][1].clone().min(b[other[r]][1].clone()),
                        ]
                    });
                    if planar.iter().any(|iv| iv[0] > iv[1]) {
                        continue;
                    }
                    if (plus && b[axis][1] < *level) || (!plus && b[axis][0] > *level) {
                        continue;
                    }
                    let mut pt = zeros();
                    pt[axis] = if plus {
                        level.clone().max(b[axis][0].clone())
                    } else {
                        level.clone().min(b[axis][1].clone())
                    };
                    for (i, iv) in other.iter().zip(&planar) {
                        pt[*i] = midpoint(iv)
                    }
                    obstruction = Some(
                        json!({"part":k,"obstacle":p.id,"obstacle_box":j,"ray":ray_name(ray),"face_level":level.to_string(),"point":pt.map(|x|x.to_string())}),
                    );
                    break 'face;
                }
            }
            if let Some(w) = obstruction {
                error(
                    &mut report,
                    "key_front",
                    format!("key {k}'s closed front region meets {}", p.id),
                    w,
                )
            }
        }
    }
    match walk_schedule(&design["schedule"], &parts, &mut report, 0) {
        Ok(leaves) => {
            if leaves != labels {
                error(
                    &mut report,
                    "full_disassembly",
                    "schedule does not contain every part exactly once".into(),
                    json!({"missing":labels.difference(&leaves).cloned().collect::<Vec<_>>()}),
                )
            }
        }
        Err(e) => error(
            &mut report,
            "full_disassembly",
            format!("invalid schedule: {e}"),
            json!({}),
        ),
    }
    report["ok"] = json!(report["errors"].as_array().unwrap().is_empty());
    report
}
fn walk_schedule(
    node: &Value,
    parts: &BTreeMap<String, &Part>,
    report: &mut Value,
    depth: usize,
) -> Result<BTreeSet<String>, String> {
    if depth > 512 {
        return Err("schedule nesting exceeds input bound".into());
    }
    if !node.is_object() {
        return Err("schedule nodes must be objects".into());
    }
    if node.get("part").is_some() {
        if ["children", "path", "moving"]
            .iter()
            .any(|k| node.get(k).is_some())
        {
            return Err("schedule leaf also contains split fields".into());
        }
        let p = label(&node["part"])?;
        if !parts.contains_key(&p) {
            return Err(format!("schedule references unknown part {p}"));
        }
        return Ok(BTreeSet::from([p]));
    }
    let children = arr(&node["children"])?;
    if children.len() != 2 {
        return Err("each schedule split must have exactly two children".into());
    }
    let moving = walk_schedule(&children[0], parts, report, depth + 1)?;
    let fixed = walk_schedule(&children[1], parts, report, depth + 1)?;
    if !moving.is_disjoint(&fixed) {
        return Err("part appears more than once in schedule".into());
    }
    let raw = arr(&node["moving"])?;
    let labels = raw.iter().map(label).collect::<Result<BTreeSet<_>, _>>()?;
    if labels != moving || labels.len() != raw.len() {
        return Err("split moving labels must equal the first child's labels".into());
    }
    let path = arr(&node["path"])?;
    if path.is_empty() {
        return Err("each separation path needs a final infinite ray".into());
    }
    let mut segments = Vec::new();
    for (i, s) in path.iter().enumerate() {
        let axis = axis(&s["axis"])?;
        let sign = s["sign"]
            .as_i64()
            .filter(|x| *x == 1 || *x == -1)
            .ok_or("path direction sign must be -1 or +1")?;
        let distance = s.get("distance").ok_or("missing path distance")?;
        let distance = if i == path.len() - 1 {
            if !distance.is_null() {
                return Err("final path segment must be an infinite ray (distance null)".into());
            }
            None
        } else {
            if distance.is_null() {
                return Err("infinite ray must be the last path segment".into());
            }
            let x = parse(distance)?;
            if x < q(0) {
                return Err("finite path distance cannot be negative".into());
            }
            Some(x)
        };
        segments.push((axis, sign, distance));
    }
    report["schedule_splits"] = json!(report["schedule_splits"].as_u64().unwrap() + 1);
    for p in &moving {
        for q in &fixed {
            let mut offset = zeros();
            for (index, (axis, sign, distance)) in segments.iter().enumerate() {
                if let Some(mut witness) = segment_collision(
                    &parts[p].boxes,
                    &parts[q].boxes,
                    *axis,
                    *sign,
                    distance.as_ref(),
                    &offset,
                ) {
                    witness["moving_part"] = json!(p);
                    witness["fixed_part"] = json!(q);
                    witness["segment"] = json!(index);
                    witness["infinite_tail"] = json!(distance.is_none());
                    witness["moving_group"] = json!(names(&moving));
                    witness["fixed_group"] = json!(names(&fixed));
                    error(
                        report,
                        "full_disassembly",
                        format!("schedule collision: moving {p} into {q}, segment {index}"),
                        witness,
                    );
                    break;
                }
                if let Some(d) = distance {
                    offset[*axis] += crate::exact::q(*sign) * d;
                }
            }
        }
    }
    Ok(moving.union(&fixed).cloned().collect())
}
