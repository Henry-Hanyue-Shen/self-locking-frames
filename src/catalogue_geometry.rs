//! Exact joint catalogue geometry.
use crate::exact::*;
fn gadget(name: &str) -> Vec<[[i64; 2]; 3]> {
    match name {
        "tenon" => vec![[[-1, 1], [1, 4], [-4, 4]], [[-1, 1], [-1, 1], [-1, 1]]],
        "mortise" => vec![
            [[-4, -1], [-1, 1], [-4, 4]],
            [[1, 4], [-1, 1], [-4, 4]],
            [[-1, 1], [-1, 1], [-4, -1]],
            [[-1, 1], [-1, 1], [1, 4]],
        ],
        "notchNormal" => vec![
            [[-4, -1], [-1, 1], [-4, 4]],
            [[-1, 4], [-1, 1], [-4, -1]],
            [[-1, 4], [-1, 1], [1, 4]],
        ],
        "notchAxial" => vec![
            [[-4, -1], [-1, 1], [-4, 4]],
            [[1, 4], [-1, 1], [-4, 4]],
            [[-1, 1], [-1, 1], [-4, -1]],
        ],
        "notchNormalNeg" => vec![
            [[1, 4], [-1, 1], [-4, 4]],
            [[-4, 1], [-1, 1], [-4, -1]],
            [[-4, 1], [-1, 1], [1, 4]],
        ],
        "notchAxialNeg" => vec![
            [[-4, -1], [-1, 1], [-4, 4]],
            [[1, 4], [-1, 1], [-4, 4]],
            [[-1, 1], [-1, 1], [1, 4]],
        ],
        "lapA" => vec![
            [[-1, 1], [-4, -1], [-4, 4]],
            [[-1, 1], [1, 4], [-4, 4]],
            [[-1, 1], [-1, 1], [0, 4]],
        ],
        "lapB" => vec![
            [[-4, -1], [-1, 1], [-4, 4]],
            [[1, 4], [-1, 1], [-4, 4]],
            [[-1, 1], [-1, 1], [-4, 0]],
        ],
        "fingerA" => vec![
            [[-1, 1], [1, 4], [-4, 4]],
            [[-1, 1], [0, 1], [-4, -1]],
            [[-1, 1], [0, 1], [1, 4]],
        ],
        "fingerB" => vec![[[1, 4], [-1, 1], [-4, 4]], [[0, 1], [-1, 1], [-1, 1]]],
        "tuskTenon" => vec![
            [[-1, 1], [1, 5], [-5, 5]],
            [[-1, 1], [-5, 1], [-3, -1]],
            [[-1, 1], [-5, 1], [1, 3]],
            [[-1, 1], [-5, -4], [-1, 1]],
            [[-1, 1], [-2, 1], [-1, 1]],
        ],
        "tuskMortise" => vec![
            [[-5, -1], [-1, 1], [-5, 5]],
            [[1, 5], [-1, 1], [-5, 5]],
            [[-1, 1], [-1, 1], [-5, -3]],
            [[-1, 1], [-1, 1], [3, 5]],
        ],
        "tuskPin" => vec![[[-3, 1], [-4, -2], [-1, 1]], [[1, 3], [-4, -1], [-1, 1]]],
        _ => panic!("unknown joint gadget"),
    }
}
pub fn placed_gadget(
    name: &str,
    axes: [usize; 3],
    signs: [i32; 3],
    origin: &[Q; 3],
    epsilon: &Q,
) -> Vec<Box3> {
    let wide = name.starts_with("tusk");
    let warp = [
        q(0),
        frac(1, 2),
        frac(21, 40),
        frac(11, 20),
        if wide { q(2) } else { frac(13, 20) },
        if wide { frac(5, 2) } else { frac(7, 10) },
    ];
    gadget(name)
        .iter()
        .map(|b| {
            let mut out: Box3 = std::array::from_fn(|_| [q(0), q(0)]);
            for local in 0..3 {
                let mut iv: [Q; 2] = std::array::from_fn(|i| {
                    let v = b[local][i];
                    let value = if local == 2 {
                        frac(v, 2)
                    } else {
                        q(if v >= 0 { 1 } else { -1 }) * &warp[v.unsigned_abs() as usize]
                    };
                    &origin[axes[local]] + q(signs[local] as i64) * epsilon * value
                });
                iv.sort();
                out[axes[local]] = iv;
            }
            out
        })
        .collect()
}

use crate::{
    graph::{self, Panel},
    solid,
};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
pub const DIRECTIONS: [&str; 6] = ["+x", "-x", "+y", "-y", "+z", "-z"];
pub type Edge = (usize, usize);
pub type Assignment = BTreeMap<Edge, Choice>;
pub type Segments = BTreeMap<Edge, Box3>;
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Choice {
    pub edge: Edge,
    pub ten: Option<usize>,
    pub mor: Option<usize>,
    pub mask: u8,
    pub closed: bool,
    pub ut: usize,
    pub kind: String,
    pub option: String,
}
impl Choice {
    pub fn label(&self) -> String {
        format!("{} {}", self.kind, self.option)
    }
    pub fn json(&self, p: &[Panel]) -> Value {
        json!({"a":p[self.edge.0].id,"b":p[self.edge.1].id,"kind":self.kind,"opt":self.option})
    }
}
pub fn negate(mask: u8) -> u8 {
    ((mask & 21) << 1) | ((mask & 42) >> 1)
}
pub fn ending(a: &Panel, b: &Panel) -> i32 {
    if a.bounds[b.normal][0] == b.support {
        1
    } else if a.bounds[b.normal][1] == b.support {
        -1
    } else {
        0
    }
}
pub fn minimum_gap(p: &[Panel]) -> Q {
    (0..3)
        .flat_map(|a| {
            let v: Vec<_> = p
                .iter()
                .flat_map(|p| p.bounds[a].clone())
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect();
            v.windows(2).map(|w| &w[1] - &w[0]).collect::<Vec<_>>()
        })
        .min()
        .unwrap_or(q(1))
}
pub fn panel_records(p: &[Panel]) -> Value {
    json!(p
        .iter()
        .map(|p| {
            let ext: serde_json::Map<_, _> = (0..3)
                .filter(|&a| a != p.normal)
                .map(|a| (a.to_string(), iv_json(&p.bounds[a])))
                .collect();
            json!({"name":p.id,"n":p.normal,"c":js(&p.support),"ext":ext})
        })
        .collect::<Vec<_>>())
}
pub fn segments(p: &[Panel]) -> Result<Segments, String> {
    let mut s = BTreeMap::new();
    for i in 0..p.len() {
        for j in i + 1..p.len() {
            if !touch(&p[i].bounds, &p[j].bounds) {
                continue;
            }
            let b = overlap(&p[i].bounds, &p[j].bounds);
            if p[i].normal == p[j].normal || b.iter().filter(|r| r[0] < r[1]).count() != 1 {
                return Err("stock has a parallel or point-only contact".into());
            }
            s.insert((i, j), b);
        }
    }
    Ok(s)
}
pub fn choices(p: &[Panel], edge: Edge) -> Vec<Choice> {
    let (i, j) = edge;
    let line = 3 - p[i].normal - p[j].normal;
    let mut out = Vec::new();
    for (ten, mor) in [(i, j), (j, i)] {
        let side = ending(&p[ten], &p[mor]);
        if side == 0 {
            continue;
        }
        let ut = p[mor].normal * 2 + usize::from(side < 0);
        let ds = [
            line * 2,
            line * 2 + 1,
            p[ten].normal * 2,
            p[ten].normal * 2 + 1,
        ];
        for extra in std::iter::once(None).chain(ds.into_iter().map(Some)) {
            let mask = (1u8 << ut) | extra.map_or(0, |d| 1 << d);
            out.push(Choice {
                edge,
                ten: Some(ten),
                mor: Some(mor),
                mask: if ten == i { mask } else { negate(mask) },
                closed: extra.is_none(),
                ut,
                kind: format!("T:{}>{}", p[ten].id, p[mor].id),
                option: extra.map_or("closed".to_owned(), |d| format!("open{}", DIRECTIONS[d])),
            });
        }
    }
    for d in [line * 2, line * 2 + 1] {
        out.push(Choice {
            edge,
            ten: None,
            mor: None,
            mask: 1 << d,
            closed: false,
            ut: 0,
            kind: "X".into(),
            option: format!("lap{}", DIRECTIONS[d]),
        });
    }
    out
}
pub fn extend(p: &[Panel], records: &Assignment, extension: &Q) -> Vec<Panel> {
    let mut out = p.to_vec();
    let mut push = |y: usize, x: usize| {
        let axis = p[x].normal;
        match ending(&p[y], &p[x]) {
            1 => {
                out[y].bounds[axis][0] = out[y].bounds[axis][0]
                    .clone()
                    .min(&p[x].support - extension)
            }
            -1 => {
                out[y].bounds[axis][1] = out[y].bounds[axis][1]
                    .clone()
                    .max(&p[x].support + extension)
            }
            _ => (),
        }
    };
    for o in records.values() {
        if let (Some(t), Some(m)) = (o.ten, o.mor) {
            push(m, t)
        } else {
            push(o.edge.0, o.edge.1);
            push(o.edge.1, o.edge.0)
        }
    }
    out
}
pub fn sites(s: &Segments) -> BTreeMap<Edge, Vec<Q>> {
    s.iter()
        .map(|(edge, b)| {
            let axis = (0..3).find(|&a| b[a][0] < b[a][1]).unwrap();
            let mut cuts = BTreeSet::from(b[axis].clone());
            for (other, t) in s {
                if other != edge && touch(b, t) {
                    let m = overlap(b, t);
                    cuts.extend(m[axis].clone());
                }
            }
            let xs: Vec<_> = cuts.into_iter().collect();
            (
                *edge,
                xs.windows(2).map(|w| (&w[0] + &w[1]) / q(2)).collect(),
            )
        })
        .collect()
}
#[derive(Clone, Debug)]
pub struct Channel {
    pub panel: usize,
    pub edge: Edge,
    pub rect: Rect,
    pub along: usize,
}
pub fn channels(
    p: &[Panel],
    s: &Segments,
    records: &Assignment,
    epsilon: &Q,
) -> Result<Vec<Channel>, String> {
    let sites = sites(s);
    let mut out = Vec::new();
    for o in records.values() {
        let (i, j) = o.edge;
        let line = 3 - p[i].normal - p[j].normal;
        let Some(mids) = sites.get(&o.edge) else {
            return Err("joint is missing from stock".into());
        };
        for mid in mids {
            let mut add = |panel: usize,
                           along: usize,
                           sign: i64,
                           start: Q,
                           transverse: usize,
                           centre: &Q,
                           half: Q|
             -> Result<(), String> {
                let mut b = p[panel].bounds.clone();
                b[along] = if sign > 0 {
                    [start, b[along][1].clone()]
                } else {
                    [b[along][0].clone(), start]
                };
                b[transverse] = [centre - &half, centre + &half];
                b = overlap(&b, &p[panel].bounds);
                let rect = projection(&b, p[panel].normal);
                if rect.iter().any(|iv| iv[0] >= iv[1]) {
                    return Err("empty exit channel".into());
                }
                out.push(Channel {
                    panel,
                    edge: o.edge,
                    rect,
                    along,
                });
                Ok(())
            };
            if o.ten.is_none() {
                let sign = if o.option.contains('+') { 1 } else { -1 };
                add(
                    i,
                    line,
                    -sign,
                    mid.clone(),
                    p[j].normal,
                    &p[j].support,
                    epsilon / q(2),
                )?;
                add(
                    j,
                    line,
                    sign,
                    mid.clone(),
                    p[i].normal,
                    &p[i].support,
                    epsilon / q(2),
                )?;
            } else if o.option.starts_with("open") {
                let t = o.ten.unwrap();
                let m = o.mor.unwrap();
                let d = DIRECTIONS
                    .iter()
                    .position(|&d| o.option.ends_with(d))
                    .unwrap();
                let along = d / 2;
                let sign = if d % 2 == 0 { 1 } else { -1 };
                if along == line {
                    add(
                        m,
                        along,
                        sign,
                        mid - q(sign) * epsilon / q(4),
                        p[t].normal,
                        &p[t].support,
                        epsilon / q(2),
                    )?
                } else {
                    add(
                        m,
                        along,
                        sign,
                        &p[t].support - q(sign) * epsilon / q(2),
                        line,
                        mid,
                        epsilon / q(4),
                    )?
                }
            }
        }
    }
    Ok(out)
}
pub fn channel_check(
    p: &[Panel],
    s: &Segments,
    records: &Assignment,
    epsilon: &Q,
    check_components: bool,
) -> bool {
    let Ok(cs) = channels(p, s, records, epsilon) else {
        return false;
    };
    let sites = sites(s);
    for o in records.values() {
        let line = 3 - p[o.edge.0].normal - p[o.edge.1].normal;
        if sites[&o.edge].len() > 1
            && (o.ten.is_none()
                || o.option.starts_with("open") && o.option.ends_with(["x", "y", "z"][line]))
        {
            return false;
        }
    }
    for c in &cs {
        for (edge, b) in s {
            if *edge == c.edge || edge.0 != c.panel && edge.1 != c.panel {
                continue;
            }
            let mut r = projection(b, p[c.panel].normal);
            for iv in &mut r {
                iv[0] -= epsilon;
                iv[1] += epsilon;
            }
            if (0..2).all(|a| c.rect[a][0] <= r[a][1] && r[a][0] <= c.rect[a][1]) {
                return false;
            }
        }
    }
    if check_components {
        for (i, v) in p.iter().enumerate() {
            let cuts: Vec<_> = cs
                .iter()
                .filter(|c| c.panel == i)
                .map(|c| c.rect.clone())
                .collect();
            if solid::grid_profile(&[projection(&v.bounds, v.normal)], &cuts).1 != 1 {
                return false;
            }
        }
    }
    true
}
pub fn stock_valid(p: &[Panel], s: &Segments, records: &Assignment) -> bool {
    for (edge, o) in records {
        let (i, j) = *edge;
        let a = ending(&p[i], &p[j]) != 0;
        let b = ending(&p[j], &p[i]) != 0;
        let good = if a && b {
            o.kind == "L" && o.option == "finger"
        } else if a || b {
            o.ten == Some(if a { i } else { j })
        } else {
            o.ten.is_none()
        };
        if !good {
            return false;
        }
    }
    let bs: Vec<_> = s.values().collect();
    for i in 0..bs.len() {
        for b in &bs[i + 1..] {
            if touch(bs[i], b) && overlap(bs[i], b).iter().any(|iv| iv[0] < iv[1]) {
                return false;
            }
        }
    }
    true
}
pub fn union_area(rs: &[Rect]) -> Q {
    solid::grid_profile(rs, &[])
        .0
        .iter()
        .map(|r| (&r[0][1] - &r[0][0]) * (&r[1][1] - &r[1][0]))
        .sum()
}
/// Generate full-thickness profiles on extended stock from a chosen catalogue assignment.
pub fn make_seed(
    frame: &Value,
    p: &[Panel],
    records: &Assignment,
    wedge_edges: &[Edge],
    signs: &[i32],
    epsilon: &Q,
) -> Result<Value, String> {
    let seg = segments(p)?;
    let sites = sites(&seg);
    let h = epsilon / q(2);
    let radius = frac(9, 16) * epsilon;
    let mut boxes = BTreeMap::new();
    let mut profiles = json!({});
    for (i, v) in p.iter().enumerate() {
        let base = projection(&v.bounds, v.normal);
        let cuts: Vec<Rect> = seg
            .iter()
            .filter(|((a, b), _)| *a == i || *b == i)
            .map(|(_, s)| {
                let mut r = projection(s, v.normal);
                for iv in &mut r {
                    iv[0] -= &radius;
                    iv[1] += &radius;
                }
                r
            })
            .collect();
        let bg = solid::merge_rectangles(solid::grid_profile(&[base], &cuts).0);
        boxes.insert(
            v.id.clone(),
            bg.iter()
                .map(|r| extrude(r, v.normal, &v.support, &h))
                .collect::<Vec<_>>(),
        );
        profiles[&v.id] = json!({"normal":v.normal,"centre":js(&v.support)});
    }
    let pins:Vec<_>=wedge_edges.iter().enumerate().map(|(k,edge)|{let o=&records[edge];let t=o.ten.unwrap();let m=o.mor.unwrap();let d=p[t].normal*2+usize::from(signs[k]<0);json!({"name":format!("__key{}",k+1),"tenon":p[t].id,"mortise":p[m].id,"axis":p[t].normal,"pull":DIRECTIONS[d],"ut":o.ut,"site":js(&sites[edge][0])})}).collect();
    for o in records.values() {
        let (i, j) = o.edge;
        let line = 3 - p[i].normal - p[j].normal;
        for mid in &sites[&o.edge] {
            let mut origin =
                std::array::from_fn(|a| (&seg[&o.edge][a][0] + &seg[&o.edge][a][1]) / q(2));
            origin[line] = mid.clone();
            let pin = wedge_edges
                .iter()
                .position(|e| *e == o.edge)
                .filter(|_| *mid == sites[&o.edge][0]);
            let mut signs_local = [1, 1, 1];
            let axes;
            let mut parts = Vec::new();
            if let (Some(t), Some(m)) = (o.ten, o.mor) {
                axes = [p[t].normal, p[m].normal, line];
                signs_local[1] = ending(&p[t], &p[m]);
                if let Some(k) = pin {
                    signs_local[0] = signs[k];
                    let key = format!("__key{}", k + 1);
                    boxes.insert(key.clone(), vec![]);
                    profiles[&key] = json!({"normal":line,"centre":js(mid)});
                    parts.extend([
                        (p[t].id.clone(), "tuskTenon".to_owned()),
                        (p[m].id.clone(), "tuskMortise".to_owned()),
                        (key, "tuskPin".to_owned()),
                    ]);
                } else {
                    let mut mortise = "mortise".to_owned();
                    if o.option.starts_with("open") {
                        let d = DIRECTIONS
                            .iter()
                            .position(|&d| o.option.ends_with(d))
                            .unwrap();
                        mortise = if d / 2 == line {
                            "notchAxial"
                        } else {
                            "notchNormal"
                        }
                        .to_owned();
                        if d % 2 == 1 {
                            mortise.push_str("Neg")
                        }
                    }
                    parts.extend([
                        (p[t].id.clone(), "tenon".to_owned()),
                        (p[m].id.clone(), mortise),
                    ]);
                }
            } else {
                axes = [p[i].normal, p[j].normal, line];
                signs_local[2] = if o.option.contains('+') { 1 } else { -1 };
                parts.extend([
                    (p[i].id.clone(), "lapA".to_owned()),
                    (p[j].id.clone(), "lapB".to_owned()),
                ]);
            }
            for (name, kind) in parts {
                let mut bs = placed_gadget(&kind, axes, signs_local, &origin, epsilon);
                if o.option.starts_with("open") {
                    for b in &mut bs {
                        for x in &mut b[line] {
                            *x = mid + (&*x - mid) / q(2)
                        }
                    }
                }
                boxes.get_mut(&name).unwrap().extend(bs);
            }
        }
    }
    let channels = channels(p, &seg, records, epsilon)?;
    for (i, v) in p.iter().enumerate() {
        let rs: Vec<_> = boxes[&v.id]
            .iter()
            .map(|b| projection(b, v.normal))
            .collect();
        let cuts: Vec<_> = channels
            .iter()
            .filter(|c| c.panel == i)
            .map(|c| c.rect.clone())
            .collect();
        let rs = solid::merge_rectangles(solid::grid_profile(&rs, &cuts).0);
        boxes.insert(
            v.id.clone(),
            rs.iter()
                .map(|r| extrude(r, v.normal, &v.support, &h))
                .collect(),
        );
    }
    let mut seed = json!({"frame":frame["name"],"input_panels":panel_records(&graph::panels(frame)?),"panels":panel_records(p),"pins":pins,"keys":pins.iter().map(|p|p["name"].clone()).collect::<Vec<_>>(),"profiles":profiles,"validations":{"local_masks":{"epsilon":js(epsilon)}},"source_line":null,"source_sha256":null,"envelope":null,"part_order":p.iter().map(|v|v.id.clone()).chain(pins.iter().map(|v|v["name"].as_str().unwrap().to_owned())).collect::<Vec<_>>()});
    solid::put_solids(&mut seed, &boxes)?;
    Ok(seed)
}
