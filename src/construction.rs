//! Simultaneous construction from rational input rectangles.
use crate::{
    exact::*,
    graph::{self, Panel},
    ordering::{self, Block},
    ports::{self, rect, Cap, EdgeSpec, Geometry},
    routing,
};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
fn segment(axis: usize, sign: i64, distance: Option<Q>) -> Value {
    json!({"axis":axis,"sign":sign,"distance":distance.map(|d|d.to_string())})
}
fn schedule(order: &[String], paths: &BTreeMap<String, Vec<Value>>) -> Value {
    let mut tree = json!({"part":order.last().unwrap()});
    for v in order[..order.len() - 1].iter().rev() {
        tree = json!({"moving":[v],"path":paths[v],"children":[{"part":v},tree]});
    }
    tree
}
fn thickness(clearances: Vec<Q>, p: &BTreeMap<String, Panel>) -> Q {
    let mut values = vec![q(1)];
    values.extend(clearances);
    for a in 0..3 {
        let cs: Vec<_> = p
            .values()
            .filter(|p| p.normal == a)
            .map(|p| p.support.clone())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        values.extend(cs.windows(2).map(|w| &w[1] - &w[0]));
    }
    values
        .into_iter()
        .filter(|x| *x > q(0))
        .map(|x| x / q(100000))
        .chain([frac(1, 1000000)])
        .min()
        .unwrap()
}
fn part(p: &Panel, boxes: &[Box3]) -> Value {
    json!({"id":p.id,"normal":p.normal,"support":js(&p.support),"boxes":boxes.iter().map(box_json).collect::<Vec<_>>()})
}
pub fn construct(frame: &Value) -> Result<Value, String> {
    let original = graph::panels(frame)?;
    let classes: Vec<_> = original
        .iter()
        .map(|p| p.normal)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let mut permutation = classes.clone();
    permutation.extend((0..3).filter(|a| !classes.contains(a)));
    let canonical: Vec<_> = original
        .iter()
        .cloned()
        .map(|mut p| {
            p.normal = permutation.iter().position(|a| *a == p.normal).unwrap();
            p.bounds = std::array::from_fn(|i| p.bounds[permutation[i]].clone());
            p
        })
        .collect();
    let p: BTreeMap<_, _> = canonical
        .iter()
        .map(|p| (p.id.clone(), p.clone()))
        .collect();
    let es = graph::edges(&canonical);
    let adj = graph::adjacency(p.keys().cloned(), &es);
    if graph::reachable(&adj, p.keys().next().unwrap()).len() != p.len() {
        return Err("input contact graph must be connected".into());
    }
    for (a, b) in &es {
        let a = &p[a];
        let b = &p[b];
        if !b.bounds[a.normal].contains(&a.support) && !a.bounds[b.normal].contains(&b.support) {
            return Err("contact must have an ending panel".into());
        }
    }
    let blocks = graph::edge_blocks(&adj);
    let mut d = if p.len() == 1 {
        let v = &canonical[0];
        let h = frac(1, 100);
        let b = extrude(&projection(&v.bounds, v.normal), v.normal, &v.support, &h);
        json!({"h":js(&h),"parts":[part(v,&[b])],"keys":[],"schedule":{"part":v.id},"construction":{"case":"singleton","blocks":[]}})
    } else if classes.len() == 2 {
        two_normal(&canonical, &p, &adj, &blocks)?
    } else if classes.len() == 3 {
        three_normal(&canonical, &p, &adj, &blocks)?
    } else {
        return Err("a connected multi-panel frame needs distinct normals".into());
    };
    for part in d["parts"].as_array_mut().unwrap() {
        part["normal"] = json!(permutation[part["normal"].as_u64().unwrap() as usize]);
        for b in part["boxes"].as_array_mut().unwrap() {
            let old = b.clone();
            *b = json!((0..3)
                .map(|a| old[permutation.iter().position(|i| *i == a).unwrap()].clone())
                .collect::<Vec<_>>());
        }
        if let Some(axis) = part.get("free_axis").and_then(Value::as_u64) {
            part["free_axis"] = json!(permutation[axis as usize]);
        }
    }
    fn map_tree(t: &mut Value, perm: &[usize]) {
        if t.get("part").is_none() {
            for s in t["path"].as_array_mut().unwrap() {
                s["axis"] = json!(perm[s["axis"].as_u64().unwrap() as usize]);
            }
            for c in t["children"].as_array_mut().unwrap() {
                map_tree(c, perm);
            }
        }
    }
    map_tree(&mut d["schedule"], &permutation);
    d["schema"] = json!("rational-boxes-v1");
    d["frame"] = json!({"panels":original.iter().map(graph::panel_json).collect::<Vec<_>>()});
    d["b_G"] = json!(blocks.len());
    d["construction"]["axis_permutation"] = json!(permutation);
    Ok(d)
}
fn three_normal(
    original: &[Panel],
    p: &BTreeMap<String, Panel>,
    adj: &graph::Graph,
    blocks: &[Vec<(String, String)>],
) -> Result<Value, String> {
    let (records, selected, order) = ordering::roles(p, blocks)?;
    let (bands, slots, xword) = ordering::bands_slots(p, adj, &selected)?;
    let bynormal: Vec<Vec<String>> = (0..3)
        .map(|a| p.keys().filter(|v| p[*v].normal == a).cloned().collect())
        .collect();
    let x = &bynormal[0];
    let y = &bynormal[1];
    let z = &bynormal[2];
    let amin = x.iter().map(|v| p[v].support.clone()).min().unwrap();
    let amax = x.iter().map(|v| p[v].support.clone()).max().unwrap();
    let bmin = y.iter().map(|v| p[v].support.clone()).min().unwrap();
    let bmax = y.iter().map(|v| p[v].support.clone()).max().unwrap();
    let delta = (amax.clone() - amin.clone()) + q(1);
    let theta = (bmax.clone() - bmin.clone()) + q(1);
    let l = amin.clone() - q(2);
    let mut depths = Vec::new();
    for y in bands.iter().rev() {
        depths.extend(
            records
                .iter()
                .filter(|b| !b.bridge && b.root.as_ref() == Some(y) && p[&b.host].normal == 2)
                .map(|b| b.host.clone()),
        );
    }
    for v in z {
        if !depths.contains(v) {
            depths.push(v.clone())
        }
    }
    let n = p.len();
    let m = adj.values().map(BTreeSet::len).sum::<usize>() / 2;
    let size = q(100) * (q(n as i64) + delta.clone().max(theta.clone()) + q(1));
    let caps: BTreeMap<_, _> = depths
        .iter()
        .enumerate()
        .map(|(i, z)| {
            (
                z.clone(),
                Cap {
                    u: &amin - q(100) - q((3 * (i + 1)) as i64) * &size,
                    v: &bmin - q(100) - q((3 * (i + 1)) as i64) * &size,
                    size: size.clone(),
                },
            )
        })
        .collect();
    let mut eta = BTreeMap::new();
    let mut xi = BTreeMap::new();
    let mut eta_json = Vec::new();
    let mut xi_json = Vec::new();
    for z in z {
        for (i, x) in x.iter().enumerate() {
            let value = &caps[z].v + q((10 * (i + 1)) as i64);
            eta.insert((z.clone(), x.clone()), value.clone());
            eta_json.push(json!({"z":z,"x":x,"value":js(&value)}));
        }
        for (j, y) in y.iter().enumerate() {
            let value = &caps[z].u + q((10 * (j + 1)) as i64);
            xi.insert((z.clone(), y.clone()), value.clone());
            xi_json.push(json!({"z":z,"y":y,"value":js(&value)}));
        }
    }
    let stride = q((100 * (m + 1)) as i64);
    let low = z.iter().map(|v| p[v].support.clone()).min().unwrap()
        - q(2000)
        - &stride * q((n + 1) as i64);
    let mut zeta = BTreeMap::new();
    let mut zeta_json = Vec::new();
    for (j, y) in bands.iter().enumerate() {
        for (i, x) in slots[y].iter().enumerate() {
            let value = &low + &stride * q((j + 1) as i64) + q((10 * (i + 1)) as i64);
            zeta.insert((x.clone(), y.clone()), value.clone());
            zeta_json.push(json!({"x":x,"y":y,"value":js(&value)}));
        }
    }
    let mut geo = Geometry {
        l: l.clone(),
        delta: delta.clone(),
        lambda: &delta / (q(12) * frac(1, 1000000)),
        caps,
        eta,
        xi,
        zeta,
    };
    let mut specs = Vec::new();
    for b in &records {
        for (u, v) in &b.edges {
            let mut s = EdgeSpec {
                x: None,
                y: None,
                z: None,
                early: if order.iter().position(|a| a == u) < order.iter().position(|a| a == v) {
                    u.clone()
                } else {
                    v.clone()
                },
                root: b.root.as_ref().filter(|r| *r == u || *r == v).cloned(),
                wedge: if b.bridge
                    || b.root
                        .as_ref()
                        .is_some_and(|r| (r == u && b.host == *v) || (r == v && b.host == *u))
                {
                    Some(format!("__key{}", b.id))
                } else {
                    None
                },
                bridge: b.bridge,
                reserved_strip: false,
            };
            for a in [u, v] {
                match p[a].normal {
                    0 => s.x = Some(a.clone()),
                    1 => s.y = Some(a.clone()),
                    _ => s.z = Some(a.clone()),
                }
            }
            s.reserved_strip = s.x.is_some() && s.y.as_ref().is_some_and(|y| selected.contains(y));
            if s.wedge.as_ref().is_some_and(|w| p.contains_key(w)) {
                return Err("input label conflicts with a reserved key label".into());
            }
            specs.push(s);
        }
    }
    let draft = ports::generate(p, &specs, &geo, &frac(1, 1000000))?;
    let mut gates = draft.gates;
    for g in &mut gates {
        let cutoff = if g["axes"] == json!([1, 2]) {
            &bmin - q(50)
        } else {
            &l - q(50)
        };
        g["tier"] = json!(if parse(&g["box"][0][1])? < cutoff {
            "cap"
        } else {
            "band"
        });
    }
    let mut band_geometry = Vec::new();
    for y in &bands {
        let zs: Vec<_> = slots[y]
            .iter()
            .map(|x| geo.zeta[&(x.clone(), y.clone())].clone())
            .collect();
        if zs.is_empty() {
            continue;
        }
        let ell = zs.iter().min().unwrap().clone();
        let lo = &ell - q(1);
        let hi = zs.iter().max().unwrap() + q(1);
        band_geometry.push((y.clone(), lo.clone(), hi.clone(), ell.clone()));
        gates.push(json!({"label":y,"axes":[0,2],"box":[iv_json(&[&l-frac(1,10),&amax+q(1)]),iv_json(&[lo,hi])],"point":[js(&(&l-frac(1,10))),js(&ell)],"side":"-0","strip":true,"tier":"band"}));
    }
    let mut routes = BTreeMap::new();
    for (a, axes) in [(0, [1, 2]), (1, [0, 2])] {
        let gs: Vec<_> = gates
            .iter()
            .filter(|g| g["axes"] == json!(axes))
            .cloned()
            .collect();
        let domain = if a == 1 && !gs.is_empty() {
            let low0 = gs
                .iter()
                .map(|g| parse(&g["box"][0][0]).unwrap())
                .min()
                .unwrap();
            let low1 = gs
                .iter()
                .map(|g| parse(&g["box"][1][0]).unwrap())
                .min()
                .unwrap();
            let high1 = gs
                .iter()
                .map(|g| parse(&g["box"][1][1]).unwrap())
                .max()
                .unwrap();
            let margin = q(10).max(&l - &low0).max(&high1 - &low1);
            Some([
                [&low0 - &margin, l.clone()],
                [&low1 - &margin, &high1 + &margin],
            ])
        } else {
            None
        };
        routes.insert(a, routing::route(&gs, domain)?);
    }
    let h = thickness(routes.values().map(|r| r.clearance.clone()).collect(), p);
    geo.lambda = &delta / (q(12) * &h);
    let mut local = ports::generate(p, &specs, &geo, &h)?;
    for z in z {
        let c = &geo.caps[z];
        local.boxes.get_mut(z).unwrap().push(extrude(
            &[[c.u.clone(), &c.u + &c.size], [c.v.clone(), &c.v + &c.size]],
            2,
            &p[z].support,
            &h,
        ));
    }
    for (y, lo, hi, ell) in &band_geometry {
        for r in [
            [[l.clone(), &l + frac(1, 10)], [lo.clone(), hi.clone()]],
            [
                [&l - frac(1, 10), &l + frac(1, 10)],
                [ell - frac(1, 20), ell + frac(1, 20)],
            ],
        ] {
            local
                .boxes
                .get_mut(y)
                .unwrap()
                .push(extrude(&r, 1, &p[y].support, &h));
        }
    }
    for (a, r) in &routes {
        for (v, rs) in &r.rectangles {
            for rect in rs {
                local
                    .boxes
                    .get_mut(v)
                    .unwrap()
                    .push(extrude(rect, *a, &p[v].support, &h));
            }
        }
    }
    let f = |x: &Q| {
        if *x <= l {
            &l + &geo.lambda * (x - &l)
        } else {
            x.clone()
        }
    };
    let warp = |b: &Box3| [[f(&b[0][0]), f(&b[0][1])], b[1].clone(), b[2].clone()];
    let mut parts = Vec::new();
    for v in original {
        let mut boxes: Vec<_> = local.boxes[&v.id].iter().map(warp).collect();
        boxes.extend(local.final_boxes[&v.id].clone());
        parts.push(part(v, &boxes));
    }
    let mut paths = BTreeMap::new();
    let mut keys = Vec::new();
    for mut w in local.wedges {
        let final_ = w.as_object_mut().unwrap().remove("final").unwrap() == true;
        if !final_ {
            for b in w["boxes"].as_array_mut().unwrap() {
                *b = box_json(&warp(&box3(b, false)?));
            }
            if w["normal"] == 0 {
                w["support"] = js(&f(&parse(&w["support"])?));
            }
        }
        let id = label(&w["id"])?;
        paths.insert(id.clone(), vec![segment(axis(&w["free_axis"])?, 1, None)]);
        keys.push(id);
        parts.push(w);
    }
    for v in &order {
        let n = p[v].normal;
        let path = if n == 0 {
            vec![segment(1, 1, Some(q(12) * &h)), segment(0, 1, None)]
        } else if n == 1 {
            let mut s = Vec::new();
            if !selected.contains(v) {
                s.push(segment(0, -1, Some(delta.clone())))
            }
            s.push(segment(1, 1, None));
            s
        } else {
            let mut prefix = if selected.contains(v) {
                vec![
                    segment(2, 1, Some(q(5) * &h)),
                    segment(0, -1, Some(delta.clone())),
                ]
            } else {
                vec![
                    segment(0, -1, Some(delta.clone())),
                    segment(2, 1, Some(q(5) * &h)),
                ]
            };
            prefix.extend([segment(1, -1, Some(theta.clone())), segment(2, 1, None)]);
            prefix
        };
        paths.insert(v.clone(), path);
    }
    let mut ygates: Vec<_> = gates
        .iter()
        .filter(|g| g["axes"] == json!([0, 2]) && g["strip"] == true && g["side"] == "-1")
        .collect();
    ygates.sort_by_key(|g| parse(&g["point"][0]).unwrap());
    let mut yword: Vec<_> = ygates
        .iter()
        .map(|g| g["label"].as_str().unwrap().to_string())
        .collect();
    yword.extend(
        bands
            .iter()
            .filter(|y| band_geometry.iter().any(|(v, _, _, _)| v == *y))
            .rev()
            .cloned(),
    );
    if !routing::nonalternating(&yword) {
        return Err("Y boundary gate word alternates".into());
    }
    let all: Vec<_> = keys.iter().chain(&order).cloned().collect();
    Ok(
        json!({"h":js(&h),"parts":parts,"keys":keys,"schedule":schedule(&all,&paths),"construction":{"case":"three-normal","blocks":records.iter().map(|b|b.json(false)).collect::<Vec<_>>(),"selected_roots":selected,"order":order,"band_order":bands,"slot_order":slots,"depth_order":depths,"gate_words":{"X":xword,"Y":yword},"gates":gates,"routes":routes.iter().map(|(a,r)|(a.to_string(),r.json())).collect::<BTreeMap<_,_>>(),"port_types":local.types,"geometry":{"caps":geo.caps.iter().map(|(z,c)|(z.clone(),json!({"u":js(&c.u),"v":js(&c.v),"A":js(&c.size)}))).collect::<BTreeMap<_,_>>(),"eta":eta_json,"xi":xi_json,"zeta":zeta_json},"Delta":js(&delta),"Theta":js(&theta),"L":js(&l),"lambda":js(&geo.lambda)}}),
    )
}
fn two_normal(
    original: &[Panel],
    p: &BTreeMap<String, Panel>,
    adj: &graph::Graph,
    blocks: &[Vec<(String, String)>],
) -> Result<Value, String> {
    let x: Vec<_> = p.keys().filter(|v| p[*v].normal == 0).cloned().collect();
    let y: Vec<_> = p.keys().filter(|v| p[*v].normal == 1).cloned().collect();
    let mut records = Vec::new();
    for (i, es) in blocks.iter().enumerate() {
        let (u, v) = &es[0];
        let (s, t) = if p[u].normal == 1 { (u, v) } else { (v, u) };
        records.push(Block {
            id: i,
            edges: es.clone(),
            vertices: vec![],
            bridge: es.len() == 1,
            root: Some(s.clone()),
            host: t.clone(),
            order: ordering::st_order(es, s, t)?,
        });
    }
    let order = ordering::linear_extension(
        p.keys().cloned(),
        &records.iter().map(|b| b.order.clone()).collect::<Vec<_>>(),
    )?;
    let m = adj.values().map(BTreeSet::len).sum::<usize>() / 2;
    let base: BTreeMap<_, _> = y
        .iter()
        .enumerate()
        .map(|(j, y)| (y.clone(), q((100 * (m + 1) * (j + 1)) as i64)))
        .collect();
    let mut zeta = BTreeMap::new();
    let mut entries = Vec::new();
    for y in &y {
        for (r, x) in adj[y].iter().enumerate() {
            let z = &base[y] + q((10 * (r + 1)) as i64);
            zeta.insert((x.clone(), y.clone()), z.clone());
            entries.push((x.clone(), y.clone(), z));
        }
    }
    let gates:Vec<_>=entries.iter().map(|(x,y,z)|json!({"label":x,"box":[iv_json(&[&p[y].support-q(1),&p[y].support+q(1)]),iv_json(&[z-q(1),z+q(1)])],"point":[js(&(&p[y].support+q(1))),js(z)],"side":"+0","strip":false})).collect();
    let routed = routing::route(&gates, None)?;
    let h = thickness(vec![routed.clearance.clone()], p);
    let mut boxes: BTreeMap<String, Vec<Box3>> = p.keys().map(|v| (v.clone(), vec![])).collect();
    let l = x.iter().map(|x| p[x].support.clone()).min().unwrap() - q(2);
    let mut add = |v: &str, r: Rect| {
        boxes
            .get_mut(v)
            .unwrap()
            .push(extrude(&r, p[v].normal, &p[v].support, &h));
    };
    for (x, y, z) in &entries {
        let z = z.clone();
        for (v, other) in [(x, y), (y, x)] {
            let c = p[other].support.clone();
            let early = order.iter().position(|a| a == v) < order.iter().position(|a| a == other);
            let pieces = if early {
                vec![
                    ([-3, 3], [10, 11]),
                    ([-1, 1], [1, 11]),
                    ([-2, -1], [0, 11]),
                    ([1, 2], [0, 11]),
                ]
            } else {
                vec![([-3, 3], [0, 1]), ([-2, -1], [0, 11]), ([1, 2], [0, 11])]
            };
            for (a, b) in pieces {
                add(
                    v,
                    rect(
                        &c + q(a[0]) * &h,
                        &c + q(a[1]) * &h,
                        &z + q(b[0]) * &h,
                        &z + q(b[1]) * &h,
                    ),
                );
            }
            let zz = if early { q(10) * &h } else { q(0) };
            if v == x {
                add(
                    v,
                    rect(
                        c.clone() - (q(3) * h.clone()),
                        c.clone() + frac(3, 5),
                        z.clone() + zz.clone(),
                        (z.clone() + zz.clone()) + h.clone(),
                    ),
                );
                add(
                    v,
                    rect(
                        c.clone() + frac(1, 2),
                        c.clone() + q(1),
                        z.clone() - frac(1, 10),
                        z.clone() + frac(1, 10),
                    ),
                );
            } else {
                add(
                    v,
                    rect(
                        l.clone(),
                        c.clone() + (q(3) * h.clone()),
                        z.clone() + zz.clone(),
                        (z.clone() + zz.clone()) + h.clone(),
                    ),
                );
            }
        }
    }
    for y in &y {
        add(
            y,
            rect(
                l.clone(),
                &l + frac(1, 10),
                &base[y] + q(9),
                &base[y] + q((10 * adj[y].len() + 1) as i64),
            ),
        );
    }
    for (x, rs) in &routed.rectangles {
        for r in rs {
            add(x, r.clone())
        }
    }
    let mut wedges = Vec::new();
    for rec in &records {
        let y = rec.root.as_ref().unwrap();
        let x = &rec.host;
        let a = p[x].support.clone();
        let b = p[y].support.clone();
        let z = zeta[&(x.clone(), y.clone())].clone();
        add(
            y,
            rect(
                a.clone() + (q(2) * h.clone()),
                a.clone() + (q(4) * h.clone()),
                z.clone() + (q(10) * h.clone()),
                z.clone() + (q(15) * h.clone()),
            ),
        );
        for (u, s) in [
            ([1, 2], [0, 18]),
            ([4, 5], [14, 18]),
            ([1, 5], [14, 15]),
            ([1, 5], [17, 18]),
        ] {
            add(
                x,
                rect(
                    &b + q(u[0]) * &h,
                    &b + q(u[1]) * &h,
                    &z + q(s[0]) * &h,
                    &z + q(s[1]) * &h,
                ),
            );
        }
        let id = format!("__key{}", rec.id);
        if p.contains_key(&id) {
            return Err("input label conflicts with a reserved key label".into());
        }
        let centre = z.clone() + (q(16) * h.clone());
        let rs = vec![
            rect(
                a.clone() - h.clone(),
                a.clone() + h.clone(),
                b.clone() + (q(2) * h.clone()),
                b.clone() + (q(4) * h.clone()),
            ),
            rect(
                a.clone() + h.clone(),
                a.clone() + (q(5) * h.clone()),
                b.clone() - h.clone(),
                b.clone() + (q(4) * h.clone()),
            ),
        ];
        wedges.push(json!({"id":id,"normal":2,"support":js(&centre),"host":[y,x],"free_axis":0,"free_sign":1,"type":"two-normal","boxes":rs.iter().map(|r|box_json(&extrude(r,2,&centre,&h))).collect::<Vec<_>>()}));
    }
    let mut parts: Vec<_> = original.iter().map(|v| part(v, &boxes[&v.id])).collect();
    let keys: Vec<_> = wedges
        .iter()
        .map(|w| w["id"].as_str().unwrap().to_string())
        .collect();
    parts.extend(wedges);
    let mut paths: BTreeMap<_, _> = p
        .keys()
        .map(|v| {
            (
                v.clone(),
                vec![
                    segment(2, 1, Some(q(20) * &h)),
                    segment(0, if p[v].normal == 0 { 1 } else { -1 }, None),
                ],
            )
        })
        .collect();
    for k in &keys {
        paths.insert(k.clone(), vec![segment(0, 1, None)]);
    }
    let all: Vec<_> = keys.iter().chain(&order).cloned().collect();
    Ok(
        json!({"h":js(&h),"parts":parts,"keys":keys,"schedule":schedule(&all,&paths),"construction":{"case":"two-normal","blocks":records.iter().map(|b|b.json(true)).collect::<Vec<_>>(),"order":order,"gates":gates,"routes":{"X":routed.json()},"gate_words":{"X":[]},"geometry":{"band_bases":base.iter().map(|(y,b)|(y.clone(),js(b))).collect::<BTreeMap<_,_>>(),"L":js(&l),"zeta":entries.iter().map(|(x,y,z)|json!({"x":x,"y":y,"value":js(z)})).collect::<Vec<_>>()}}}),
    )
}

/// Add the independently checked report and optional input provenance.
pub fn construct_record(frame: &Value) -> Result<Value, String> {
    let mut d = construct(frame)?;
    let mut report = crate::verifier::verify(&d, true, false);
    if report["ok"] != true {
        return Err(format!(
            "constructed design failed verification: {}",
            report["errors"]
        ));
    }
    report.as_object_mut().unwrap().remove("containment");
    report
        .as_object_mut()
        .unwrap()
        .remove("require_containment");
    report["checks"]
        .as_object_mut()
        .unwrap()
        .remove("containment");
    d["verification"] = report;
    if let Some(name) = frame.get("name") {
        d["gallery_id"] = name.clone();
    }
    if let Some(provenance) = frame.get("provenance") {
        d["provenance"] = provenance.clone();
    }
    Ok(d)
}
