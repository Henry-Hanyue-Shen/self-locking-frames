//! Exterior-port construction for paired cyclic frames.
use crate::{
    catalogue_geometry,
    exact::*,
    graph::{self, Panel},
    solid,
};
use serde_json::{json, Value};
use std::collections::BTreeMap;
fn cut(rs: &mut Vec<Rect>, holes: &[Rect]) {
    *rs = solid::grid_profile(rs, holes).0;
}
fn ring(rs: &mut Vec<Rect>, a: Rect, b: Rect) {
    rs.extend(solid::grid_profile(&[a], &[b]).0);
}
fn canonical(p: &[Panel], epsilon: &Q) -> Result<(Vec<Vec<Rect>>, Value, [usize; 6]), String> {
    let byaxis: Vec<Vec<usize>> = (0..3)
        .map(|a| {
            let mut v: Vec<_> = (0..p.len()).filter(|&i| p[i].normal == a).collect();
            v.sort_by_key(|&i| p[i].support.clone());
            v
        })
        .collect();
    if byaxis.iter().any(|v| v.len() != 2) {
        return Err("cyclic frames require two panels per normal".into());
    }
    let [a, b, c, d, e, f] = [
        byaxis[0][0],
        byaxis[0][1],
        byaxis[1][0],
        byaxis[1][1],
        byaxis[2][0],
        byaxis[2][1],
    ];
    let (x0, x1, y0, y1, z0, z1) = (
        p[a].support.clone(),
        p[b].support.clone(),
        p[c].support.clone(),
        p[d].support.clone(),
        p[e].support.clone(),
        p[f].support.clone(),
    );
    let [yl, yu] = p[a].bounds[1].clone();
    let [zl, zu] = p[c].bounds[2].clone();
    let [xl, xu] = p[e].bounds[0].clone();
    if !(xl < x0
        && x0 < x1
        && x1 < xu
        && yl < y0
        && y0 < y1
        && y1 < yu
        && zl < z0
        && z0 < z1
        && z1 < zu)
    {
        return Err("strict cyclic overhangs required".into());
    }
    for v in [a, b] {
        if p[v].bounds[1] != [yl.clone(), yu.clone()] || p[v].bounds[2] != [z0.clone(), z1.clone()]
        {
            return Err("unequal first panel pair".into());
        }
    }
    for v in [c, d] {
        if p[v].bounds[0] != [x0.clone(), x1.clone()] || p[v].bounds[2] != [zl.clone(), zu.clone()]
        {
            return Err("unequal second panel pair".into());
        }
    }
    for v in [e, f] {
        if p[v].bounds[0] != [xl.clone(), xu.clone()] || p[v].bounds[1] != [y0.clone(), y1.clone()]
        {
            return Err("unequal third panel pair".into());
        }
    }
    let h = epsilon / q(2);
    let tx = (x0.clone() + x1.clone()) / q(2);
    let sy = yl.clone() - (q(10) * h.clone());
    let tz = zl.clone() - (q(10) * h.clone());
    let zm = (z0.clone() + z1.clone()) / q(2);
    let ym = (y0.clone() + y1.clone()) / q(2);
    let mut rs = vec![Vec::new(); p.len()];
    for v in [a, b] {
        rs[v].push([[yl.clone(), yu.clone()], [z0.clone(), z1.clone()]]);
        let holes: Vec<_> = [z0.clone(), z1.clone()]
            .into_iter()
            .map(|z| {
                [
                    [
                        (y0.clone() - (q(2) * h.clone())),
                        (y1.clone() + (q(2) * h.clone())),
                    ],
                    [
                        (z.clone() - (q(2) * h.clone())),
                        (z.clone() + (q(2) * h.clone())),
                    ],
                ]
            })
            .collect();
        cut(&mut rs[v], &holes);
    }
    cut(
        &mut rs[a],
        &[
            [
                [(y0.clone() - h.clone()), (y0.clone() + h.clone())],
                [(zm.clone() - h.clone()), (zm.clone() + h.clone())],
            ],
            [
                [(y1.clone() - h.clone()), (y1.clone() + h.clone())],
                [(zm.clone() - h.clone()), (zm.clone() + h.clone())],
            ],
        ],
    );
    for z in [z0.clone(), z1.clone()] {
        ring(
            &mut rs[a],
            [
                [
                    (sy.clone() - (q(2) * h.clone())),
                    (sy.clone() + (q(2) * h.clone())),
                ],
                [
                    (z.clone() - (q(2) * h.clone())),
                    (z.clone() + (q(2) * h.clone())),
                ],
            ],
            [
                [(sy.clone() - h.clone()), (sy.clone() + h.clone())],
                [(z.clone() - h.clone()), (z.clone() + h.clone())],
            ],
        );
        let bridge = if z == z0 {
            [(z.clone() + h.clone()), (z.clone() + (q(2) * h.clone()))]
        } else {
            [(z.clone() - (q(2) * h.clone())), (z.clone() - h.clone())]
        };
        rs[a].push([
            [(sy.clone() - (q(2) * h.clone())), (yl.clone() + h.clone())],
            bridge,
        ]);
    }
    for v in [c, d] {
        rs[v].push([[x0.clone(), x1.clone()], [zl.clone(), zu.clone()]]);
        let holes: Vec<_> = [x0.clone(), x1.clone()]
            .into_iter()
            .map(|x| {
                [
                    [
                        (x.clone() - (q(2) * h.clone())),
                        (x.clone() + (q(2) * h.clone())),
                    ],
                    [
                        (z0.clone() - (q(2) * h.clone())),
                        (z1.clone() + (q(2) * h.clone())),
                    ],
                ]
            })
            .collect();
        cut(&mut rs[v], &holes);
        rs[v].push([
            [x0.clone(), (x0.clone() + (q(2) * h.clone()))],
            [(zm.clone() - h.clone()), (zm.clone() + h.clone())],
        ]);
        rs[v].push([
            [(x0.clone() + h.clone()), (x0.clone() + (q(2) * h.clone()))],
            [
                (zm.clone() - (q(2) * h.clone())),
                (zm.clone() + (q(2) * h.clone())),
            ],
        ]);
        ring(
            &mut rs[v],
            [
                [
                    (x1.clone() - (q(2) * h.clone())),
                    (x1.clone() + (q(2) * h.clone())),
                ],
                [
                    (tz.clone() - (q(2) * h.clone())),
                    (tz.clone() + (q(2) * h.clone())),
                ],
            ],
            [
                [(x1.clone() - h.clone()), (x1.clone() + h.clone())],
                [(tz.clone() - h.clone()), (tz.clone() + h.clone())],
            ],
        );
        rs[v].push([
            [(x1.clone() - (q(2) * h.clone())), (x1.clone() - h.clone())],
            [(tz.clone() - (q(2) * h.clone())), (zl.clone() + h.clone())],
        ]);
    }
    for v in [c, d] {
        let holes: Vec<_> = [z0.clone(), z1.clone()]
            .into_iter()
            .map(|z| {
                [
                    if v == c {
                        [(x0.clone() - h.clone()), (tx.clone() + h.clone())]
                    } else {
                        [(tx.clone() - h.clone()), (tx.clone() + h.clone())]
                    },
                    [(z.clone() - h.clone()), (z.clone() + h.clone())],
                ]
            })
            .collect();
        cut(&mut rs[v], &holes);
    }
    for (y, sign) in [(y0.clone(), -1), (y1.clone(), 1)] {
        let peg = if sign < 0 {
            [y.clone(), (y.clone() + (q(2) * h.clone()))]
        } else {
            [(y.clone() - (q(2) * h.clone())), y.clone()]
        };
        let shoulder = if sign < 0 {
            [(y.clone() + h.clone()), (y.clone() + (q(2) * h.clone()))]
        } else {
            [(y.clone() - (q(2) * h.clone())), (y.clone() - h.clone())]
        };
        let lane = if sign < 0 {
            y.clone() + (q(3) * h.clone())
        } else {
            y.clone() - (q(3) * h.clone())
        };
        let arm = if sign < 0 {
            [y.clone(), (y.clone() + (q(4) * h.clone()))]
        } else {
            [(y.clone() - (q(4) * h.clone())), y.clone()]
        };
        rs[b].extend([
            [peg, [(tz.clone() - h.clone()), (tz.clone() + h.clone())]],
            [
                shoulder,
                [
                    (tz.clone() - (q(2) * h.clone())),
                    (tz.clone() + (q(2) * h.clone())),
                ],
            ],
            [arm, [(tz.clone() - h.clone()), (tz.clone() + h.clone())]],
            [
                [(lane.clone() - h.clone()), (lane.clone() + h.clone())],
                [(tz.clone() - h.clone()), (z0.clone() + (q(3) * h.clone()))],
            ],
        ]);
    }
    for (v, z) in [(e, z0.clone()), (f, z1.clone())] {
        rs[v].push([[xl.clone(), xu.clone()], [y0.clone(), y1.clone()]]);
        cut(
            &mut rs[v],
            &[
                [
                    [
                        (x0.clone() - (q(2) * h.clone())),
                        (x1.clone() + (q(2) * h.clone())),
                    ],
                    [(y0.clone() - (q(2) * h.clone())), (y0.clone() + h.clone())],
                ],
                [
                    [
                        (x0.clone() - (q(2) * h.clone())),
                        (x1.clone() + (q(2) * h.clone())),
                    ],
                    [(y1.clone() - h.clone()), (y1.clone() + (q(2) * h.clone()))],
                ],
            ],
        );
        rs[v].extend([
            [
                [x0.clone(), (x0.clone() + (q(2) * h.clone()))],
                [(sy.clone() - h.clone()), (sy.clone() + h.clone())],
            ],
            [
                [(x0.clone() + h.clone()), (x0.clone() + (q(2) * h.clone()))],
                [
                    (sy.clone() - (q(2) * h.clone())),
                    (sy.clone() + (q(2) * h.clone())),
                ],
            ],
            [
                [(x0.clone() + h.clone()), (tx.clone() + h.clone())],
                [(sy.clone() - h.clone()), (sy.clone() + h.clone())],
            ],
            [
                [(tx.clone() - h.clone()), (tx.clone() + h.clone())],
                [(sy.clone() - h.clone()), (y0.clone() + (q(3) * h.clone()))],
            ],
            [
                [(tx.clone() - h.clone()), (tx.clone() + h.clone())],
                [(y1.clone() - (q(2) * h.clone())), (y1.clone() + h.clone())],
            ],
        ]);
        cut(
            &mut rs[v],
            &[[
                [(x1.clone() - h.clone()), (x1.clone() + h.clone())],
                [(ym.clone() - h.clone()), (ym.clone() + h.clone())],
            ]],
        );
        if v == e {
            cut(
                &mut rs[v],
                &[
                    [
                        [(x1.clone() - h.clone()), (x1.clone() + h.clone())],
                        [(y0.clone() - h.clone()), (y0.clone() + (q(4) * h.clone()))],
                    ],
                    [
                        [(x1.clone() - h.clone()), (x1.clone() + h.clone())],
                        [(y1.clone() - (q(4) * h.clone())), (y1.clone() + h.clone())],
                    ],
                ],
            );
        }
        let peg = if v == e {
            [z.clone(), (z.clone() + (q(2) * h.clone()))]
        } else {
            [(z.clone() - (q(2) * h.clone())), z.clone()]
        };
        let shoulder = if v == e {
            [(z.clone() + h.clone()), (z.clone() + (q(2) * h.clone()))]
        } else {
            [(z.clone() - (q(2) * h.clone())), (z.clone() - h.clone())]
        };
        rs[b].push([[(ym.clone() - h.clone()), (ym.clone() + h.clone())], peg]);
        rs[b].push([
            [
                (ym.clone() - (q(2) * h.clone())),
                (ym.clone() + (q(2) * h.clone())),
            ],
            shoulder,
        ]);
    }
    Ok((
        rs,
        json!({"x_mid":js(&tx),"y_exterior":js(&sy),"z_exterior":js(&tz)}),
        [a, b, c, d, e, f],
    ))
}
/// Construct the cyclic profiles and their separate exterior key at the requested thickness.
/// Acceptance is decided by the complete exact verifier after finishing.
pub fn build(frame: &Value, source: &Value) -> Result<Value, String> {
    let input = graph::panels(frame)?;
    let epsilon = parse(&source["validations"]["local_masks"]["epsilon"])?;
    if epsilon <= q(0) {
        return Err("thickness must be positive".into());
    }
    for axes in [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ] {
        let p: Vec<_> = input
            .iter()
            .map(|v| Panel {
                id: v.id.clone(),
                normal: axes.iter().position(|a| *a == v.normal).unwrap(),
                support: v.support.clone(),
                bounds: std::array::from_fn(|a| v.bounds[axes[a]].clone()),
            })
            .collect();
        let Ok((profiles, ports, [a, b, c, d, e, f])) = canonical(&p, &epsilon) else {
            continue;
        };
        let mut boxes: BTreeMap<String, Vec<Box3>> = p
            .iter()
            .enumerate()
            .map(|(i, v)| {
                (
                    v.id.clone(),
                    profiles[i]
                        .iter()
                        .map(|r| extrude(r, v.normal, &v.support, &(&epsilon / q(2))))
                        .collect(),
                )
            })
            .collect();
        let x0 = p[a].support.clone();
        let y0 = p[c].support.clone();
        let zmid = (&p[a].bounds[2][0] + &p[a].bounds[2][1]) / q(2);
        let ztop = p.iter().map(|v| v.bounds[2][1].clone()).max().unwrap();
        let site = &ztop + q(4) * &epsilon;
        let origin = [x0.clone(), y0.clone(), site.clone()];
        let key = "__key1";
        for (name, gadget) in [
            (p[a].id.as_str(), "tuskMortise"),
            (p[c].id.as_str(), "tuskTenon"),
            (key, "tuskPin"),
        ] {
            boxes
                .entry(name.to_owned())
                .or_default()
                .extend(catalogue_geometry::placed_gadget(
                    gadget,
                    [1, 0, 2],
                    [1, 1, 1],
                    &origin,
                    &epsilon,
                ));
        }
        boxes.get_mut(&p[a].id).unwrap().push(extrude(
            &[
                [
                    (y0.clone() - (frac(5, 2) * epsilon.clone())),
                    (y0.clone() - (q(2) * epsilon.clone())),
                ],
                [zmid.clone(), site.clone()],
            ],
            0,
            &x0,
            &(&epsilon / q(2)),
        ));
        boxes.get_mut(&p[c].id).unwrap().push(extrude(
            &[
                [
                    (x0.clone() + epsilon.clone()),
                    (x0.clone() + (q(2) * epsilon.clone())),
                ],
                [(ztop.clone() - epsilon.clone()), site.clone()],
            ],
            1,
            &y0,
            &(&epsilon / q(2)),
        ));
        // Restore the input axes before serializing the solids and motion rays.
        for bs in boxes.values_mut() {
            for bx in bs {
                let before = bx.clone();
                for i in 0..3 {
                    bx[axes[i]] = before[i].clone();
                }
            }
        }
        let mut out = source.clone();
        out["profiles"] = json!({});
        for v in &input {
            out["profiles"][&v.id] = json!({"normal":v.normal,"centre":js(&v.support)});
        }
        out["profiles"][key] = json!({"normal":axes[2],"centre":js(&site)});
        let ray = |axis: usize, sign: i32| {
            format!(
                "{}{}",
                if sign > 0 { "+" } else { "-" },
                ["x", "y", "z"][axes[axis]]
            )
        };
        out["pins"] = json!([{"name":key,"tenon":p[c].id,"mortise":p[a].id,"axis":axes[1],"pull":ray(1,1),"ut":axes[0]*2,"site":js(&site)}]);
        out["keys"] = json!([key]);
        let mut tree = json!({"parts":[p[b].id],"leaf":p[b].id});
        for (v, axis, sign) in [(a, 0, -1), (c, 1, -1), (d, 1, 1), (e, 2, -1), (f, 2, 1)]
            .into_iter()
            .rev()
        {
            let mut parts = vec![json!(p[v].id)];
            parts.extend(arr(&tree["parts"])?.iter().cloned());
            tree = json!({"parts":parts,"moving":[p[v].id],"stationary":tree["parts"],"dir":ray(axis,sign),"left":{"parts":[p[v].id],"leaf":p[v].id},"right":tree});
        }
        out["release_tree"] = tree;
        out["part_order"] = json!(boxes.keys().cloned().collect::<Vec<_>>());
        solid::put_solids(&mut out, &boxes)?;
        out["repair_method"] = json!({"construction":"cyclic overhang exterior ports with separate exterior tusk key","port_parameters":ports,"key_site":js(&site),"constructor_conservative_thickness_gate_used":false,"acceptance":"unmodified exact current checker at the requested thickness"});
        return Ok(out);
    }
    Err("not a paired six-panel strict cyclic-overhang frame".into())
}
