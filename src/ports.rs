//! Local rectangular joint menus in reference and manufactured coordinates.
use crate::exact::*;
use crate::graph::Panel;
use serde_json::{json, Value};
use std::collections::BTreeMap;
#[derive(Clone)]
pub struct Cap {
    pub u: Q,
    pub v: Q,
    pub size: Q,
}
pub struct Geometry {
    pub l: Q,
    pub delta: Q,
    pub lambda: Q,
    pub caps: BTreeMap<String, Cap>,
    pub eta: BTreeMap<(String, String), Q>,
    pub xi: BTreeMap<(String, String), Q>,
    pub zeta: BTreeMap<(String, String), Q>,
}
#[derive(Clone)]
pub struct EdgeSpec {
    pub x: Option<String>,
    pub y: Option<String>,
    pub z: Option<String>,
    pub early: String,
    pub root: Option<String>,
    pub wedge: Option<String>,
    pub bridge: bool,
    pub reserved_strip: bool,
}
pub struct Ports {
    pub boxes: BTreeMap<String, Vec<Box3>>,
    pub final_boxes: BTreeMap<String, Vec<Box3>>,
    pub wedges: Vec<Value>,
    pub gates: Vec<Value>,
    pub types: Vec<(Vec<String>, String)>,
}
pub fn rect(a: Q, b: Q, c: Q, d: Q) -> Rect {
    [[a, b], [c, d]]
}
fn scaled(origin: [Q; 2], data: &[[i64; 4]], h: &Q) -> Vec<Rect> {
    data.iter()
        .map(|r| {
            rect(
                &origin[0] + h * q(r[0]),
                &origin[0] + h * q(r[1]),
                &origin[1] + h * q(r[2]),
                &origin[1] + h * q(r[3]),
            )
        })
        .collect()
}
fn frame(a: &Q, b: &Q, h: &Q) -> Vec<Rect> {
    scaled(
        [a.clone(), b.clone()],
        &[
            [-2, -1, -2, 2],
            [1, 2, -2, 2],
            [-2, 2, -2, -1],
            [-2, 2, 1, 2],
        ],
        h,
    )
}
fn solid(n: usize, c: &Q, axes: [usize; 2], r: &Rect, h: &Q) -> Box3 {
    let mut b = std::array::from_fn(|_| [q(0), q(0)]);
    b[n] = [c - h, c + h];
    for (i, iv) in axes.into_iter().zip(r) {
        b[i] = iv.clone();
    }
    b
}
impl Ports {
    fn add(
        &mut self,
        p: &Panel,
        axes: [usize; 2],
        rs: Vec<Rect>,
        h: &Q,
        final_: bool,
    ) -> Result<(), String> {
        let target = if final_ {
            &mut self.final_boxes
        } else {
            &mut self.boxes
        };
        for r in rs {
            if r.iter().any(|iv| iv[0] >= iv[1]) {
                return Err(format!("degenerate local rectangle on {}", p.id));
            }
            target
                .get_mut(&p.id)
                .unwrap()
                .push(solid(p.normal, &p.support, axes, &r, h));
        }
        Ok(())
    }
    fn wedge(
        &mut self,
        id: &str,
        n: usize,
        c: Q,
        axes: [usize; 2],
        rs: Vec<Rect>,
        host: &[String],
        free: usize,
        kind: &str,
        h: &Q,
        final_: bool,
    ) {
        self.wedges.push(json!({"id":id,"normal":n,"support":js(&c),"boxes":rs.iter().map(|r|box_json(&solid(n,&c,axes,r,h))).collect::<Vec<_>>(),"host":host,"free_axis":free,"free_sign":1,"final":final_,"type":kind}));
    }
    fn gate(
        &mut self,
        p: &Panel,
        centre: [Q; 2],
        point: [Q; 2],
        side: &str,
        strip: bool,
        strip_axis: Option<usize>,
        halfwidth: Q,
    ) {
        let mut g = json!({"label":p.id,"axes":(0..3).filter(|a|*a!=p.normal).collect::<Vec<_>>(),"box":centre.iter().map(|t|iv_json(&[t-q(1),t+q(1)])).collect::<Vec<_>>(),"point":point.map(|v|v.to_string()),"side":side,"strip":strip,"halfwidth":js(&halfwidth)});
        if strip {
            g["strip_axis"] = json!(strip_axis)
        }
        self.gates.push(g)
    }
}
pub fn generate(
    p: &BTreeMap<String, Panel>,
    specs: &[EdgeSpec],
    geo: &Geometry,
    half: &Q,
) -> Result<Ports, String> {
    let h = half.clone();
    if h <= q(0) || h >= frac(1, 10000) {
        return Err("local menus require half thickness below 1/10000".into());
    }
    let l = geo.l.clone();
    let delta = geo.delta.clone();
    let f = |t: &Q| {
        if *t <= l {
            &l + &geo.lambda * (t - &l)
        } else {
            t.clone()
        }
    };
    let empty = || p.keys().map(|k| (k.clone(), Vec::new())).collect();
    let mut out = Ports {
        boxes: empty(),
        final_boxes: empty(),
        wedges: vec![],
        gates: vec![],
        types: vec![],
    };
    for e in specs {
        let x = e.x.as_deref();
        let y = e.y.as_deref();
        let z = e.z.as_deref();
        let host: Vec<_> = [x, y, z]
            .into_iter()
            .flatten()
            .map(str::to_string)
            .collect();
        if host.len() != 2 {
            return Err("each port needs two distinct normals".into());
        }
        if let Some(root) = e.root.as_deref() {
            if !host.contains(&root.to_string()) || Some(root) == x {
                return Err("root must be the Y or Z endpoint".into());
            }
            let receiver = host.iter().find(|v| v.as_str() != root).unwrap();
            let un = p[receiver].normal;
            let vn = p[root].normal;
            let qn = 3 - un - vn;
            let alpha = p[receiver].support.clone();
            let beta = p[root].support.clone();
            let gamma = if let (Some(x), Some(y)) = (x, y) {
                geo.zeta[&(x.into(), y.into())].clone()
            } else if let (Some(x), Some(z)) = (x, z) {
                geo.eta[&(z.into(), x.into())].clone()
            } else {
                geo.xi[&(z.unwrap().into(), y.unwrap().into())].clone()
            };
            let kind = format!("{}/{}", ['X', 'Y', 'Z'][vn], ['X', 'Y', 'Z'][un]);
            out.add(
                &p[root],
                [un, qn],
                scaled(
                    [alpha.clone(), gamma.clone()],
                    &[[-3, 6, 21, 22], [-2, -1, 20, 23], [1, 2, 20, 23]],
                    &h,
                ),
                &h,
                false,
            )?;
            out.add(
                &p[receiver],
                [qn, vn],
                scaled(
                    [gamma.clone(), beta.clone()],
                    &[[20, 23, -2, -1], [20, 21, -1, 0], [22, 23, -1, 0]],
                    &h,
                ),
                &h,
                false,
            )?;
            if let Some(wid) = &e.wedge {
                out.add(
                    &p[receiver],
                    [qn, vn],
                    scaled(
                        [gamma.clone(), beta.clone()],
                        &[
                            [22, 30, -2, -1],
                            [29, 30, -2, 4],
                            [32, 33, 0, 4],
                            [29, 33, 0, 1],
                            [29, 33, 3, 4],
                        ],
                        &h,
                    ),
                    &h,
                    false,
                )?;
                out.wedge(
                    wid,
                    vn,
                    beta.clone() + (q(2) * h.clone()),
                    [un, qn],
                    vec![
                        rect(
                            alpha.clone() - h.clone(),
                            alpha.clone() + h.clone(),
                            gamma.clone() + (q(30) * h.clone()),
                            gamma.clone() + (q(32) * h.clone()),
                        ),
                        rect(
                            alpha.clone() + h.clone(),
                            alpha.clone() + (q(8) * h.clone()),
                            gamma.clone() + (q(21) * h.clone()),
                            gamma.clone() + (q(33) * h.clone()),
                        ),
                    ],
                    &host,
                    un,
                    &kind,
                    &h,
                    false,
                );
            }
            if vn == 2 {
                let cap = &geo.caps[root];
                let start = if un == 0 { &cap.u } else { &cap.v } + &cap.size - &h;
                out.add(
                    &p[root],
                    [un, qn],
                    vec![rect(
                        start.clone(),
                        alpha.clone() - (q(2) * h.clone()),
                        gamma.clone() + (q(21) * h.clone()),
                        gamma.clone() + (q(22) * h.clone()),
                    )],
                    &h,
                    false,
                )?;
                out.add(
                    &p[receiver],
                    [qn, vn],
                    vec![
                        rect(
                            gamma.clone() + (q(20) * h.clone()),
                            gamma.clone() + (q(21) * h.clone()),
                            beta.clone() - frac(1, 2),
                            beta.clone() - h.clone(),
                        ),
                        rect(
                            gamma.clone() - frac(1, 10),
                            gamma.clone() + frac(1, 5),
                            beta.clone() - q(1),
                            beta.clone() - frac(9, 20),
                        ),
                    ],
                    &h,
                    false,
                )?;
                out.gate(
                    &p[receiver],
                    [gamma.clone(), beta.clone()],
                    [gamma.clone(), (beta.clone() - q(1))],
                    "-1",
                    false,
                    None,
                    frac(1, 100),
                );
            } else if un == 0 {
                out.add(
                    &p[root],
                    [un, qn],
                    vec![rect(
                        l.clone(),
                        alpha.clone() - (q(2) * h.clone()),
                        gamma.clone() + (q(21) * h.clone()),
                        gamma.clone() + (q(22) * h.clone()),
                    )],
                    &h,
                    false,
                )?;
                out.add(
                    &p[receiver],
                    [qn, vn],
                    vec![
                        rect(
                            gamma.clone() + (q(20) * h.clone()),
                            gamma.clone() + (q(21) * h.clone()),
                            beta.clone() - frac(1, 2),
                            beta.clone() - h.clone(),
                        ),
                        rect(
                            gamma.clone() - frac(1, 10),
                            gamma.clone() + frac(1, 5),
                            beta.clone() - q(1),
                            beta.clone() - frac(9, 20),
                        ),
                    ],
                    &h,
                    false,
                )?;
                out.gate(
                    &p[receiver],
                    [beta.clone(), gamma.clone()],
                    [(beta.clone() - q(1)), gamma.clone()],
                    "-0",
                    true,
                    Some(0),
                    frac(1, 100),
                );
            } else {
                let cap = &geo.caps[receiver];
                let start = &cap.v + &cap.size - &h;
                out.add(
                    &p[root],
                    [qn, un],
                    vec![
                        rect(
                            gamma.clone() + (q(21) * h.clone()),
                            gamma.clone() + (q(22) * h.clone()),
                            alpha.clone() - frac(19, 20),
                            alpha.clone() - (q(2) * h.clone()),
                        ),
                        rect(
                            gamma.clone() - frac(1, 10),
                            gamma.clone() + frac(1, 10),
                            alpha.clone() - q(1),
                            alpha.clone() - frac(9, 10),
                        ),
                    ],
                    &h,
                    false,
                )?;
                out.add(
                    &p[receiver],
                    [qn, vn],
                    vec![rect(
                        gamma.clone() + (q(20) * h.clone()),
                        gamma.clone() + (q(23) * h.clone()),
                        start.clone(),
                        beta.clone() - (frac(3, 2) * h.clone()),
                    )],
                    &h,
                    false,
                )?;
                out.gate(
                    &p[root],
                    [gamma.clone(), alpha.clone()],
                    [gamma.clone(), (alpha.clone() - q(1))],
                    "-1",
                    e.wedge.is_some(),
                    Some(1),
                    frac(1, 20),
                );
            }
            out.types.push((host, kind));
            continue;
        }
        if let (Some(x), Some(y)) = (x, y) {
            let a = p[x].support.clone();
            let b = p[y].support.clone();
            let zz = geo.zeta[&(x.into(), y.into())].clone();
            if e.early == x {
                out.add(
                    &p[x],
                    [1, 2],
                    vec![
                        rect(
                            b.clone() - h.clone(),
                            b.clone() + frac(3, 5),
                            zz.clone() - h.clone(),
                            zz.clone() + h.clone(),
                        ),
                        rect(
                            b.clone() + h.clone(),
                            b.clone() + (q(5) * h.clone()),
                            zz.clone() - (q(2) * h.clone()),
                            zz.clone() + (q(2) * h.clone()),
                        ),
                        rect(
                            b.clone() + frac(1, 2),
                            b.clone() + q(1),
                            zz.clone() - frac(1, 10),
                            zz.clone() + frac(1, 10),
                        ),
                    ],
                    &h,
                    false,
                )?;
                let mut rs = frame(&a, &zz, &h);
                rs.extend(vec![rect(
                    l.clone(),
                    a.clone() - h.clone(),
                    zz.clone() - (h.clone() / q(2)),
                    zz.clone() + (h.clone() / q(2)),
                )]);
                out.add(&p[y], [0, 2], rs, &h, false)?;
            } else {
                out.add(
                    &p[y],
                    [0, 2],
                    vec![
                        rect(
                            a.clone() - frac(3, 5),
                            a.clone() + h.clone(),
                            zz.clone() - h.clone(),
                            zz.clone() + h.clone(),
                        ),
                        rect(
                            a.clone() - (q(5) * h.clone()),
                            a.clone() - h.clone(),
                            zz.clone() - (q(2) * h.clone()),
                            zz.clone() + (q(2) * h.clone()),
                        ),
                        rect(
                            l.clone(),
                            a.clone() - frac(1, 2),
                            zz.clone() - frac(1, 10),
                            zz.clone() + frac(1, 10),
                        ),
                    ],
                    &h,
                    false,
                )?;
                let mut rs = frame(&b, &zz, &h);
                rs.extend(vec![
                    rect(
                        b.clone() + h.clone(),
                        b.clone() + frac(3, 5),
                        zz.clone() - (h.clone() / q(2)),
                        zz.clone() + (h.clone() / q(2)),
                    ),
                    rect(
                        b.clone() + frac(1, 2),
                        b.clone() + q(1),
                        zz.clone() - frac(1, 10),
                        zz.clone() + frac(1, 10),
                    ),
                ]);
                out.add(&p[x], [1, 2], rs, &h, false)?;
            }
            if e.bridge {
                let wid = e.wedge.as_ref().ok_or("bridge needs a wedge")?;
                if e.early != x {
                    return Err("ordinary XY bridge needs early X".into());
                }
                let z0 = zz.clone() - frac(1, 4);
                let y0 = b.clone() - (q(3) * h.clone());
                out.wedge(
                    wid,
                    2,
                    z0.clone(),
                    [0, 1],
                    vec![
                        rect(
                            a.clone() - h.clone(),
                            a.clone() + h.clone(),
                            y0.clone() - h.clone(),
                            y0.clone() + h.clone(),
                        ),
                        rect(
                            a.clone() + h.clone(),
                            a.clone() + (q(8) * h.clone()),
                            y0.clone() - (q(2) * h.clone()),
                            y0.clone() + (q(2) * h.clone()),
                        ),
                    ],
                    &host,
                    0,
                    "XY",
                    &h,
                    false,
                );
                let mut rs = frame(&y0, &z0, &h);
                rs.extend(vec![
                    rect(
                        y0.clone() + h.clone(),
                        b.clone() + (q(8) * h.clone()),
                        z0.clone() - (q(2) * h.clone()),
                        z0.clone() - h.clone(),
                    ),
                    rect(
                        b.clone() + (q(7) * h.clone()),
                        b.clone() + (q(8) * h.clone()),
                        z0.clone() - (q(2) * h.clone()),
                        zz.clone() + h.clone(),
                    ),
                ]);
                out.add(&p[x], [1, 2], rs, &h, false)?;
                out.add(
                    &p[y],
                    [0, 2],
                    vec![
                        rect(
                            a.clone() + h.clone(),
                            a.clone() + (q(6) * h.clone()),
                            z0.clone() - h.clone(),
                            z0.clone() + h.clone(),
                        ),
                        rect(
                            a.clone() + h.clone(),
                            a.clone() + (q(2) * h.clone()),
                            z0.clone() - h.clone(),
                            zz.clone() + (q(2) * h.clone()),
                        ),
                    ],
                    &h,
                    false,
                )?;
            }
            if e.reserved_strip {
                if !e.bridge {
                    return Err("ordinary reserved strip needs an XY bridge".into());
                }
                let w = frac(1, 2000);
                out.add(
                    &p[x],
                    [1, 2],
                    vec![
                        rect(
                            (b.clone() + frac(3, 4)) - w.clone(),
                            (b.clone() + frac(3, 4)) + w.clone(),
                            (zz.clone() + frac(1, 20)) - w.clone(),
                            (zz.clone() + frac(1, 2)) + w.clone(),
                        ),
                        rect(
                            (b.clone() - q(1)) - w.clone(),
                            (b.clone() + frac(3, 4)) + w.clone(),
                            (zz.clone() + frac(1, 2)) - w.clone(),
                            (zz.clone() + frac(1, 2)) + w.clone(),
                        ),
                    ],
                    &h,
                    false,
                )?;
                out.gate(
                    &p[x],
                    [b.clone(), zz.clone()],
                    [((b.clone() - q(1)) - w.clone()), (zz.clone() + frac(1, 2))],
                    "-0",
                    true,
                    Some(0),
                    w.clone() / q(2),
                );
                out.gates.last_mut().unwrap()["box"][0][0] = js(&((b.clone() - q(1)) - w.clone()));
            } else {
                out.gate(
                    &p[x],
                    [b.clone(), zz.clone()],
                    [(b.clone() + q(1)), zz.clone()],
                    "+0",
                    false,
                    None,
                    frac(1, 100),
                );
            }
            out.types
                .push((host, if e.bridge { "XY" } else { "ordinary-XY" }.into()));
        } else if let (Some(x), Some(z)) = (x, z) {
            let a = p[x].support.clone();
            let c = p[z].support.clone();
            let eta = geo.eta[&(z.into(), x.into())].clone();
            let cap = &geo.caps[z];
            let start = &cap.u + &cap.size - &h;
            if e.early == x {
                out.add(
                    &p[z],
                    [0, 1],
                    vec![
                        rect(
                            start.clone(),
                            a.clone() - (q(4) * h.clone()),
                            eta.clone(),
                            eta.clone() + h.clone(),
                        ),
                        rect(
                            a.clone() - (q(5) * h.clone()),
                            a.clone() + (q(3) * h.clone()),
                            eta.clone(),
                            eta.clone() + h.clone(),
                        ),
                        rect(
                            a.clone() - (q(2) * h.clone()),
                            a.clone() - h.clone(),
                            eta.clone(),
                            eta.clone() + (q(11) * h.clone()),
                        ),
                        rect(
                            a.clone() + h.clone(),
                            a.clone() + (q(2) * h.clone()),
                            eta.clone(),
                            eta.clone() + (q(11) * h.clone()),
                        ),
                    ],
                    &h,
                    false,
                )?;
                let mut rs = vec![
                    rect(
                        eta.clone() + (q(10) * h.clone()),
                        eta.clone() + (q(11) * h.clone()),
                        c.clone() - (q(3) * h.clone()),
                        c.clone() + (q(3) * h.clone()),
                    ),
                    rect(
                        eta.clone() + h.clone(),
                        eta.clone() + (q(11) * h.clone()),
                        c.clone() - h.clone(),
                        c.clone() + h.clone(),
                    ),
                    rect(
                        eta.clone(),
                        eta.clone() + (q(11) * h.clone()),
                        c.clone() - (q(2) * h.clone()),
                        c.clone() - h.clone(),
                    ),
                    rect(
                        eta.clone(),
                        eta.clone() + (q(11) * h.clone()),
                        c.clone() + h.clone(),
                        c.clone() + (q(2) * h.clone()),
                    ),
                ];
                if e.bridge {
                    rs.extend(vec![
                        rect(
                            eta.clone() + (q(10) * h.clone()),
                            eta.clone() + (q(11) * h.clone()),
                            c.clone() - (q(5) * h.clone()),
                            c.clone() - (q(2) * h.clone()),
                        ),
                        rect(
                            eta.clone() + (q(10) * h.clone()),
                            eta.clone() + frac(3, 5),
                            c.clone() - (q(5) * h.clone()),
                            c.clone() - (q(4) * h.clone()),
                        ),
                    ])
                } else {
                    rs.extend(vec![rect(
                        eta.clone() + (q(10) * h.clone()),
                        eta.clone() + frac(3, 5),
                        c.clone() - (q(2) * h.clone()),
                        c.clone() - h.clone(),
                    )])
                }
                rs.extend(vec![rect(
                    eta.clone() + frac(1, 2),
                    eta.clone() + q(1),
                    c.clone() - frac(1, 10),
                    c.clone() - h.clone(),
                )]);
                out.add(&p[x], [1, 2], rs, &h, false)?;
            } else {
                out.add(
                    &p[z],
                    [0, 1],
                    vec![
                        rect(
                            a.clone() - frac(3, 5),
                            a.clone() + h.clone(),
                            eta.clone() - h.clone(),
                            eta.clone() + h.clone(),
                        ),
                        rect(
                            a.clone() - (q(5) * h.clone()),
                            a.clone() - h.clone(),
                            eta.clone() - (q(2) * h.clone()),
                            eta.clone() + (q(2) * h.clone()),
                        ),
                        rect(
                            start.clone(),
                            a.clone() - frac(1, 2),
                            eta.clone() - frac(1, 10),
                            eta.clone() + frac(1, 10),
                        ),
                    ],
                    &h,
                    false,
                )?;
                let mut rs = frame(&eta, &c, &h);
                rs.extend(vec![
                    rect(
                        eta.clone() + h.clone(),
                        eta.clone() + frac(3, 5),
                        c.clone() - (h.clone() / q(2)),
                        c.clone() + (h.clone() / q(2)),
                    ),
                    rect(
                        eta.clone() + frac(1, 2),
                        eta.clone() + q(1),
                        c.clone() - frac(1, 10),
                        c.clone() + frac(1, 10),
                    ),
                ]);
                out.add(&p[x], [1, 2], rs, &h, false)?;
            }
            if e.bridge {
                let wid = e.wedge.as_ref().ok_or("bridge needs a wedge")?;
                if e.early != x {
                    return Err("ordinary XZ bridge needs early X".into());
                }
                let w0 = eta.clone() + (q(40) * h.clone());
                let chi = a.clone() - (q(5) * h.clone());
                out.wedge(
                    wid,
                    1,
                    w0.clone(),
                    [0, 2],
                    vec![
                        rect(
                            chi.clone() + (q(10) * h.clone()),
                            chi.clone() + (q(11) * h.clone()),
                            c.clone() - (q(3) * h.clone()),
                            c.clone() + (q(3) * h.clone()),
                        ),
                        rect(
                            chi.clone() + h.clone(),
                            chi.clone() + (q(11) * h.clone()),
                            c.clone() - h.clone(),
                            c.clone() + h.clone(),
                        ),
                        rect(
                            chi.clone(),
                            chi.clone() + (q(11) * h.clone()),
                            c.clone() - (q(2) * h.clone()),
                            c.clone() - h.clone(),
                        ),
                        rect(
                            chi.clone(),
                            chi.clone() + (q(11) * h.clone()),
                            c.clone() + h.clone(),
                            c.clone() + (q(2) * h.clone()),
                        ),
                    ],
                    &host,
                    0,
                    "XZ",
                    &h,
                    false,
                );
                out.add(
                    &p[z],
                    [0, 1],
                    vec![
                        rect(
                            chi.clone(),
                            chi.clone() + h.clone(),
                            eta.clone(),
                            w0.clone() + (q(3) * h.clone()),
                        ),
                        rect(
                            chi.clone(),
                            chi.clone() + (q(9) * h.clone()),
                            w0.clone() - (q(2) * h.clone()),
                            w0.clone() - h.clone(),
                        ),
                        rect(
                            chi.clone(),
                            chi.clone() + (q(9) * h.clone()),
                            w0.clone() + h.clone(),
                            w0.clone() + (q(2) * h.clone()),
                        ),
                    ],
                    &h,
                    false,
                )?;
                out.add(
                    &p[x],
                    [1, 2],
                    vec![rect(
                        eta.clone() + (q(10) * h.clone()),
                        w0.clone() - h.clone(),
                        c.clone() + h.clone(),
                        c.clone() + (q(2) * h.clone()),
                    )],
                    &h,
                    false,
                )?;
            }
            out.gate(
                &p[x],
                [eta.clone(), c.clone()],
                [(eta.clone() + q(1)), (c.clone() - frac(1, 20))],
                "+0",
                false,
                None,
                frac(1, 100),
            );
            out.types
                .push((host, if e.bridge { "XZ" } else { "ordinary-XZ" }.into()));
        } else {
            let y = y.unwrap();
            let z = z.unwrap();
            let b = p[y].support.clone();
            let c = p[z].support.clone();
            let xi = geo.xi[&(z.into(), y.into())].clone();
            let cap = &geo.caps[z];
            let start = &cap.v + &cap.size - &h;
            let mut zr = vec![
                rect(
                    xi.clone(),
                    xi.clone() + h.clone(),
                    start.clone(),
                    b.clone() - (q(4) * h.clone()),
                ),
                rect(
                    xi.clone(),
                    xi.clone() + h.clone(),
                    b.clone() - (q(5) * h.clone()),
                    b.clone() + (q(3) * h.clone()),
                ),
                rect(
                    xi.clone(),
                    xi.clone() + (q(11) * h.clone()),
                    b.clone() - (q(2) * h.clone()),
                    b.clone() - h.clone(),
                ),
                rect(
                    xi.clone(),
                    xi.clone() + (q(11) * h.clone()),
                    b.clone() + h.clone(),
                    b.clone() + (q(2) * h.clone()),
                ),
            ];
            let mut yr = vec![
                rect(
                    xi.clone() + (q(10) * h.clone()),
                    xi.clone() + (q(11) * h.clone()),
                    c.clone() - (q(3) * h.clone()),
                    c.clone() + (q(3) * h.clone()),
                ),
                rect(
                    xi.clone() + h.clone(),
                    xi.clone() + (q(11) * h.clone()),
                    c.clone() - h.clone(),
                    c.clone() + h.clone(),
                ),
                rect(
                    xi.clone(),
                    xi.clone() + (q(11) * h.clone()),
                    c.clone() - (q(2) * h.clone()),
                    c.clone() - h.clone(),
                ),
                rect(
                    xi.clone(),
                    xi.clone() + (q(11) * h.clone()),
                    c.clone() + h.clone(),
                    c.clone() + (q(2) * h.clone()),
                ),
            ];
            if e.early == y {
                for r in zr.iter_mut().chain(&mut yr) {
                    r[0] = [q(2) * &xi - &r[0][1], q(2) * &xi - &r[0][0]];
                }
                yr.extend(vec![rect(
                    xi.clone() - frac(3, 5),
                    xi.clone() - (q(10) * h.clone()),
                    c.clone() - (q(2) * h.clone()),
                    c.clone() - h.clone(),
                )]);
            } else {
                yr.extend(vec![rect(
                    xi.clone() - frac(3, 5),
                    xi.clone() + (q(11) * h.clone()),
                    c.clone() - (q(2) * h.clone()),
                    c.clone() - h.clone(),
                )]);
            }
            yr.extend(vec![rect(
                xi.clone() - q(1),
                xi.clone() - frac(1, 2),
                c.clone() - frac(1, 10),
                c.clone() - h.clone(),
            )]);
            out.add(&p[z], [0, 1], zr, &h, false)?;
            out.add(&p[y], [0, 2], yr, &h, false)?;
            if e.bridge {
                let wid = e.wedge.as_ref().ok_or("bridge needs a wedge")?;
                if e.early != z {
                    return Err("ordinary YZ bridge needs early Z".into());
                }
                let ell = f(&xi);
                let s = delta.clone() / q(12);
                let x0 = ell.clone() + (q(16) * s.clone());
                let x1 = (x0.clone() + delta.clone()) + (q(4) * h.clone());
                out.wedge(
                    wid,
                    0,
                    x0.clone(),
                    [1, 2],
                    vec![
                        rect(
                            b.clone() - h.clone(),
                            b.clone() + h.clone(),
                            c.clone() - h.clone(),
                            c.clone() + h.clone(),
                        ),
                        rect(
                            b.clone() + h.clone(),
                            b.clone() + (q(8) * h.clone()),
                            c.clone() - (q(2) * h.clone()),
                            c.clone() + (q(2) * h.clone()),
                        ),
                    ],
                    &host,
                    1,
                    "YZ",
                    &h,
                    true,
                );
                let mut rs = frame(&x0, &c, &h);
                rs.extend(vec![
                    rect(
                        x0.clone() + h.clone(),
                        x0.clone() + (q(2) * h.clone()),
                        c.clone() - frac(1, 4),
                        c.clone() - h.clone(),
                    ),
                    rect(
                        ell.clone() + (frac(41, 4) * s.clone()),
                        ell.clone() + (frac(21, 2) * s.clone()),
                        c.clone() - frac(1, 4),
                        c.clone() - h.clone(),
                    ),
                    rect(
                        ell.clone() + (frac(41, 4) * s.clone()),
                        x0.clone() + (q(2) * h.clone()),
                        c.clone() - frac(1, 4),
                        c.clone() - frac(6, 25),
                    ),
                ]);
                out.add(&p[y], [0, 2], rs, &h, true)?;
                out.add(
                    &p[z],
                    [0, 1],
                    vec![
                        rect(
                            ell.clone(),
                            x1.clone() + (q(2) * h.clone()),
                            b.clone() - (q(4) * h.clone()),
                            b.clone() - (q(3) * h.clone()),
                        ),
                        rect(
                            x1.clone(),
                            x1.clone() + (q(2) * h.clone()),
                            b.clone() - (q(4) * h.clone()),
                            b.clone() + (q(6) * h.clone()),
                        ),
                        rect(
                            x0.clone() + h.clone(),
                            x1.clone() + (q(2) * h.clone()),
                            b.clone() + (q(4) * h.clone()),
                            b.clone() + (q(6) * h.clone()),
                        ),
                    ],
                    &h,
                    true,
                )?;
            }
            out.gate(
                &p[y],
                [xi.clone(), c.clone()],
                [(xi.clone() - q(1)), (c.clone() - frac(1, 20))],
                "-0",
                false,
                None,
                frac(1, 100),
            );
            out.types
                .push((host, if e.bridge { "YZ" } else { "ordinary-YZ" }.into()));
        }
    }
    Ok(out)
}
