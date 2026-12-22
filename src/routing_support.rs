use crate::exact::*;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

pub type Point = [Q; 2];
#[derive(Clone)]
pub struct Gate {
    pub label: String,
    pub rect: Rect,
    pub point: Point,
    pub side: String,
    pub strip: bool,
    pub tier: Option<String>,
    pub width: Q,
}
impl Gate {
    pub fn parse(v: &Value) -> Result<Self, String> {
        let raw = arr(&v["box"])?;
        let point = arr(&v["point"])?;
        if raw.len() != 2 || point.len() != 2 {
            return Err("gate needs two coordinates".into());
        }
        Ok(Self {
            label: label(&v["label"])?,
            rect: [interval(&raw[0], false)?, interval(&raw[1], false)?],
            point: [parse(&point[0])?, parse(&point[1])?],
            side: label(&v["side"])?,
            strip: v["strip"].as_bool().unwrap_or(false),
            tier: v["tier"].as_str().map(str::to_string),
            width: match v.get("half_width").or_else(|| v.get("halfwidth")) {
                Some(w) => parse(w)?,
                None => frac(1, 100),
            },
        })
    }
}
pub fn touch2(a: &Rect, b: &Rect) -> bool {
    (0..2).all(|i| a[i][0] <= b[i][1] && b[i][0] <= a[i][1])
}
pub fn segment_box(a: &Point, b: &Point) -> Rect {
    std::array::from_fn(|i| {
        [
            a[i].clone().min(b[i].clone()),
            a[i].clone().max(b[i].clone()),
        ]
    })
}
pub fn simplify(points: Vec<Point>) -> Vec<Point> {
    let mut out: Vec<Point> = Vec::new();
    for p in points {
        if out.last() == Some(&p) {
            continue;
        }
        while out.len() >= 2 {
            let a = &out[out.len() - 2];
            let b = &out[out.len() - 1];
            if !((a[0] == b[0] && b[0] == p[0]) || (a[1] == b[1] && b[1] == p[1])) {
                break;
            }
            let axis = usize::from(a[0] == b[0]);
            if (&b[axis] - &a[axis]) * (&p[axis] - &b[axis]) <= q(0) {
                break;
            }
            out.pop();
        }
        out.push(p)
    }
    out
}
fn coordinate_gap(cuts: &[BTreeSet<Q>; 2], mut values: Vec<Q>) -> Q {
    for set in cuts {
        let c: Vec<_> = set.iter().collect();
        values.extend(c.windows(2).map(|w| w[1] - w[0]));
    }
    values.into_iter().filter(|x| *x > q(0)).min().unwrap()
}
pub struct Leads {
    pub paths: Vec<Vec<Point>>,
    pub slots: Vec<Q>,
    pub bus: Q,
    pub bottom: Q,
    pub width: Q,
    pub rho: Q,
    pub segments: usize,
}
pub fn build_leads(gs: &[Gate], obs: &[Rect], domain: &Rect) -> Result<Leads, String> {
    let n = gs.len();
    let tiers: Vec<_> = if gs.iter().all(|g| g.tier.is_none()) {
        vec!["band"; n]
    } else {
        gs.iter().map(|g| g.tier.as_deref().unwrap_or("")).collect()
    };
    if tiers.iter().any(|t| !matches!(*t, "cap" | "band")) {
        return Err("every gate tier must be cap or band".into());
    }
    let caps: Vec<_> = (0..n).filter(|i| tiers[*i] == "cap").collect();
    let bands: Vec<_> = (0..n).filter(|i| tiers[*i] == "band").collect();
    for (indices, axis) in [(&caps, 0), (&bands, 1)] {
        for (i, a) in indices.iter().enumerate() {
            for b in &indices[i + 1..] {
                if !(obs[*a][axis][1] < obs[*b][axis][0] || obs[*b][axis][1] < obs[*a][axis][0]) {
                    return Err("gate protection sectors overlap".into());
                }
            }
        }
    }
    if !caps.is_empty()
        && !bands.is_empty()
        && caps.iter().map(|i| &obs[*i][0][1]).max() >= bands.iter().map(|i| &obs[*i][0][0]).min()
    {
        return Err("cap sectors must lie left of bands".into());
    }
    for (i, g) in gs.iter().enumerate() {
        if !["+0", "-0", "+1", "-1"].contains(&g.side.as_str()) {
            return Err("unknown gate side".into());
        }
        let axis = (g.side.as_bytes()[1] - b'0') as usize;
        let high = usize::from(g.side.starts_with('+'));
        if g.point[axis] != obs[i][axis][high]
            || !(obs[i][1 - axis][0] < g.point[1 - axis] && g.point[1 - axis] < obs[i][1 - axis][1])
        {
            return Err("gate must lie inside its obstacle face".into());
        }
        if !(0..2).all(|k| domain[k][0] <= obs[i][k][0] && obs[i][k][1] <= domain[k][1]) {
            return Err("obstacle exceeds routing domain".into());
        }
    }
    let mut coordinates: [BTreeSet<Q>; 2] =
        std::array::from_fn(|k| domain[k].clone().into_iter().collect());
    for (i, g) in gs.iter().enumerate() {
        for k in 0..2 {
            coordinates[k].extend(obs[i][k].clone());
            coordinates[k].insert(g.point[k].clone());
        }
    }
    let mut eps = coordinate_gap(&coordinates, vec![q(1)]) / q(1000);
    let min_y = obs.iter().map(|b| b[1][0].clone()).min().unwrap();
    let depth = &min_y - &domain[1][0];
    if depth <= q(0) {
        return Err("a free bus band is required".into());
    }
    let bus = &domain[1][0] + &depth * frac(2, 3);
    let bottom = &domain[1][0] + &depth / q(3);
    if &min_y - &bus <= eps {
        eps = (&min_y - &bus) / q(1000)
    }
    let mut slots = vec![q(0); n];
    if !bands.is_empty() {
        let wall = caps
            .iter()
            .map(|i| obs[*i][0][1].clone())
            .max()
            .unwrap_or_else(|| domain[0][0].clone());
        let left = bands.iter().map(|i| obs[*i][0][0].clone()).min().unwrap();
        if wall >= left {
            return Err("no free band slot interval".into());
        }
        let lo = &wall + (&left - &wall) / q(3);
        let hi = &wall + (&left - &wall) * frac(2, 3);
        let mut order = bands.clone();
        order.sort_by(|i, j| obs[*j][1][0].cmp(&obs[*i][1][0]));
        for (rank, i) in order.iter().enumerate() {
            slots[*i] = &lo + (&hi - &lo) * frac((rank + 1) as i64, (order.len() + 1) as i64);
        }
    }
    let mut paths = Vec::new();
    for (i, g) in gs.iter().enumerate() {
        let p = g.point.clone();
        let b = &obs[i];
        let s = &g.side;
        let points = if tiers[i] == "cap" {
            match s.as_str() {
                "+0" | "-0" => {
                    slots[i] = &p[0] + if s == "+0" { eps.clone() } else { -eps.clone() };
                    vec![
                        p.clone(),
                        [slots[i].clone(), p[1].clone()],
                        [slots[i].clone(), bus.clone()],
                    ]
                }
                "-1" => {
                    slots[i] = p[0].clone();
                    vec![p.clone(), [slots[i].clone(), bus.clone()]]
                }
                _ => {
                    slots[i] = &b[0][0] - &eps;
                    vec![
                        p.clone(),
                        [p[0].clone(), &p[1] + &eps],
                        [slots[i].clone(), &p[1] + &eps],
                        [slots[i].clone(), bus.clone()],
                    ]
                }
            }
        } else {
            match s.as_str() {
                "-0" => vec![
                    p.clone(),
                    [slots[i].clone(), p[1].clone()],
                    [slots[i].clone(), bus.clone()],
                ],
                "+0" => {
                    let outside = &b[0][1] + &eps;
                    let below = &b[1][0] - &eps;
                    vec![
                        p.clone(),
                        [outside.clone(), p[1].clone()],
                        [outside, below.clone()],
                        [slots[i].clone(), below],
                        [slots[i].clone(), bus.clone()],
                    ]
                }
                "-1" => {
                    let below = &b[1][0] - &eps;
                    vec![
                        p.clone(),
                        [p[0].clone(), below.clone()],
                        [slots[i].clone(), below],
                        [slots[i].clone(), bus.clone()],
                    ]
                }
                _ => {
                    let above = &b[1][1] + &eps;
                    vec![
                        p.clone(),
                        [p[0].clone(), above.clone()],
                        [slots[i].clone(), above],
                        [slots[i].clone(), bus.clone()],
                    ]
                }
            }
        };
        paths.push(simplify(points));
    }
    let segments: Vec<Vec<_>> = paths
        .iter()
        .map(|p| p.windows(2).map(|w| segment_box(&w[0], &w[1])).collect())
        .collect();
    for (i, path) in paths.iter().enumerate() {
        for (idx, p) in path.iter().enumerate() {
            if !(0..2).all(|k| domain[k][0] < p[k] && p[k] < domain[k][1])
                && !(idx == 0 && (0..2).all(|k| domain[k][0] <= p[k] && p[k] <= domain[k][1]))
            {
                return Err("static lead leaves routing domain".into());
            }
        }
        for (j, ob) in obs.iter().enumerate() {
            for (k, seg) in segments[i].iter().enumerate() {
                if !touch2(seg, ob) {
                    continue;
                }
                let singleton = (0..2).all(|a| {
                    seg[a][0].clone().max(ob[a][0].clone()) == path[0][a]
                        && seg[a][1].clone().min(ob[a][1].clone()) == path[0][a]
                });
                if i == j && k == 0 && singleton {
                    continue;
                }
                return Err(format!("static lead {i} meets obstacle {j}"));
            }
        }
    }
    for i in 0..n {
        for j in i + 1..n {
            if segments[i]
                .iter()
                .any(|a| segments[j].iter().any(|b| touch2(a, b)))
            {
                return Err(format!("static leads {i} and {j} meet"));
            }
        }
    }
    for p in paths.iter().flatten() {
        for k in 0..2 {
            coordinates[k].insert(p[k].clone());
        }
    }
    let gap = coordinate_gap(&coordinates, vec![q(1), &bus - &bottom]);
    let gate_width = gs.iter().map(|g| g.width.clone()).min().unwrap();
    if gate_width <= q(0) {
        return Err("gate width must be positive".into());
    }
    Ok(Leads {
        paths,
        slots,
        bus,
        bottom,
        width: (&gap / q(1000)).min(gate_width / q(8)),
        rho: gap / q(16),
        segments: segments.iter().map(Vec::len).sum(),
    })
}
pub fn tube(points: &[Point], r: &Q, floor: Option<&Q>) -> Result<Vec<Rect>, String> {
    let mut out = Vec::new();
    for p in points.windows(2) {
        let a = &p[0];
        let b = &p[1];
        if a == b {
            continue;
        }
        if a[0] != b[0] && a[1] != b[1] {
            return Err("nonrectilinear pole path".into());
        }
        let mut rect = std::array::from_fn::<_, 2, _>(|i| {
            [
                a[i].clone().min(b[i].clone()) - r,
                a[i].clone().max(b[i].clone()) + r,
            ]
        });
        if let Some(f) = floor {
            rect[1][0] = rect[1][0].clone().max(f.clone())
        }
        if rect.iter().all(|iv| iv[0] < iv[1]) {
            out.push(rect)
        }
    }
    Ok(out)
}
fn outline(rects: &[Rect]) -> Result<Vec<Point>, String> {
    let xs: Vec<_> = rects
        .iter()
        .flat_map(|r| r[0].clone())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let ys: Vec<_> = rects
        .iter()
        .flat_map(|r| r[1].clone())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let nx = xs.len();
    let ny = ys.len();
    let mut count = vec![vec![0i32; ny]; nx];
    for r in rects {
        let a = xs.binary_search(&r[0][0]).unwrap();
        let b = xs.binary_search(&r[0][1]).unwrap();
        let c = ys.binary_search(&r[1][0]).unwrap();
        let d = ys.binary_search(&r[1][1]).unwrap();
        count[a][c] += 1;
        count[b][c] -= 1;
        count[a][d] -= 1;
        count[b][d] += 1;
    }
    for i in 0..nx {
        let mut running = 0;
        for j in 0..ny {
            running += count[i][j];
            count[i][j] = running + if i > 0 { count[i - 1][j] } else { 0 };
        }
    }
    let mut outgoing = BTreeMap::new();
    let mut incoming = BTreeSet::new();
    let mut edge = |a: (usize, usize), b: (usize, usize)| -> Result<(), String> {
        if outgoing.insert(a, b).is_some() || !incoming.insert(b) {
            return Err("pole union has a branched boundary".into());
        }
        Ok(())
    };
    for i in 0..nx - 1 {
        for j in 0..ny - 1 {
            if count[i][j] <= 0 {
                continue;
            }
            if j == 0 || count[i][j - 1] <= 0 {
                edge((i, j), (i + 1, j))?
            }
            if i == nx - 2 || count[i + 1][j] <= 0 {
                edge((i + 1, j), (i + 1, j + 1))?
            }
            if j == ny - 2 || count[i][j + 1] <= 0 {
                edge((i + 1, j + 1), (i, j + 1))?
            }
            if i == 0 || count[i - 1][j] <= 0 {
                edge((i, j + 1), (i, j))?
            }
        }
    }
    if outgoing.is_empty() || outgoing.keys().copied().collect::<BTreeSet<_>>() != incoming {
        return Err("pole union has no closed boundary".into());
    }
    let start = *outgoing.keys().next().unwrap();
    let mut cur = start;
    let mut visited = BTreeSet::new();
    let mut pts = Vec::new();
    while visited.insert(cur) {
        pts.push([xs[cur.0].clone(), ys[cur.1].clone()]);
        cur = outgoing[&cur];
    }
    if cur != start || visited.len() != outgoing.len() {
        return Err("pole union has a hole or several components".into());
    }
    let n = pts.len();
    let pts: Vec<_> = (0..n)
        .filter_map(|i| {
            let a = &pts[(i + n - 1) % n];
            let b = &pts[i];
            let c = &pts[(i + 1) % n];
            if (a[0] == b[0] && b[0] == c[0]) || (a[1] == b[1] && b[1] == c[1]) {
                None
            } else {
                Some(b.clone())
            }
        })
        .collect();
    if pts.len() < 4 {
        return Err("degenerate pole contour".into());
    }
    let area: Q = (0..pts.len())
        .map(|i| {
            let a = &pts[i];
            let b = &pts[(i + 1) % pts.len()];
            &a[0] * &b[1] - &b[0] * &a[1]
        })
        .sum();
    if area <= q(0) {
        return Err("pole contour has wrong orientation".into());
    }
    Ok(pts)
}
fn bottom_edge(outline: &[Point], bus: &Q) -> Result<usize, String> {
    let bottoms: Vec<_> = (0..outline.len())
        .filter(|i| outline[*i][1] == *bus && outline[(*i + 1) % outline.len()][1] == *bus)
        .collect();
    if bottoms.len() != 1
        || outline.iter().any(|p| p[1] < *bus)
        || outline.iter().filter(|p| p[1] == *bus).count() != 2
    {
        return Err("pole must have one bottom bus edge".into());
    }
    let i = bottoms[0];
    if outline[i][0] >= outline[(i + 1) % outline.len()][0] {
        return Err("bottom edge must run left to right".into());
    }
    Ok(i)
}
pub fn pole_outline(b: &Rect, path: &[Point], width: &Q, bus: &Q) -> Result<Vec<Point>, String> {
    if path.len() < 2
        || path.last().unwrap()[1] != *bus
        || path[path.len() - 2][0] != path.last().unwrap()[0]
        || path[path.len() - 2][1] <= *bus
    {
        return Err("pole path must descend to bus".into());
    }
    let mut rects = vec![b.clone()];
    rects.extend(tube(path, width, Some(bus))?);
    let contour = outline(&rects)?;
    let i = bottom_edge(&contour, bus)?;
    if contour[i][0] != &path.last().unwrap()[0] - width
        || contour[(i + 1) % contour.len()][0] != &path.last().unwrap()[0] + width
    {
        return Err("extra pole material touches bus".into());
    }
    Ok(contour)
}
pub fn arch_path(outline: &[Point], distance: &Q, bus: &Q) -> Result<Vec<Point>, String> {
    let bottom = bottom_edge(outline, bus)?;
    let n = outline.len();
    let mut normals = Vec::new();
    for i in 0..n {
        let a = &outline[i];
        let b = &outline[(i + 1) % n];
        let dx = &b[0] - &a[0];
        let dy = &b[1] - &a[1];
        if (dx == q(0)) == (dy == q(0)) {
            return Err("nonorthogonal contour edge".into());
        }
        normals.push([
            if dy > q(0) {
                1
            } else if dy < q(0) {
                -1
            } else {
                0
            },
            if dx > q(0) {
                -1
            } else if dx < q(0) {
                1
            } else {
                0
            },
        ]);
    }
    let offset: Vec<Point> = outline
        .iter()
        .enumerate()
        .map(|(i, p)| {
            std::array::from_fn(|a| {
                &p[a] + distance * q(normals[(i + n - 1) % n][a] + normals[i][a])
            })
        })
        .collect();
    let mut result: Vec<_> = (0..n)
        .map(|j| offset[(bottom + n - j) % n].clone())
        .collect();
    result[0][1] = bus.clone();
    result[n - 1][1] = bus.clone();
    Ok(result)
}
pub fn points_json(paths: &[Vec<Point>]) -> Value {
    json!(paths
        .iter()
        .map(|p| p
            .iter()
            .map(|x| x.iter().map(ToString::to_string).collect::<Vec<_>>())
            .collect::<Vec<_>>())
        .collect::<Vec<_>>())
}
