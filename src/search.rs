//! Deterministic catalogue assignment and take-apart search.
use crate::{
    catalogue_geometry::{self as cg, Assignment, Choice, Edge, DIRECTIONS},
    exact::*,
    graph::{self, Panel},
    solid, verifier,
};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
pub const DEFAULT_NODE_BUDGET: u64 = 20_000;
const BUDGET: &str = "node budget exhausted";
#[derive(Clone, Debug)]
pub struct SearchResult {
    pub design: Option<Value>,
    pub statistics: Value,
}
struct Search<'a> {
    frame: &'a Value,
    p: Vec<Panel>,
    edges: Vec<Edge>,
    blocks: Vec<Vec<Edge>>,
    options: BTreeMap<Edge, Vec<Choice>>,
    extension: Q,
    target: Q,
    k: u32,
    limit: u64,
    nodes: u64,
    candidates: u64,
    rejections: BTreeMap<String, u64>,
    cache: BTreeMap<Vec<(Edge, String)>, Option<Vec<Panel>>>,
    seen: BTreeSet<(Vec<(Edge, String)>, Vec<Edge>)>,
    answer: Option<Value>,
}
fn signature(records: &Assignment) -> Vec<(Edge, String)> {
    records.iter().map(|(e, o)| (*e, o.label())).collect()
}
fn split_sets(vertices: &[usize]) -> Vec<(Vec<usize>, Vec<usize>)> {
    let mut result = Vec::new();
    let full = (1u64 << vertices.len()) - 1;
    for mask in (1..full).step_by(2) {
        let a = vertices
            .iter()
            .enumerate()
            .filter(|(i, _)| mask & (1 << i) != 0)
            .map(|(_, v)| *v)
            .collect::<Vec<_>>();
        let b = vertices
            .iter()
            .copied()
            .filter(|v| !a.contains(v))
            .collect::<Vec<_>>();
        result.push((a, b));
    }
    result
        .sort_by(|(a, b), (c, d)| (a.len().min(b.len()), a, b).cmp(&(c.len().min(d.len()), c, d)));
    result
}
fn geometry_mask(a: &[Box3], b: &[Box3]) -> Option<u8> {
    let mut blocked = 0;
    for x in a {
        for y in b {
            let ov: [bool; 3] = std::array::from_fn(|k| x[k][0] < y[k][1] && y[k][0] < x[k][1]);
            if ov.iter().all(|v| *v) {
                return None;
            }
            for k in 0..3 {
                if (0..3).filter(|&j| j != k).all(|j| ov[j]) {
                    if x[k][0] < y[k][1] && y[k][0] <= x[k][1] {
                        blocked |= 1 << (2 * k)
                    }
                    if x[k][0] <= y[k][1] && y[k][0] < x[k][1] {
                        blocked |= 1 << (2 * k + 1)
                    }
                }
            }
        }
    }
    Some(63 ^ blocked)
}
fn lock_ok(n: usize, matrix: &[Vec<u8>]) -> bool {
    for d in 0..6 {
        for reverse in [false, true] {
            let mut seen = vec![false; matrix.len()];
            seen[0] = true;
            let mut todo = vec![0];
            while let Some(v) = todo.pop() {
                for (w, hit) in seen.iter_mut().enumerate() {
                    let mask = if reverse { matrix[w][v] } else { matrix[v][w] };
                    if !*hit && mask & (1 << d) == 0 {
                        *hit = true;
                        todo.push(w)
                    }
                }
            }
            if seen[..n].iter().any(|v| !*v) {
                return false;
            }
        }
    }
    true
}
impl Search<'_> {
    fn tick(&mut self) -> Result<(), String> {
        if self.nodes == self.limit {
            return Err(BUDGET.into());
        }
        self.nodes += 1;
        Ok(())
    }
    fn reject(&mut self, why: &str) {
        *self.rejections.entry(why.to_owned()).or_default() += 1;
    }
    fn layout(&mut self, records: &Assignment) -> Result<Option<Vec<Panel>>, String> {
        self.tick()?;
        let key = signature(records);
        if let Some(p) = self.cache.get(&key) {
            return Ok(p.clone());
        }
        let p = cg::extend(&self.p, records, &self.extension);
        let valid = if let Ok(s) = cg::segments(&p) {
            s.keys().copied().eq(self.edges.iter().copied())
                && cg::stock_valid(&p, &s, records)
                && cg::channel_check(
                    &p,
                    &s,
                    records,
                    &(cg::minimum_gap(&p) / q(self.k as i64)),
                    true,
                )
        } else {
            false
        };
        let out = valid.then_some(p);
        if out.is_none() {
            self.reject("stock_or_channels")
        }
        self.cache.insert(key, out.clone());
        Ok(out)
    }
    fn rank(
        &mut self,
        edge: Edge,
        need: usize,
        records: &Assignment,
        closed: bool,
    ) -> Result<Vec<Assignment>, String> {
        self.tick()?;
        let mut ranked = Vec::new();
        for o in self.options[&edge].clone() {
            if o.mask & (1 << need) == 0 || closed && (!o.closed || o.mask != 1 << need) {
                continue;
            }
            let mut more = records.clone();
            more.insert(edge, o.clone());
            let Some(p) = self.layout(&more)? else {
                continue;
            };
            let epsilon = cg::minimum_gap(&p) / q(self.k as i64);
            let s = cg::segments(&p)?;
            let before = cg::channels(&p, &s, records, &epsilon)?;
            let after = cg::channels(&p, &s, &more, &epsilon)?;
            let mut area = q(0);
            for i in 0..p.len() {
                let old: Vec<_> = before
                    .iter()
                    .filter(|c| c.panel == i)
                    .map(|c| c.rect.clone())
                    .collect();
                let mut both = old.clone();
                both.extend(
                    after
                        .iter()
                        .filter(|c| c.panel == i)
                        .map(|c| c.rect.clone()),
                );
                area += cg::union_area(&both) - cg::union_area(&old);
            }
            let length = channel_length(&p, &after) - channel_length(&p, &before);
            ranked.push((
                (
                    !o.closed,
                    o.mask.count_ones(),
                    area,
                    length.max(q(0)),
                    o.label(),
                ),
                more,
            ));
        }
        ranked.sort_by(|a, b| a.0.cmp(&b.0));
        Ok(ranked.into_iter().map(|(_, r)| r).collect())
    }
    fn assign_cross(
        &mut self,
        cross: &[(Edge, bool)],
        d: usize,
        records: Assignment,
        forced: Option<Edge>,
        done: &mut dyn FnMut(&mut Self, Assignment) -> Result<bool, String>,
    ) -> Result<bool, String> {
        self.tick()?;
        let Some(&(edge, forward)) = cross.first() else {
            return done(self, records);
        };
        let need = if forward { d } else { d ^ 1 };
        if let Some(o) = records.get(&edge) {
            return if o.mask & (1 << need) != 0 {
                self.assign_cross(&cross[1..], d, records, forced, done)
            } else {
                Ok(false)
            };
        }
        for more in self.rank(edge, need, &records, forced == Some(edge))? {
            if self.assign_cross(&cross[1..], d, more, forced, done)? {
                return Ok(true);
            }
        }
        Ok(false)
    }
    fn release(
        &mut self,
        vertices: &[usize],
        edges: &[Edge],
        records: Assignment,
        avoid: Option<usize>,
        root: bool,
        done: &mut dyn FnMut(&mut Self, Assignment, Option<Edge>) -> Result<bool, String>,
    ) -> Result<bool, String> {
        self.tick()?;
        if vertices.len() == 1 {
            return done(self, records, None);
        }
        for (a, b) in split_sets(vertices) {
            self.tick()?;
            let cross: Vec<_> = edges
                .iter()
                .filter(|(i, j)| a.contains(i) != a.contains(j))
                .map(|e| (*e, a.contains(&e.0)))
                .collect();
            let single = if a.len() == 1 {
                Some(a[0])
            } else if b.len() == 1 {
                Some(b[0])
            } else {
                None
            };
            let preferred = single.map(|v| self.p[v].normal);
            let mut dirs: Vec<_> = (0..6).collect();
            dirs.sort_by_key(|d| (Some(d / 2) != preferred, Some(d / 2) == avoid, *d));
            for d in dirs {
                let forced: Vec<Option<Edge>> = if root {
                    cross
                        .iter()
                        .filter(|(edge, f)| {
                            self.options[edge]
                                .iter()
                                .any(|o| o.closed && o.mask == 1 << if *f { d } else { d ^ 1 })
                        })
                        .map(|(e, _)| Some(*e))
                        .collect()
                } else {
                    vec![None]
                };
                for wedge in forced {
                    let mut ordered = cross.clone();
                    ordered.sort_by_key(|(e, _)| (Some(*e) != wedge, *e));
                    let ae: Vec<_> = edges
                        .iter()
                        .copied()
                        .filter(|(i, j)| a.contains(i) && a.contains(j))
                        .collect();
                    let be: Vec<_> = edges
                        .iter()
                        .copied()
                        .filter(|(i, j)| b.contains(i) && b.contains(j))
                        .collect();
                    let found = self.assign_cross(
                        &ordered,
                        d,
                        records.clone(),
                        wedge,
                        &mut |this, chosen| {
                            this.release(
                                &a,
                                &ae,
                                chosen,
                                Some(d / 2),
                                false,
                                &mut |this, left, _| {
                                    this.release(
                                        &b,
                                        &be,
                                        left,
                                        Some(d / 2),
                                        false,
                                        &mut |this, right, _| done(this, right, wedge),
                                    )
                                },
                            )
                        },
                    )?;
                    if found {
                        return Ok(true);
                    }
                }
            }
        }
        Ok(false)
    }
    fn block_search(
        &mut self,
        index: usize,
        records: Assignment,
        wedges: Vec<Edge>,
    ) -> Result<bool, String> {
        self.tick()?;
        if index == self.blocks.len() {
            return self.complete(records, &wedges);
        }
        let edges = self.blocks[index].clone();
        let vertices: Vec<_> = edges
            .iter()
            .flat_map(|(a, b)| [*a, *b])
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        self.release(
            &vertices,
            &edges,
            records,
            None,
            true,
            &mut |this, chosen, wedge| {
                let mut next = wedges.clone();
                next.push(wedge.unwrap());
                this.block_search(index + 1, chosen, next)
            },
        )
    }
    fn peeling(&mut self) -> Result<bool, String> {
        if self.blocks.len() != 1 {
            return Ok(false);
        }
        let centres: [Q; 3] = std::array::from_fn(|a| {
            let low = self.p.iter().map(|p| p.bounds[a][0].clone()).min().unwrap();
            let high = self.p.iter().map(|p| p.bounds[a][1].clone()).max().unwrap();
            (low + high) / q(2)
        });
        let outward: Vec<_> = self
            .p
            .iter()
            .map(|p| p.normal * 2 + usize::from(p.support <= centres[p.normal]))
            .collect();
        for owner in [
            BTreeSet::from([(0, 2), (2, 1), (1, 0)]),
            BTreeSet::from([(2, 0), (1, 2), (0, 1)]),
        ] {
            let mut domains = BTreeMap::new();
            for &e in &self.edges {
                let ts: Vec<_> = self.options[&e]
                    .iter()
                    .filter(|o| o.ten.is_some())
                    .cloned()
                    .collect();
                let owners: BTreeSet<_> = ts.iter().map(|o| o.ten.unwrap()).collect();
                domains.insert(
                    e,
                    ts.into_iter()
                        .filter(|o| {
                            owners.len() == 1
                                || owner.contains(&(
                                    self.p[o.ten.unwrap()].normal,
                                    self.p[o.mor.unwrap()].normal,
                                ))
                        })
                        .collect::<Vec<_>>(),
                );
            }
            if domains.values().any(|v| v.is_empty()) {
                continue;
            }
            let records = domains.iter().map(|(e, os)| (*e, os[0].clone())).collect();
            let stock = cg::extend(&self.p, &records, &self.extension);
            let Ok(segments) = cg::segments(&stock) else {
                continue;
            };
            let epsilon = cg::minimum_gap(&stock) / q(self.k as i64);
            for (edge, os) in &mut domains {
                self.tick()?;
                os.retain(|o| {
                    o.closed
                        || cg::channel_check(
                            &stock,
                            &segments,
                            &BTreeMap::from([(*edge, o.clone())]),
                            &epsilon,
                            false,
                        )
                });
            }
            if domains.values().any(|v| v.is_empty()) {
                continue;
            }
            let mut seen = BTreeSet::new();
            if self.peel_order(
                (0..self.p.len()).collect(),
                Assignment::new(),
                None,
                &domains,
                &outward,
                &mut seen,
            )? {
                return Ok(true);
            }
        }
        Ok(false)
    }
    fn peel_order(
        &mut self,
        remaining: Vec<usize>,
        chosen: Assignment,
        first: Option<usize>,
        domains: &BTreeMap<Edge, Vec<Choice>>,
        outward: &[usize],
        seen: &mut BTreeSet<(Vec<usize>, Vec<(Edge, String)>, Option<usize>)>,
    ) -> Result<bool, String> {
        self.tick()?;
        if !seen.insert((remaining.clone(), signature(&chosen), first)) {
            return Ok(false);
        }
        if remaining.is_empty() {
            for (e, o) in &chosen {
                if o.closed
                    && (Some(e.0) == first || Some(e.1) == first)
                    && self.complete(chosen.clone(), &[*e])?
                {
                    return Ok(true);
                }
            }
            return Ok(false);
        }
        let mut ranked = Vec::new();
        for &v in &remaining {
            for d in 0..6 {
                let mut more = chosen.clone();
                let mut opens = 0;
                let mut possible = true;
                for (e, os) in domains {
                    if e.0 != v && e.1 != v || more.contains_key(e) {
                        continue;
                    }
                    let need = if v == e.0 { d } else { d ^ 1 };
                    let best = os
                        .iter()
                        .filter(|o| o.mask & (1 << need) != 0)
                        .min_by_key(|o| (!o.closed, o.mask.count_ones(), o.label()));
                    if let Some(o) = best {
                        more.insert(*e, o.clone());
                        opens += usize::from(!o.closed)
                    } else {
                        possible = false;
                        break;
                    }
                }
                if possible {
                    ranked.push((
                        (opens, v, d / 2 != self.p[v].normal, d != outward[v], d),
                        more,
                    ));
                }
            }
        }
        ranked.sort_by(|a, b| a.0.cmp(&b.0));
        for ((_, v, _, _, _), more) in ranked {
            let rest = remaining.iter().copied().filter(|&x| x != v).collect();
            if self.peel_order(rest, more, first.or(Some(v)), domains, outward, seen)? {
                return Ok(true);
            }
        }
        Ok(false)
    }
    fn removal_tree(
        &mut self,
        names: &[String],
        matrix: &[Vec<u8>],
        solids: Option<&BTreeMap<String, Vec<Box3>>>,
    ) -> Result<Option<Value>, String> {
        fn dfs(
            this: &mut Search<'_>,
            u: Vec<usize>,
            names: &[String],
            matrix: &[Vec<u8>],
            solids: Option<&BTreeMap<String, Vec<Box3>>>,
            memo: &mut BTreeMap<Vec<usize>, Option<Value>>,
            pairs: &mut BTreeMap<(usize, usize, usize), bool>,
        ) -> Result<Option<Value>, String> {
            this.tick()?;
            if u.len() == 1 {
                return Ok(Some(json!({"parts":[names[u[0]]],"leaf":names[u[0]]})));
            }
            if let Some(t) = memo.get(&u) {
                return Ok(t.clone());
            }
            let full = (1u64 << u.len()) - 1;
            let mut cuts: Vec<_> = (1..full).step_by(2).collect();
            cuts.sort_by_key(|mask| {
                (
                    mask.count_ones(),
                    (0..u.len())
                        .filter(|i| mask & (1 << i) != 0)
                        .collect::<Vec<_>>(),
                )
            });
            for cut in cuts {
                let a: Vec<_> = u
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| cut & (1 << i) != 0)
                    .map(|(_, v)| *v)
                    .collect();
                let b: Vec<_> = u.iter().copied().filter(|v| !a.contains(v)).collect();
                let mut mask = 63;
                for &i in &a {
                    for &j in &b {
                        mask &= matrix[i][j]
                    }
                }
                for d in 0..6 {
                    this.tick()?;
                    if mask & (1 << d) == 0 {
                        continue;
                    }
                    let mut clear = true;
                    if let Some(bs) = solids {
                        for &i in &a {
                            for &j in &b {
                                let allowed = *pairs.entry((i, j, d)).or_insert_with(|| {
                                    verifier::segment_collision(
                                        &bs[&names[i]],
                                        &bs[&names[j]],
                                        d / 2,
                                        if d % 2 == 0 { 1 } else { -1 },
                                        None,
                                        &zeros(),
                                    )
                                    .is_none()
                                });
                                clear &= allowed;
                            }
                        }
                    }
                    if !clear {
                        continue;
                    }
                    if let (Some(left), Some(right)) = (
                        dfs(this, a.clone(), names, matrix, solids, memo, pairs)?,
                        dfs(this, b.clone(), names, matrix, solids, memo, pairs)?,
                    ) {
                        let tree = json!({"parts":u.iter().map(|&i|names[i].clone()).collect::<Vec<_>>(),"moving":a.iter().map(|&i|names[i].clone()).collect::<Vec<_>>(),"stationary":b.iter().map(|&i|names[i].clone()).collect::<Vec<_>>(),"dir":DIRECTIONS[d],"left":left,"right":right});
                        memo.insert(u, Some(tree.clone()));
                        return Ok(Some(tree));
                    }
                }
            }
            memo.insert(u, None);
            Ok(None)
        }
        dfs(
            self,
            (0..self.p.len()).collect(),
            names,
            matrix,
            solids,
            &mut BTreeMap::new(),
            &mut BTreeMap::new(),
        )
    }
    fn complete(&mut self, records: Assignment, wedges: &[Edge]) -> Result<bool, String> {
        self.tick()?;
        if !self.seen.insert((signature(&records), wedges.to_vec())) {
            return Ok(false);
        }
        self.candidates += 1;
        let Some(p) = self.layout(&records)? else {
            return Ok(false);
        };
        let epsilon = cg::minimum_gap(&p) / q(self.k as i64);
        if epsilon != self.target {
            self.reject("thickness");
            return Ok(false);
        }
        let n = p.len();
        for bits in 0..(1usize << wedges.len()) {
            self.tick()?;
            let signs: Vec<i32> = (0..wedges.len())
                .map(|i| {
                    if bits & (1 << (wedges.len() - i - 1)) == 0 {
                        1
                    } else {
                        -1
                    }
                })
                .collect();
            let mut matrix = vec![vec![63u8; n + wedges.len()]; n + wedges.len()];
            for o in records.values() {
                matrix[o.edge.0][o.edge.1] = o.mask;
                matrix[o.edge.1][o.edge.0] = cg::negate(o.mask)
            }
            for (i, e) in wedges.iter().enumerate() {
                let o = &records[e];
                let (t, m) = (o.ten.unwrap(), o.mor.unwrap());
                let pull = p[t].normal * 2 + usize::from(signs[i] < 0);
                matrix[n + i][t] = 1 << pull;
                matrix[t][n + i] = cg::negate(1 << pull);
                matrix[n + i][m] = 63 ^ (1 << o.ut);
                matrix[m][n + i] = cg::negate(63 ^ (1 << o.ut));
            }
            if !lock_ok(n, &matrix) {
                self.reject("abstract_lock");
                continue;
            }
            let mut seed = cg::make_seed(self.frame, &p, &records, wedges, &signs, &epsilon)?;
            let names: Vec<_> = arr(&seed["part_order"])?
                .iter()
                .map(label)
                .collect::<Result<_, _>>()?;
            let solids = solid::rational_solids(&seed)?;
            let mut geometry_good = true;
            for i in 0..names.len() {
                for j in i + 1..names.len() {
                    if geometry_mask(&solids[&names[i]], &solids[&names[j]]) != Some(matrix[i][j]) {
                        geometry_good = false;
                        break;
                    }
                }
                if !geometry_good {
                    break;
                }
            }
            if !geometry_good
                || seed["profiles"]
                    .as_object()
                    .unwrap()
                    .values()
                    .any(|p| p["interior_components"] != 1)
            {
                self.reject("local_geometry");
                continue;
            }
            let Some(tree) = self.removal_tree(&names, &matrix, Some(&solids))? else {
                self.reject("take_apart_tree");
                continue;
            };
            seed["release_tree"] = tree;
            let mut keys: Vec<_> = (n..names.len()).collect();
            let mut ordered = Vec::new();
            while !keys.is_empty() {
                self.tick()?;
                let position = keys.iter().position(|&i| {
                    let pin = &seed["pins"][i - n];
                    let ray = pin["pull"].as_str().unwrap();
                    let d = DIRECTIONS.iter().position(|x| *x == ray).unwrap();
                    (0..n)
                        .chain(keys.iter().copied().filter(|&j| j != i))
                        .all(|j| {
                            verifier::segment_collision(
                                &solids[&names[i]],
                                &solids[&names[j]],
                                d / 2,
                                if d % 2 == 0 { 1 } else { -1 },
                                None,
                                &zeros(),
                            )
                            .is_none()
                        })
                });
                if let Some(pos) = position {
                    ordered.push(seed["pins"][keys.remove(pos) - n].clone())
                } else {
                    break;
                }
            }
            if !keys.is_empty() {
                self.reject("key_rays");
                continue;
            }
            seed["pins"] = json!(ordered);
            solid::refresh_steps(&mut seed, &names)?;
            match solid::finish(self.frame, &seed) {
                Ok(mut d) => {
                    d["assignment"] = json!({"joints":records.values().map(|o|o.json(&p)).collect::<Vec<_>>(),"pins":seed["pins"],"stock_panels":cg::panel_records(&p)});
                    self.answer = Some(d);
                    return Ok(true);
                }
                Err(_) => self.reject("finished_geometry"),
            }
        }
        Ok(false)
    }
}
fn channel_length(p: &[Panel], cs: &[cg::Channel]) -> Q {
    let mut groups: BTreeMap<(usize, usize, Q), Vec<Interval>> = BTreeMap::new();
    for c in cs {
        let axes: Vec<_> = (0..3).filter(|&a| a != p[c.panel].normal).collect();
        let along = axes.iter().position(|&a| a == c.along).unwrap();
        let other = 1 - along;
        groups
            .entry((
                c.panel,
                c.along,
                (&c.rect[other][0] + &c.rect[other][1]) / q(2),
            ))
            .or_default()
            .push(c.rect[along].clone());
    }
    groups
        .into_values()
        .flat_map(verifier::merge_intervals)
        .map(|iv| &iv[1] - &iv[0])
        .sum()
}
/// Search uses only frame coordinates, catalogue geometry and a fixed node limit.
pub fn run(frame: &Value, k: u32, budget: u64) -> Result<SearchResult, String> {
    if k == 0 || budget == 0 {
        return Err("K and the node budget must be positive".into());
    }
    let mut named = frame.clone();
    if named.get("name").is_none() {
        named["name"] = json!("frame");
    }
    let frame = &named;
    let p = graph::panels(frame)?;
    if p.len() < 2 || p.len() > 20 {
        return Err("catalogue search accepts 2 through 20 input panels".into());
    }
    if p.iter().any(|p| p.id.starts_with("__key")) {
        return Err("input panel names must not start with __key".into());
    }
    let report = graph::describe(frame)?;
    if report["connected"] != true || report["endpoint_contacts"] != true {
        return Err("search needs a connected endpoint frame".into());
    }
    let s = cg::segments(&p)?;
    let edges: Vec<_> = s.keys().copied().collect();
    let g = graph::adjacency(p.iter().map(|v| v.id.clone()), &graph::edges(&p));
    let ids: BTreeMap<_, _> = p
        .iter()
        .enumerate()
        .map(|(i, p)| (p.id.clone(), i))
        .collect();
    let blocks = graph::edge_blocks(&g)
        .iter()
        .map(|b| {
            let mut es: Vec<_> = b
                .iter()
                .map(|(a, b)| {
                    let (a, b) = (ids[a], ids[b]);
                    (a.min(b), a.max(b))
                })
                .collect();
            es.sort();
            es
        })
        .collect();
    let delta = cg::minimum_gap(&p);
    let target = &delta / q(if frame["name"] == "bowtie" { 16 } else { 12 });
    let mut search = Search {
        frame,
        options: edges.iter().map(|&e| (e, cg::choices(&p, e))).collect(),
        p,
        edges,
        blocks,
        extension: &delta / q(4),
        target,
        k,
        limit: budget,
        nodes: 0,
        candidates: 0,
        rejections: BTreeMap::new(),
        cache: BTreeMap::new(),
        seen: BTreeSet::new(),
        answer: None,
    };
    let result = (|| {
        if search.peeling()? {
            return Ok(true);
        }
        search.block_search(0, Assignment::new(), vec![])
    })();
    let status = match result {
        Ok(true) => "accepted",
        Ok(false) => "exhausted",
        Err(ref e) if e == BUDGET => "budget",
        Err(e) => return Err(e),
    };
    let statistics = json!({"status":status,"node_budget":budget,"nodes":search.nodes,"complete_candidates":search.candidates,"rejections":search.rejections,"layouts":search.cache.len(),"K":k,"extension":js(&search.extension),"thickness":js(&search.target)});
    if let Some(d) = &mut search.answer {
        d["search"] = statistics.clone();
    }
    Ok(SearchResult {
        design: search.answer,
        statistics,
    })
}
