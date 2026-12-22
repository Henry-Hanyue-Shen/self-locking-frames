use crate::graph::{adjacency, Graph, Panel};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Clone)]
pub struct Block {
    pub id: usize,
    pub edges: Vec<(String, String)>,
    pub vertices: Vec<String>,
    pub bridge: bool,
    pub root: Option<String>,
    pub host: String,
    pub order: Vec<String>,
}
impl Block {
    pub fn json(&self, two: bool) -> Value {
        let mut v = json!({"id":self.id,"edges":self.edges,"root":self.root,"host":self.host,"order":self.order});
        if !two {
            v["vertices"] = json!(self.vertices);
            v["bridge"] = json!(self.bridge)
        }
        v
    }
}
pub fn st_order(edges: &[(String, String)], s: &str, t: &str) -> Result<Vec<String>, String> {
    let labels: BTreeSet<_> = edges
        .iter()
        .flat_map(|(a, b)| [a.clone(), b.clone()])
        .collect();
    let adj = adjacency(labels, edges);
    if !adj.get(s).is_some_and(|ns| ns.contains(t)) {
        return Err("order endpoints must be adjacent".into());
    }
    let mut order = vec![s.to_string(), t.to_string()];
    while order.len() < adj.len() {
        let placed: BTreeSet<_> = order.iter().cloned().collect();
        let start = adj.keys().find(|x| !placed.contains(*x)).unwrap().clone();
        let mut comp = BTreeSet::new();
        let mut todo = vec![start];
        while let Some(u) = todo.pop() {
            if comp.insert(u.clone()) {
                todo.extend(
                    adj[&u]
                        .iter()
                        .filter(|v| !placed.contains(*v) && !comp.contains(*v))
                        .cloned(),
                );
            }
        }
        let mut boundary: Vec<_> = comp
            .iter()
            .flat_map(|u| adj[u].intersection(&placed).cloned())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        boundary.sort_by_key(|u| order.iter().position(|v| v == u).unwrap());
        if boundary.len() < 2 {
            return Err("block is not biconnected".into());
        }
        let a = boundary[0].clone();
        let b = boundary.last().unwrap().clone();
        let mut prev = BTreeMap::from([(a.clone(), String::new())]);
        let mut queue = VecDeque::from([a.clone()]);
        while !prev.contains_key(&b) {
            let u = queue.pop_front().ok_or("no open ear found")?;
            for v in &adj[&u] {
                if !prev.contains_key(v) && (comp.contains(v) || (*v == b && u != a)) {
                    prev.insert(v.clone(), u.clone());
                    queue.push_back(v.clone());
                }
            }
        }
        let mut path = Vec::new();
        let mut u = b;
        while u != a {
            path.push(u.clone());
            u = prev[&u].clone();
        }
        path.remove(0);
        path.reverse();
        let pos = order.iter().position(|u| *u == a).unwrap() + 1;
        order.splice(pos..pos, path);
    }
    Ok(order)
}
pub fn linear_extension(
    vertices: impl IntoIterator<Item = String>,
    orders: &[Vec<String>],
) -> Result<Vec<String>, String> {
    let vs: Vec<_> = vertices.into_iter().collect();
    let mut after: Graph = vs.iter().map(|v| (v.clone(), BTreeSet::new())).collect();
    let mut degree: BTreeMap<_, usize> = vs.iter().map(|v| (v.clone(), 0)).collect();
    for o in orders {
        for ab in o.windows(2) {
            if after.get_mut(&ab[0]).unwrap().insert(ab[1].clone()) {
                *degree.get_mut(&ab[1]).unwrap() += 1;
            }
        }
    }
    let mut result = Vec::new();
    while result.len() < vs.len() {
        let v = vs
            .iter()
            .filter(|v| degree[*v] == 0 && !result.contains(*v))
            .min()
            .ok_or("block orders have a cycle")?
            .clone();
        result.push(v.clone());
        for w in &after[&v] {
            *degree.get_mut(w).unwrap() -= 1;
        }
    }
    Ok(result)
}
pub fn roles(
    p: &BTreeMap<String, Panel>,
    edges: &[Vec<(String, String)>],
) -> Result<(Vec<Block>, BTreeSet<String>, Vec<String>), String> {
    let mut records: Vec<_> = edges
        .iter()
        .enumerate()
        .map(|(id, es)| Block {
            id,
            edges: es.clone(),
            vertices: es
                .iter()
                .flat_map(|(a, b)| [a.clone(), b.clone()])
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect(),
            bridge: es.len() == 1,
            root: None,
            host: String::new(),
            order: vec![],
        })
        .collect();
    let cycles: Vec<_> = (0..records.len()).filter(|i| !records[*i].bridge).collect();
    let mut selected = BTreeSet::new();
    let mut done = BTreeSet::new();
    for first in &cycles {
        if done.contains(first) {
            continue;
        }
        let mut queue = VecDeque::from([(*first, None::<String>)]);
        while let Some((i, parent)) = queue.pop_front() {
            if !done.insert(i) {
                continue;
            }
            let (root, host) = if parent.as_ref().is_some_and(|p| selected.contains(p)) {
                let root = parent.clone().unwrap();
                let host = records[i]
                    .edges
                    .iter()
                    .filter_map(|(a, b)| {
                        if *a == root {
                            Some(b)
                        } else if *b == root {
                            Some(a)
                        } else {
                            None
                        }
                    })
                    .min()
                    .unwrap()
                    .clone();
                (root, host)
            } else {
                let (u, v) = records[i]
                    .edges
                    .iter()
                    .find(|(a, b)| parent.as_ref() != Some(a) && parent.as_ref() != Some(b))
                    .ok_or("no block root edge")?;
                let (root, host) = if p[u].normal != 0 {
                    (u.clone(), v.clone())
                } else {
                    (v.clone(), u.clone())
                };
                selected.insert(root.clone());
                (root, host)
            };
            records[i].order = st_order(&records[i].edges, &root, &host)?;
            records[i].root = Some(root);
            records[i].host = host;
            for j in &cycles {
                if done.contains(j) {
                    continue;
                }
                if let Some(common) = records[i]
                    .vertices
                    .iter()
                    .filter(|v| records[*j].vertices.contains(v))
                    .min()
                {
                    queue.push_back((*j, Some(common.clone())));
                }
            }
        }
    }
    let in_cycle: BTreeSet<_> = cycles
        .iter()
        .flat_map(|i| records[*i].vertices.iter().cloned())
        .collect();
    selected.extend(
        p.keys()
            .filter(|v| !in_cycle.contains(*v) && p[*v].normal != 0)
            .cloned(),
    );
    let z: BTreeSet<_> = selected
        .iter()
        .filter(|v| p[*v].normal == 2)
        .cloned()
        .collect();
    for b in &mut records {
        if !b.bridge {
            continue;
        }
        let mut v = b.vertices.clone();
        v.sort_by_key(|v| p[v].normal);
        let u = &v[0];
        let w = &v[1];
        let early = if p[w].normal == 2 && (z.contains(w) || p[u].normal == 1) {
            w.clone()
        } else {
            u.clone()
        };
        let late = if early == *u { w.clone() } else { u.clone() };
        b.root = if z.contains(&early) {
            Some(early.clone())
        } else {
            None
        };
        b.host = late.clone();
        b.order = vec![early, late];
    }
    let order = linear_extension(
        p.keys().cloned(),
        &records.iter().map(|b| b.order.clone()).collect::<Vec<_>>(),
    )?;
    Ok((records, selected, order))
}
pub fn bands_slots(
    p: &BTreeMap<String, Panel>,
    adj: &Graph,
    selected: &BTreeSet<String>,
) -> Result<(Vec<String>, BTreeMap<String, Vec<String>>, Vec<String>), String> {
    let r: BTreeSet<_> = selected
        .iter()
        .filter(|v| p[*v].normal == 1)
        .cloned()
        .collect();
    let forest: Graph = p
        .keys()
        .map(|v| {
            (
                v.clone(),
                adj[v]
                    .iter()
                    .filter(|w| {
                        (r.contains(v) && p[*w].normal == 0) || (p[v].normal == 0 && r.contains(*w))
                    })
                    .cloned()
                    .collect(),
            )
        })
        .collect();
    let mut seen = BTreeSet::new();
    let mut bands = Vec::new();
    let mut slots = BTreeMap::new();
    fn label(
        x: &str,
        parent: Option<&str>,
        forest: &Graph,
        seen: &mut BTreeSet<String>,
        bands: &mut Vec<String>,
        slots: &mut BTreeMap<String, Vec<String>>,
    ) -> Result<(), String> {
        seen.insert(x.into());
        for r in &forest[x] {
            if parent == Some(r.as_str()) {
                continue;
            }
            if !seen.insert(r.clone()) {
                return Err("selected root graph is not a forest".into());
            }
            let children: Vec<_> = forest[r]
                .iter()
                .filter(|v| v.as_str() != x)
                .cloned()
                .collect();
            for child in &children {
                label(child, Some(r), forest, seen, bands, slots)?
            }
            bands.push(r.clone());
            let mut order: Vec<_> = children.into_iter().rev().collect();
            order.push(x.into());
            slots.insert(r.clone(), order);
        }
        Ok(())
    }
    for x in p
        .keys()
        .filter(|v| p[*v].normal == 0 && !forest[*v].is_empty())
    {
        if !seen.contains(x) {
            label(x, None, &forest, &mut seen, &mut bands, &mut slots)?
        }
    }
    for y in p.keys().filter(|v| p[*v].normal == 1) {
        if !bands.contains(y) {
            bands.push(y.clone());
            slots.insert(
                y.clone(),
                adj[y]
                    .iter()
                    .filter(|x| p[*x].normal == 0)
                    .cloned()
                    .collect(),
            );
        }
    }
    let word: Vec<_> = bands
        .iter()
        .filter(|y| r.contains(*y))
        .flat_map(|y| slots[y].iter().cloned())
        .collect();
    if !crate::routing::nonalternating(&word) {
        return Err("forest produced an alternating word".into());
    }
    Ok((bands, slots, word))
}
