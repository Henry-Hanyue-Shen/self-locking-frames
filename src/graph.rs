use crate::exact::*;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug)]
pub struct Panel {
    pub id: String,
    pub normal: usize,
    pub support: Q,
    pub bounds: Box3,
}
pub fn panels(frame: &Value) -> Result<Vec<Panel>, String> {
    let raw = if frame.is_array() {
        frame
    } else {
        &frame["panels"]
    };
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for v in arr(raw)? {
        let id = label(&v["id"])?;
        if !seen.insert(id.clone()) {
            return Err(format!("duplicate frame id: {id}"));
        }
        let normal = axis(&v["normal"])?;
        let support = parse(&v["support"])?;
        let b = box3(&v["bounds"], true)?;
        if b[normal] != [support.clone(), support.clone()]
            || (0..3).any(|i| i != normal && b[i][0] >= b[i][1])
        {
            return Err(format!(
                "frame rectangle has incorrect support/normal or zero area: {id}"
            ));
        }
        out.push(Panel {
            id,
            normal,
            support,
            bounds: b,
        });
    }
    if out.is_empty() {
        return Err("frame must be nonempty".into());
    }
    Ok(out)
}
pub fn panel_json(p: &Panel) -> Value {
    json!({"id":p.id,"normal":p.normal,"support":p.support.to_string(),"bounds":box_json(&p.bounds)})
}
pub fn edges(p: &[Panel]) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for (i, a) in p.iter().enumerate() {
        for b in &p[i + 1..] {
            if a.normal == b.normal {
                continue;
            }
            let axis = 3 - a.normal - b.normal;
            if touch(&a.bounds, &b.bounds)
                && a.bounds[axis][0].clone().max(b.bounds[axis][0].clone())
                    < a.bounds[axis][1].clone().min(b.bounds[axis][1].clone())
            {
                out.push(if a.id < b.id {
                    (a.id.clone(), b.id.clone())
                } else {
                    (b.id.clone(), a.id.clone())
                });
            }
        }
    }
    out.sort();
    out
}
pub type Graph = BTreeMap<String, BTreeSet<String>>;
pub fn adjacency(labels: impl IntoIterator<Item = String>, edges: &[(String, String)]) -> Graph {
    let mut g: Graph = labels.into_iter().map(|v| (v, BTreeSet::new())).collect();
    for (a, b) in edges {
        g.get_mut(a).unwrap().insert(b.clone());
        g.get_mut(b).unwrap().insert(a.clone());
    }
    g
}
pub fn reachable(g: &Graph, start: &str) -> BTreeSet<String> {
    let mut seen = BTreeSet::from([start.to_string()]);
    let mut todo = vec![start.to_string()];
    while let Some(v) = todo.pop() {
        for w in &g[&v] {
            if seen.insert(w.clone()) {
                todo.push(w.clone())
            }
        }
    }
    seen
}
/// Tarjan's edge-stack decomposition. Bridges count; isolated vertices do not.
/// The traversal is linear in vertices plus edges; label ordering is separate.
pub fn edge_blocks(g: &Graph) -> Vec<Vec<(String, String)>> {
    let names: Vec<_> = g.keys().cloned().collect();
    let ids: BTreeMap<_, _> = names
        .iter()
        .enumerate()
        .map(|(i, v)| (v.clone(), i))
        .collect();
    let adj: Vec<Vec<usize>> = names
        .iter()
        .map(|v| g[v].iter().map(|w| ids[w]).collect())
        .collect();
    let n = names.len();
    let mut disc = vec![usize::MAX; n];
    let mut low = vec![0; n];
    let mut parent = vec![usize::MAX; n];
    let mut time = 0;
    let mut stack = Vec::new();
    let mut out = Vec::new();
    for root in 0..n {
        if disc[root] != usize::MAX {
            continue;
        }
        disc[root] = time;
        low[root] = time;
        time += 1;
        let mut walk = vec![(root, 0usize)];
        while let Some((v, next)) = walk.last_mut() {
            let v = *v;
            if *next < adj[v].len() {
                let w = adj[v][*next];
                *next += 1;
                if w == parent[v] {
                    continue;
                }
                if disc[w] == usize::MAX {
                    parent[w] = v;
                    disc[w] = time;
                    low[w] = time;
                    time += 1;
                    stack.push((v, w));
                    walk.push((w, 0));
                } else if disc[w] < disc[v] {
                    stack.push((v, w));
                    low[v] = low[v].min(disc[w]);
                }
            } else {
                walk.pop();
                let p = parent[v];
                if p != usize::MAX {
                    low[p] = low[p].min(low[v]);
                    if low[v] >= disc[p] {
                        let mut block = Vec::new();
                        while let Some(e) = stack.pop() {
                            let (a, b) = e;
                            block.push(if names[a] < names[b] {
                                (names[a].clone(), names[b].clone())
                            } else {
                                (names[b].clone(), names[a].clone())
                            });
                            if e == (p, v) {
                                break;
                            }
                        }
                        block.sort();
                        out.push(block);
                    }
                }
            }
        }
    }
    out.sort();
    out
}
pub fn blocks(g: &Graph) -> Vec<Vec<String>> {
    let mut b: Vec<_> = edge_blocks(g)
        .iter()
        .map(|es| {
            es.iter()
                .flat_map(|(a, b)| [a.clone(), b.clone()])
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect::<Vec<_>>()
        })
        .collect();
    b.sort();
    b
}
pub fn describe(frame: &Value) -> Result<Value, String> {
    let p = panels(frame)?;
    let es = edges(&p);
    let g = adjacency(p.iter().map(|p| p.id.clone()), &es);
    let bs = blocks(&g);
    let endpoint = es.iter().all(|(a, b)| {
        let a = p.iter().find(|p| p.id == *a).unwrap();
        let b = p.iter().find(|p| p.id == *b).unwrap();
        b.bounds[a.normal].contains(&a.support) || a.bounds[b.normal].contains(&b.support)
    });
    Ok(
        json!({"graph_edges":es,"blocks":bs,"block_count":bs.len(),"connected":reachable(&g,g.keys().next().unwrap()).len()==p.len(),"endpoint_contacts":endpoint}),
    )
}
