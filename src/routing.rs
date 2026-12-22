//! Deterministic separated leads, pole moves, and nested combs.
use crate::exact::*;
use crate::routing_support::*;
use crate::verifier::merge_intervals;
use num_traits::Signed;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

pub struct Route {
    pub rectangles: BTreeMap<String, Vec<Rect>>,
    pub clearance: Q,
    pub details: Value,
}
impl Route {
    pub fn json(&self) -> Value {
        json!({"rectangles":self.rectangles.iter().map(|(k,rs)|(k.clone(),json!(rs.iter().map(rect_json).collect::<Vec<_>>()))).collect::<BTreeMap<_,_>>(),"clearance":js(&self.clearance),"route_checks":self.details})
    }
}
pub fn nonalternating(word: &[String]) -> bool {
    let labels: Vec<_> = word.iter().collect::<BTreeSet<_>>().into_iter().collect();
    for (i, a) in labels.iter().enumerate() {
        for b in &labels[i + 1..] {
            let mut prev = None;
            let mut runs = 0;
            for c in word {
                if c == *a || c == *b {
                    if prev != Some(c) {
                        runs += 1;
                        prev = Some(c)
                    }
                }
            }
            if runs >= 4 {
                return false;
            }
        }
    }
    true
}
pub fn coalesce(rectangles: &[Rect]) -> Vec<Rect> {
    let mut rects: BTreeSet<_> = rectangles.iter().cloned().collect();
    for fixed in [0, 1, 0] {
        let varying = 1 - fixed;
        let mut groups: BTreeMap<Interval, Vec<Interval>> = BTreeMap::new();
        for r in rects {
            groups
                .entry(r[fixed].clone())
                .or_default()
                .push(r[varying].clone());
        }
        rects = BTreeSet::new();
        for (f, ivs) in groups {
            for iv in merge_intervals(ivs) {
                let r = if fixed == 0 {
                    [f.clone(), iv]
                } else {
                    [iv, f.clone()]
                };
                rects.insert(r);
            }
        }
    }
    rects.into_iter().collect()
}
struct RoutingState {
    remaining: BTreeSet<usize>,
    cores: Vec<usize>,
    outlines: BTreeMap<usize, Vec<Point>>,
    material: BTreeMap<usize, Vec<Rect>>,
    xs: Vec<Q>,
    widths: Vec<Q>,
    y: Q,
    rho: Q,
    operations: Vec<Value>,
    arches: usize,
}
impl RoutingState {
    fn lane(
        &mut self,
        a: &Q,
        b: &Q,
        height: &Q,
        rad: &Q,
        skip: Option<usize>,
        leads: &Leads,
    ) -> Result<Vec<Point>, String> {
        let positive = b > a;
        let lo = a.clone().min(b.clone());
        let hi = a.clone().max(b.clone());
        let d = rad * frac(3, 4);
        let mut crossed: Vec<_> = self
            .remaining
            .iter()
            .copied()
            .filter(|i| {
                Some(*i) != skip
                    && lo <= &leads.slots[*i] - &leads.width - &d
                    && &leads.slots[*i] + &leads.width + &d <= hi
            })
            .collect();
        crossed.sort_by(|i, j| {
            if positive {
                leads.slots[*i].cmp(&leads.slots[*j])
            } else {
                leads.slots[*j].cmp(&leads.slots[*i])
            }
        });
        let mut result = vec![[a.clone(), height.clone()]];
        for i in crossed {
            let mut arc = arch_path(&self.outlines[&i], &d, &leads.bus)?;
            if !positive {
                arc.reverse()
            }
            result.push([arc[0][0].clone(), height.clone()]);
            let end = arc.last().unwrap()[0].clone();
            result.extend(arc);
            result.push([end, height.clone()]);
            self.arches += 1;
        }
        result.push([b.clone(), height.clone()]);
        Ok(result)
    }
    fn step(&mut self, i: usize, c: usize, hop: bool, leads: &Leads) -> Result<(), String> {
        let old_y = self.y.clone();
        self.y = (&old_y + &leads.bottom) / q(2);
        let level = (&old_y + &self.y) / q(2);
        let radius = self.widths[c]
            .clone()
            .min(&self.rho / q(20))
            .min((&old_y - &self.y) / q(20));
        let old_x = self.xs[c].clone();
        for other in &self.cores {
            if !hop || *other != c {
                self.material.get_mut(other).unwrap().push([
                    [
                        &self.xs[*other] - &self.widths[*other],
                        &self.xs[*other] + &self.widths[*other],
                    ],
                    [self.y.clone(), old_y.clone()],
                ]);
            }
        }
        let rho = self.rho.clone();
        if hop {
            let new_x = &leads.slots[i]
                + (&leads.width + &rho * frac(3, 4))
                    * q(if old_x < leads.slots[i] { 1 } else { -1 });
            let mut chain = vec![[old_x.clone(), old_y]];
            chain.extend(self.lane(&old_x, &new_x, &level, &rho, None, leads)?);
            chain.push([new_x.clone(), self.y.clone()]);
            self.material
                .get_mut(&c)
                .unwrap()
                .extend(tube(&chain, &radius, Some(&self.y))?);
            self.xs[c] = new_x;
            self.widths[c] = radius;
        } else {
            let mut chain = self.lane(&old_x, &leads.slots[i], &level, &rho, Some(i), leads)?;
            chain.push([leads.slots[i].clone(), leads.bus.clone()]);
            self.material.get_mut(&c).unwrap().extend(tube(
                &chain,
                &radius,
                Some(&(&level - &radius)),
            )?);
            self.material.get_mut(&c).unwrap().extend(tube(
                &leads.paths[i],
                &leads.width,
                Some(&leads.bus),
            )?);
            self.remaining.remove(&i);
        }
        self.operations
            .push(json!({"kind":if hop{"hop"}else{"merge"},"pole":i,"core":c,"bus_y":js(&self.y)}));
        self.rho /= q(2);
        let mut order = self.cores.clone();
        order.sort_by(|i, j| self.xs[*i].cmp(&self.xs[*j]));
        if order != self.cores {
            return Err("finger move changed core order".into());
        }
        Ok(())
    }
}
pub fn route(raw_gates: &[Value], domain: Option<Rect>) -> Result<Route, String> {
    let gates = raw_gates
        .iter()
        .map(Gate::parse)
        .collect::<Result<Vec<_>, _>>()?;
    let n = gates.len();
    if n == 0 {
        return Ok(Route {
            rectangles: BTreeMap::new(),
            clearance: q(1),
            details: json!({"method":"pole-finger-nested-comb","gates":0,"hops":0,"merges":0,"search_nodes":0}),
        });
    }
    let domain = domain.unwrap_or_else(|| {
        let lo: [Q; 2] =
            std::array::from_fn(|a| gates.iter().map(|g| g.rect[a][0].clone()).min().unwrap());
        let hi: [Q; 2] =
            std::array::from_fn(|a| gates.iter().map(|g| g.rect[a][1].clone()).max().unwrap());
        let margin = q(10).max(&hi[0] - &lo[0]).max(&hi[1] - &lo[1]);
        std::array::from_fn(|a| [&lo[a] - &margin, &hi[a] + &margin])
    });
    let obstacles: Vec<_> = gates
        .iter()
        .map(|g| {
            let mut b = g.rect.clone();
            if g.strip {
                let axis = (g.side.as_bytes()[1] - b'0') as usize;
                let end = usize::from(!g.side.starts_with('+'));
                b[axis][end] = domain[axis][end].clone();
            }
            b
        })
        .collect();
    let leads = build_leads(&gates, &obstacles, &domain)?;
    let labels: Vec<_> = gates.iter().map(|g| g.label.clone()).collect();
    let mut cores: Vec<_> = (0..n).filter(|i| gates[*i].strip).collect();
    for label in labels.iter().collect::<BTreeSet<_>>() {
        if !cores.iter().any(|i| labels[*i] == *label) {
            cores.push(labels.iter().position(|a| a == label).unwrap());
        }
    }
    cores.sort_by(|i, j| leads.slots[*i].cmp(&leads.slots[*j]));
    let word: Vec<_> = cores.iter().map(|i| labels[*i].clone()).collect();
    if !nonalternating(&word) {
        return Err("boundary core word alternates".into());
    }
    let remaining: BTreeSet<_> = (0..n).filter(|i| !cores.contains(i)).collect();
    let outlines = remaining
        .iter()
        .map(|i| {
            Ok((
                *i,
                pole_outline(&gates[*i].rect, &leads.paths[*i], &leads.width, &leads.bus)?,
            ))
        })
        .collect::<Result<BTreeMap<_, _>, String>>()?;
    let material = cores
        .iter()
        .map(|c| Ok((*c, tube(&leads.paths[*c], &leads.width, Some(&leads.bus))?)))
        .collect::<Result<BTreeMap<_, _>, String>>()?;
    let mut state = RoutingState {
        remaining,
        cores: cores.clone(),
        outlines,
        material,
        xs: leads.slots.clone(),
        widths: vec![leads.width.clone(); n],
        y: leads.bus.clone(),
        rho: leads.rho.clone(),
        operations: vec![],
        arches: 0,
    };
    while !state.remaining.is_empty() {
        let mut pairs = Vec::new();
        for i in &state.remaining {
            for c in &cores {
                if labels[*i] != labels[*c] {
                    continue;
                }
                let lo = leads.slots[*i].clone().min(state.xs[*c].clone());
                let hi = leads.slots[*i].clone().max(state.xs[*c].clone());
                let rank = state
                    .remaining
                    .iter()
                    .filter(|j| lo < leads.slots[**j] && leads.slots[**j] < hi)
                    .count()
                    + cores
                        .iter()
                        .filter(|j| lo < state.xs[**j] && state.xs[**j] < hi)
                        .count();
                pairs.push((rank, (&state.xs[*c] - &leads.slots[*i]).abs(), *i, *c));
            }
        }
        let (_, _, i, target) = pairs
            .into_iter()
            .min()
            .ok_or("pole lacks a matching core")?;
        loop {
            let lo = state.xs[target].clone().min(leads.slots[i].clone());
            let hi = state.xs[target].clone().max(leads.slots[i].clone());
            let nearest = cores
                .iter()
                .copied()
                .filter(|c| *c != target && lo < state.xs[*c] && state.xs[*c] < hi)
                .min_by_key(|c| (&state.xs[*c] - &leads.slots[i]).abs());
            if let Some(c) = nearest {
                state.step(i, c, true, &leads)?
            } else {
                break;
            }
        }
        state.step(i, target, false, &leads)?;
    }
    let mut occurrences: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (j, c) in cores.iter().enumerate() {
        occurrences.entry(labels[*c].clone()).or_default().push(j)
    }
    let spans: BTreeMap<_, _> = occurrences
        .iter()
        .map(|(a, js)| (a.clone(), js.last().unwrap() - js[0]))
        .collect();
    let mut order: Vec<_> = occurrences.keys().cloned().collect();
    order.sort_by_key(|a| (spans[a], occurrences[a][0]));
    let rung = (&state.y - &leads.bottom) / q((2 * (cores.len() + 1)) as i64);
    let slot_gap = cores
        .windows(2)
        .map(|c| &state.xs[c[1]] - &state.xs[c[0]] - &state.widths[c[0]] - &state.widths[c[1]])
        .chain([q(1)])
        .min()
        .unwrap();
    for label in &order {
        let cs: Vec<_> = occurrences[label].iter().map(|j| cores[*j]).collect();
        let depth = &state.y - q((spans[label] + 1) as i64) * &rung;
        let radius = cs
            .iter()
            .map(|c| &state.widths[*c] / q(2))
            .chain([&rung / q(10), &slot_gap / q(10)])
            .min()
            .unwrap();
        state.material.get_mut(&cs[0]).unwrap().extend(tube(
            &[
                [state.xs[cs[0]].clone(), depth.clone()],
                [state.xs[*cs.last().unwrap()].clone(), depth.clone()],
            ],
            &radius,
            None,
        )?);
        for c in cs {
            state.material.get_mut(&c).unwrap().extend(tube(
                &[
                    [state.xs[c].clone(), state.y.clone()],
                    [state.xs[c].clone(), depth.clone()],
                ],
                &radius,
                None,
            )?);
        }
    }
    let mut output: BTreeMap<String, Vec<Rect>> = BTreeMap::new();
    for c in &cores {
        output
            .entry(labels[*c].clone())
            .or_default()
            .extend(state.material.remove(c).unwrap());
    }
    for rs in output.values_mut() {
        *rs = coalesce(rs)
    }
    let mut gaps = vec![q(1), state.rho.clone()];
    for axis in 0..2 {
        let cuts: Vec<_> = output
            .values()
            .flatten()
            .chain(&obstacles)
            .flat_map(|r| r[axis].clone())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        gaps.extend(cuts.windows(2).map(|w| &w[1] - &w[0]));
    }
    let gap = gaps.into_iter().filter(|g| *g > q(0)).min().unwrap();
    let details = json!({"method":"pole-finger-nested-comb","gates":n,"cores":cores,"core_word":word,"nesting_order":order,"hops":state.operations.iter().filter(|o|o["kind"]=="hop").count(),"merges":state.operations.iter().filter(|o|o["kind"]=="merge").count(),"arches":state.arches,"search_nodes":0,"operations":state.operations,"lead_paths":points_json(&leads.paths),"lead_segments":leads.segments,"pole_vertices":state.outlines.iter().map(|(i,p)|(i.to_string(),p.len())).collect::<BTreeMap<_,_>>(),"collar_half_width":js(&leads.width),"domain":rect_json(&domain),"rectangle_count":output.values().map(Vec::len).sum::<usize>()});
    Ok(Route {
        rectangles: output,
        clearance: gap / q(100),
        details,
    })
}
