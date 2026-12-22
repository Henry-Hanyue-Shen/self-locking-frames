use crate::exact::*;
use serde_json::{json, Value};
use std::collections::BTreeSet;

fn labels(v: &Value) -> Result<BTreeSet<String>, String> {
    arr(v)?.iter().map(label).collect()
}
fn path(v: &Value) -> Result<Value, String> {
    let ray = v.as_str().ok_or("invalid recorded ray")?;
    let r = ray.as_bytes();
    if r.len() != 2 || !b"+-".contains(&r[0]) || !b"xyz".contains(&r[1]) {
        return Err("invalid recorded ray".into());
    }
    Ok(
        json!([{"axis":b"xyz".iter().position(|x|*x==r[1]).unwrap(),"sign":if r[0]==b'+'{1}else{-1},"distance":null}]),
    )
}
fn release(node: &Value, depth: usize) -> Result<Value, String> {
    if depth > 512 {
        return Err("release tree nesting exceeds input bound".into());
    }
    if let Some(leaf) = node.get("leaf") {
        if node["parts"] != json!([leaf]) {
            return Err("malformed recorded leaf".into());
        }
        return Ok(json!({"part":leaf}));
    }
    if labels(&node["moving"])? != labels(&node["left"]["parts"])? {
        return Err("recorded moving group differs from left child".into());
    }
    if labels(&node["stationary"])? != labels(&node["right"]["parts"])? {
        return Err("recorded stationary group differs from right child".into());
    }
    Ok(
        json!({"moving":node["moving"],"children":[release(&node["left"],depth+1)?,release(&node["right"],depth+1)?],"path":path(&node["dir"])?}),
    )
}
pub fn adapt(record: &Value) -> Result<Value, String> {
    if record.get("solids").is_none() {
        return Ok(record.clone());
    }
    if !record["integer_scale"].is_number() {
        return Err("invalid integer scale".into());
    }
    let scale = parse(&record["integer_scale"])?;
    if !scale.is_integer() || scale <= q(0) {
        return Err("invalid integer scale".into());
    }
    let epsilon = parse(&record["validations"]["local_masks"]["epsilon"])?;
    let panels = record.get("input_panels").unwrap_or(&record["panels"]);
    let mut frame = Vec::new();
    for p in arr(panels)? {
        let normal = axis(&p["n"])?;
        let support = parse(&p["c"])?;
        let mut b = Vec::new();
        for i in 0..3 {
            b.push(if i == normal {
                json!([js(&support), js(&support)])
            } else {
                let iv = interval(&p["ext"][i.to_string()], false)?;
                iv_json(&iv)
            })
        }
        frame.push(json!({"id":p["name"],"normal":normal,"support":js(&support),"bounds":b}));
    }
    let pins = arr(&record["pins"])?;
    let pin_names = pins
        .iter()
        .map(|p| label(&p["name"]))
        .collect::<Result<BTreeSet<_>, _>>()?;
    if pin_names.len() != pins.len() || pin_names != labels(&record["keys"])? {
        return Err("recorded keys differ from pins".into());
    }
    let solids = record["solids"]
        .as_object()
        .ok_or("expected solids object")?;
    let mut parts = Vec::new();
    for (name, boxes) in solids {
        let profile = &record["profiles"][name];
        let mut rational = Vec::new();
        for b in arr(boxes)? {
            for iv in arr(b)? {
                for coordinate in arr(iv)? {
                    if !coordinate.is_number() || !parse(coordinate)?.is_integer() {
                        return Err("solid coordinates must be JSON integers".into());
                    }
                }
            }
            let b = box3(b, false)?;
            rational.push(box_json(&std::array::from_fn(|i| {
                [&b[i][0] / &scale, &b[i][1] / &scale]
            })))
        }
        let mut part = json!({"id":name,"normal":profile["normal"],"support":js(&parse(&profile["centre"])?),"boxes":rational});
        if let Some(pin) = pins.iter().find(|p| p["name"].as_str() == Some(name)) {
            part["host"] = json!([pin["tenon"], pin["mortise"]])
        }
        parts.push(part);
    }
    let mut schedule = release(&record["release_tree"], 0)?;
    let steps: Vec<_> = arr(&record["validations"]["raysafe"]["steps"])?
        .iter()
        .filter(|s| s["kind"] == "key")
        .collect();
    if steps.len() != pin_names.len() {
        return Err("wrong number of recorded key steps".into());
    }
    let mut remaining: BTreeSet<_> = solids.keys().cloned().collect();
    let mut removed = Vec::new();
    for s in steps {
        let moving = arr(&s["moving"])?;
        if moving.len() != 1 {
            return Err("a key step is not a singleton".into());
        }
        let key = label(&moving[0])?;
        if !pin_names.contains(&key) || !remaining.remove(&key) {
            return Err("invalid or repeated key step".into());
        }
        if labels(&s["stationary"])? != remaining {
            return Err("recorded key step has the wrong stationary set".into());
        }
        let pin = pins.iter().find(|p| p["name"] == key).unwrap();
        if s["dir"] != pin["pull"] {
            return Err("recorded key pull is inconsistent".into());
        }
        removed.push((key, s["dir"].clone()));
    }
    for (key, ray) in removed.into_iter().rev() {
        schedule = json!({"moving":[key],"children":[{"part":key},schedule],"path":path(&ray)?});
    }
    Ok(
        json!({"h":js(&(epsilon/q(2))),"frame":{"panels":frame},"parts":parts,"keys":record["keys"],"schedule":schedule}),
    )
}
