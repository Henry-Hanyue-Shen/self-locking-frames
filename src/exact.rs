use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};
use serde_json::{json, Value};
use std::str::FromStr;

pub type Q = BigRational;
pub type Interval = [Q; 2];
pub type Box3 = [Interval; 3];
pub type Rect = [Interval; 2];
pub fn q(n: i64) -> Q {
    Q::from_integer(BigInt::from(n))
}
pub fn frac(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}
pub fn parse(v: &Value) -> Result<Q, String> {
    match v {
        Value::String(s) => parse_str(s),
        Value::Number(n) => {
            let s = n.to_string();
            if s.contains(['.', 'e', 'E']) {
                Err("coordinates must be integers or rational strings".into())
            } else {
                parse_str(&s)
            }
        }
        _ => Err("coordinates must be integers or rational strings".into()),
    }
}
pub fn parse_str(s: &str) -> Result<Q, String> {
    let s = s.trim();
    if let Some((a, b)) = s.split_once('/') {
        let a = BigInt::from_str(a.trim()).map_err(|_| "invalid rational numerator")?;
        let b = BigInt::from_str(b.trim()).map_err(|_| "invalid rational denominator")?;
        if b.is_zero() {
            return Err("rational denominator is zero".into());
        }
        return Ok(Q::new(a, b));
    }
    let (mantissa, exp) = match s.split_once(['e', 'E']) {
        Some((a, b)) => (a, b.parse::<i32>().map_err(|_| "invalid decimal exponent")?),
        None => (s, 0),
    };
    if exp.unsigned_abs() > 100000 {
        return Err("decimal exponent exceeds input bound".into());
    }
    let (digits, places) = if let Some((a, b)) = mantissa.split_once('.') {
        (format!("{a}{b}"), b.len() as i32)
    } else {
        (mantissa.to_string(), 0)
    };
    let n = BigInt::from_str(&digits).map_err(|_| "invalid rational")?;
    let power = exp - places;
    Ok(if power >= 0 {
        Q::from_integer(n * BigInt::from(10).pow(power as u32))
    } else {
        Q::new(n, BigInt::from(10).pow((-power) as u32))
    })
}
pub fn js(x: &Q) -> Value {
    Value::String(x.to_string())
}
pub fn iv_json(x: &Interval) -> Value {
    json!([x[0].to_string(), x[1].to_string()])
}
pub fn rect_json(x: &Rect) -> Value {
    json!([iv_json(&x[0]), iv_json(&x[1])])
}
pub fn box_json(x: &Box3) -> Value {
    json!([iv_json(&x[0]), iv_json(&x[1]), iv_json(&x[2])])
}
pub fn arr(v: &Value) -> Result<&Vec<Value>, String> {
    v.as_array().ok_or_else(|| "expected an array".into())
}
pub fn label(v: &Value) -> Result<String, String> {
    v.as_str()
        .filter(|s| !s.is_empty())
        .map(str::to_string)
        .ok_or_else(|| "part ids must be nonempty strings".into())
}
pub fn axis(v: &Value) -> Result<usize, String> {
    v.as_u64()
        .filter(|i| *i < 3)
        .map(|i| i as usize)
        .ok_or_else(|| "axis must be an integer in {0,1,2}".into())
}
pub fn interval(v: &Value, degenerate: bool) -> Result<Interval, String> {
    let a = arr(v)?;
    if a.len() != 2 {
        return Err("a coordinate interval must have two endpoints".into());
    }
    let lo = parse(&a[0])?;
    let hi = parse(&a[1])?;
    if lo > hi || (!degenerate && lo == hi) {
        return Err("part boxes must have positive volume (frame bounds may be degenerate)".into());
    }
    Ok([lo, hi])
}
pub fn box3(v: &Value, degenerate: bool) -> Result<Box3, String> {
    let a = arr(v)?;
    if a.len() != 3 {
        return Err("a box must have three coordinate intervals".into());
    }
    Ok([
        interval(&a[0], degenerate)?,
        interval(&a[1], degenerate)?,
        interval(&a[2], degenerate)?,
    ])
}
pub fn overlap(a: &Box3, b: &Box3) -> Box3 {
    std::array::from_fn(|i| {
        [
            a[i][0].clone().max(b[i][0].clone()),
            a[i][1].clone().min(b[i][1].clone()),
        ]
    })
}
pub fn touch(a: &Box3, b: &Box3) -> bool {
    (0..3).all(|i| a[i][0] <= b[i][1] && b[i][0] <= a[i][1])
}
pub fn midpoint(iv: &Interval) -> Q {
    (&iv[0] + &iv[1]) / q(2)
}
pub fn point(b: &Box3) -> Value {
    json!(b
        .iter()
        .map(|iv| midpoint(iv).to_string())
        .collect::<Vec<_>>())
}
pub fn bounds(boxes: &[Box3]) -> Box3 {
    std::array::from_fn(|i| {
        [
            boxes.iter().map(|b| b[i][0].clone()).min().unwrap(),
            boxes.iter().map(|b| b[i][1].clone()).max().unwrap(),
        ]
    })
}
pub fn projection(b: &Box3, axis: usize) -> Rect {
    let a: Vec<_> = (0..3).filter(|i| *i != axis).collect();
    [b[a[0]].clone(), b[a[1]].clone()]
}
pub fn extrude(r: &Rect, axis: usize, support: &Q, h: &Q) -> Box3 {
    let mut j = 0;
    std::array::from_fn(|i| {
        if i == axis {
            [support - h, support + h]
        } else {
            let iv = r[j].clone();
            j += 1;
            iv
        }
    })
}
pub fn shift(b: &Box3, offset: &[Q; 3]) -> Box3 {
    std::array::from_fn(|i| [&b[i][0] + &offset[i], &b[i][1] + &offset[i]])
}
pub fn zeros() -> [Q; 3] {
    std::array::from_fn(|_| Q::zero())
}
pub fn one() -> Q {
    Q::one()
}
