// exact7.rs -- ENGINE-side exact rung (DESIGN_THIN 2.1).  Rational simplex (num-bigint) on the dual tableau
//   max  -sum_i b_i lam_i - sum_v u_v   s.t.  for each v:  -sum_i a_iv lam_i + u_v - s_v = -g_v ,  lam,u,s >= 0
// (rows r_i(x) = b_i + a_i.x >= 0, box [0,1]^nv; min of g over the cell = g_0 + optimum).  Warm start from a given basis.
// Every positive answer is re-verified by an exact BigInt identity:  d*g - sum mu_i r_i  has  e_0 + sum_v min(e_v,0) >= 0.
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
type Q = BigRational;
fn qi(x: i128) -> Q { Q::from_integer(BigInt::from(x)) }

pub enum Fx { True, False, Empty, Unknown }

fn ident_ok(rows: &[Vec<i128>], g: &[i128], nv: usize, d: &BigInt, mu: &[BigInt], strict: bool) -> bool {
    let mut e: Vec<BigInt> = (0..=nv).map(|t| d * BigInt::from(g[t])).collect();
    for (i, m) in mu.iter().enumerate() { if m.is_zero() { continue; } if m.is_negative() { return false; } for t in 0..=nv { e[t] -= m * BigInt::from(rows[i][t]); } }
    let mut lo = e[0].clone(); for v in 0..nv { if e[1 + v].is_negative() { lo += &e[1 + v]; } }
    if strict { lo.is_positive() } else { !lo.is_negative() }
}
fn to_int(v: &[Q]) -> (Vec<BigInt>, BigInt) {
    let mut l = BigInt::one(); for x in v { let dn = x.denom().clone(); let g = num_integer::Integer::gcd(&l, &dn); l = &l / &g * dn; }
    (v.iter().map(|x| (x * Q::from_integer(l.clone())).to_integer()).collect(), l)
}

pub fn decide(rows: &[Vec<i128>], g: &[i128], nv: usize, warm: &[usize]) -> Fx {
    let m = rows.len(); let nc = m + 2 * nv;
    let mut t: Vec<Vec<Q>> = vec![vec![Q::zero(); nc + 1]; nv]; let mut basis = vec![0usize; nv];
    for v in 0..nv {
        let rhs = -g[1 + v]; let fl = rhs < 0; let sg: i128 = if fl { -1 } else { 1 };
        for i in 0..m { t[v][i] = qi(sg * (-rows[i][1 + v])); }
        t[v][m + v] = qi(sg); t[v][m + nv + v] = qi(-sg); t[v][nc] = qi(sg * rhs);
        basis[v] = if fl { m + nv + v } else { m + v };
    }
    let pivot = |t: &mut Vec<Vec<Q>>, r: usize, qc: usize| {
        let piv = t[r][qc].clone(); for j in 0..=nc { t[r][j] = &t[r][j] / &piv; }
        for i in 0..nv { if i != r { let f = t[i][qc].clone(); if !f.is_zero() { for j in 0..=nc { let x = &f * &t[r][j]; t[i][j] -= x; } } } }
    };
    // warm start: bring the warm columns into the basis; keep it only if primal feasible (rhs >= 0)
    if warm.len() == nv && warm.iter().all(|&c| c < nc) {
        let (t0, b0) = (t.clone(), basis.clone()); let mut ok = true;
        for (r, &c) in warm.iter().enumerate() { if basis.contains(&c) { continue; }
            // choose a row whose basic variable is not a warm column and has nonzero entry
            let mut rr = usize::MAX; for i in 0..nv { if !warm.contains(&basis[i]) && !t[i][c].is_zero() { rr = i; break; } }
            let _ = r; if rr == usize::MAX { ok = false; break; } pivot(&mut t, rr, c); basis[rr] = c; }
        if !ok || (0..nv).any(|i| t[i][nc].is_negative()) { t = t0; basis = b0; }
    }
    let mut cost = vec![Q::zero(); nc]; for i in 0..m { cost[i] = qi(-rows[i][0]); } for v in 0..nv { cost[m + v] = qi(-1); }
    let mut d = vec![Q::zero(); nc + 1];
    for j in 0..nc { let mut s = cost[j].clone(); for r in 0..nv { s -= &cost[basis[r]] * &t[r][j]; } d[j] = s; }
    let mut obj = Q::zero(); for r in 0..nv { obj += &cost[basis[r]] * &t[r][nc]; } d[nc] = -obj;
    let mut it = 0usize;
    loop {
        it += 1; if it > 100_000 { return Fx::Unknown; }
        let bland = it > 200;
        let mut qc = usize::MAX; let mut best = Q::zero();
        for j in 0..nc { if d[j].is_positive() && (qc == usize::MAX || (!bland && d[j] > best)) { qc = j; best = d[j].clone(); if bland { break; } } }
        if qc == usize::MAX { break; }
        let mut r = usize::MAX; let mut th = Q::zero();
        for i in 0..nv { if t[i][qc].is_positive() { let x = &t[i][nc] / &t[i][qc]; if r == usize::MAX || x < th || (x == th && basis[i] < basis[r]) { th = x; r = i; } } }
        if r == usize::MAX { // dual unbounded: the cell is empty; ray -> emptiness certificate, verified exactly
            let mut lam = vec![Q::zero(); m]; if qc < m { lam[qc] = Q::one(); }
            for i in 0..nv { if basis[i] < m { lam[basis[i]] = -t[i][qc].clone(); } }
            let (mu, _) = to_int(&lam); let zero_g = vec![0i128; nv + 1];
            return if ident_ok(rows, &zero_g, nv, &BigInt::zero(), &mu, true) { Fx::Empty } else { Fx::Unknown };
        }
        pivot(&mut t, r, qc);
        let f = d[qc].clone(); for j in 0..=nc { let x = &f * &t[r][j]; d[j] -= x; }
        basis[r] = qc;
    }
    let phi = qi(g[0]) - &d[nc];
    if phi.is_negative() { return Fx::False; }
    let mut lam = vec![Q::zero(); m]; for r in 0..nv { if basis[r] < m { lam[basis[r]] = t[r][nc].clone(); } }
    let (mu, l) = to_int(&lam);
    if ident_ok(rows, g, nv, &l, &mu, false) { Fx::True } else { Fx::Unknown }
}

/// exact minimiser: Some((min value of g over the cell, a minimising point x)) if the cell is nonempty; the point is re-verified
/// exactly (all rows >= 0, x in the box, g(x) = value).  None if the cell is empty or anything fails to verify.
pub fn argmin(rows: &[Vec<i128>], g: &[i128], nv: usize) -> Option<(BigRational, Vec<BigRational>)> {
    let m = rows.len(); let nc = m + 2 * nv;
    let mut t: Vec<Vec<Q>> = vec![vec![Q::zero(); nc + 1]; nv]; let mut basis = vec![0usize; nv];
    for v in 0..nv {
        let rhs = -g[1 + v]; let fl = rhs < 0; let sg: i128 = if fl { -1 } else { 1 };
        for i in 0..m { t[v][i] = qi(sg * (-rows[i][1 + v])); }
        t[v][m + v] = qi(sg); t[v][m + nv + v] = qi(-sg); t[v][nc] = qi(sg * rhs);
        basis[v] = if fl { m + nv + v } else { m + v };
    }
    let mut cost = vec![Q::zero(); nc]; for i in 0..m { cost[i] = qi(-rows[i][0]); } for v in 0..nv { cost[m + v] = qi(-1); }
    let mut d = vec![Q::zero(); nc + 1];
    for j in 0..nc { let mut s = cost[j].clone(); for r in 0..nv { s -= &cost[basis[r]] * &t[r][j]; } d[j] = s; }
    let mut obj = Q::zero(); for r in 0..nv { obj += &cost[basis[r]] * &t[r][nc]; } d[nc] = -obj;
    let mut it = 0usize;
    loop {
        it += 1; if it > 100_000 { return None; }
        let bland = it > 200;
        let mut qc = usize::MAX; let mut best = Q::zero();
        for j in 0..nc { if d[j].is_positive() && (qc == usize::MAX || (!bland && d[j] > best)) { qc = j; best = d[j].clone(); if bland { break; } } }
        if qc == usize::MAX { break; }
        let mut r = usize::MAX; let mut th = Q::zero();
        for i in 0..nv { if t[i][qc].is_positive() { let x = &t[i][nc] / &t[i][qc]; if r == usize::MAX || x < th || (x == th && basis[i] < basis[r]) { th = x; r = i; } } }
        if r == usize::MAX { return None; }
        let piv = t[r][qc].clone(); for j in 0..=nc { t[r][j] = &t[r][j] / &piv; }
        for i in 0..nv { if i != r { let f = t[i][qc].clone(); if !f.is_zero() { for j in 0..=nc { let x = &f * &t[r][j]; t[i][j] -= x; } } } }
        let f = d[qc].clone(); for j in 0..=nc { let x = &f * &t[r][j]; d[j] -= x; }
        basis[r] = qc;
    }
    let phi = qi(g[0]) - &d[nc];
    // primal point: x_v = -(reduced cost of s_v); try both sign conventions, keep the one that verifies
    for sgn in [-1i128, 1] {
        let x: Vec<Q> = (0..nv).map(|v| &d[m + nv + v] * qi(sgn)).collect();
        if x.iter().any(|z| z.is_negative() || *z > Q::one()) { continue; }
        let ok = rows.iter().all(|r| { let mut s = qi(r[0]); for v in 0..nv { s += qi(r[1 + v]) * &x[v]; } !s.is_negative() });
        let mut gv = qi(g[0]); for v in 0..nv { gv += qi(g[1 + v]) * &x[v]; }
        if ok && gv == phi { return Some((phi, x)); }
    }
    None
}
pub fn is_empty(rows: &[Vec<i128>], nv: usize) -> bool { let g = vec![0i128; nv + 1]; matches!(decide(rows, &g, nv, &[]), Fx::Empty) }
pub fn qf(x: &BigRational) -> f64 { num_traits::ToPrimitive::to_f64(x).unwrap_or(f64::NAN) }
pub fn eval(r: &[i128], x: &[BigRational], nv: usize) -> BigRational { let mut s = qi(r[0]); for v in 0..nv { s += qi(r[1 + v]) * &x[v]; } s }
