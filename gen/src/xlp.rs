// xlp.rs -- CHECKER-side exact rung, written independently of the engine's (eng7/src/exact7.rs uses the dual tableau with a warm start;
// this file solves the PRIMAL by a two-phase bounded simplex).  Problem: min g(x) over P = {x in [0,1]^nv : r_i(x) = b_i + a_i.x >= 0}.
// Standard form, all variables >= 0:  x_v (v<nv), w_v (x_v + w_v = 1), s_i (a_i.x - s_i = -b_i), artificials z_i where needed.
// Every verdict that is not FALSE is turned into integer multipliers taken from the reduced costs of the s_i columns and re-verified by
// an exact BigInt identity; nothing is accepted on the simplex alone.
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
type Q = BigRational;
fn qi(x: i128) -> Q { Q::from_integer(BigInt::from(x)) }

pub enum Verdict { Proved, ProvedEmpty, False(Vec<Q>), Unverified(String) }

/// e = d*g - sum mu_i r_i ; returns min over the box of e (e_0 + sum of negative linear parts)
fn box_min(rows: &[Vec<i128>], g: &[i128], nv: usize, d: &BigInt, mu: &[BigInt]) -> BigInt {
    let mut e: Vec<BigInt> = (0..=nv).map(|t| d * BigInt::from(g[t])).collect();
    for (i, m) in mu.iter().enumerate() { if m.is_zero() { continue; } for t in 0..=nv { e[t] -= m * BigInt::from(rows[i][t]); } }
    let mut lo = e[0].clone(); for v in 0..nv { if e[1 + v].is_negative() { lo += &e[1 + v]; } } lo
}
fn integerise(v: &[Q]) -> (Vec<BigInt>, BigInt) {
    let mut l = BigInt::one(); for x in v { let dn = x.denom().clone(); let gg = num_integer::Integer::gcd(&l, &dn); l = &l / &gg * dn; }
    (v.iter().map(|x| (x * Q::from_integer(l.clone())).to_integer()).collect(), l)
}

struct Tab { a: Vec<Vec<Q>>, rhs: Vec<Q>, basis: Vec<usize>, ncol: usize }
impl Tab {
    fn pivot(&mut self, r: usize, c: usize) {
        let p = self.a[r][c].clone();
        for j in 0..self.ncol { self.a[r][j] = &self.a[r][j] / &p; } self.rhs[r] = &self.rhs[r] / &p;
        for i in 0..self.a.len() { if i == r { continue; } let f = self.a[i][c].clone(); if f.is_zero() { continue; }
            for j in 0..self.ncol { let x = &f * &self.a[r][j]; self.a[i][j] -= x; } let x = &f * &self.rhs[r]; self.rhs[i] -= x; }
        self.basis[r] = c;
    }
    /// minimise cost.x over the current basis; allowed[j] false = column may not enter. Returns (value, reduced costs) or None if unbounded.
    fn minimise(&mut self, cost: &[Q], allowed: &[bool]) -> Option<(Q, Vec<Q>)> {
        let mut it = 0usize;
        loop {
            it += 1; if it > 200_000 { return None; }
            let bland = it > 200;
            let m = self.a.len();
            // reduced costs d_j = c_j - c_B B^-1 A_j  (tableau already holds B^-1 A)
            let mut d = vec![Q::zero(); self.ncol];
            for j in 0..self.ncol { let mut s = cost[j].clone(); for i in 0..m { if !self.a[i][j].is_zero() { s -= &cost[self.basis[i]] * &self.a[i][j]; } } d[j] = s; }
            let mut q = usize::MAX;
            for j in 0..self.ncol { if !allowed[j] || !d[j].is_negative() { continue; } if q == usize::MAX || (!bland && d[j] < d[q]) { q = j; if bland { break; } } }
            if q == usize::MAX { let mut v = Q::zero(); for i in 0..m { v += &cost[self.basis[i]] * &self.rhs[i]; } return Some((v, d)); }
            let mut r = usize::MAX; let mut th = Q::zero();
            for i in 0..m { if self.a[i][q].is_positive() { let x = &self.rhs[i] / &self.a[i][q]; if r == usize::MAX || x < th || (x == th && self.basis[i] < self.basis[r]) { th = x; r = i; } } }
            if r == usize::MAX { return None; }
            self.pivot(r, q);
        }
    }
}

pub fn decide(rows: &[Vec<i128>], g: &[i128], nv: usize) -> Verdict {
    let m = rows.len();
    // columns: x 0..nv, w nv..2nv, s 2nv..2nv+m, z 2nv+m..2nv+2m
    let (cx, cw, cs, cz) = (0usize, nv, 2 * nv, 2 * nv + m); let ncol = 2 * nv + 2 * m;
    let mut a = Vec::new(); let mut rhs = Vec::new(); let mut basis = Vec::new();
    for v in 0..nv { let mut row = vec![Q::zero(); ncol]; row[cx + v] = Q::one(); row[cw + v] = Q::one(); a.push(row); rhs.push(Q::one()); basis.push(cw + v); }
    for i in 0..m {
        let mut row = vec![Q::zero(); ncol]; let b = rows[i][0];
        if b >= 0 { // -a_i.x + s_i = b_i  (s_i basic)
            for v in 0..nv { row[cx + v] = qi(-rows[i][1 + v]); } row[cs + i] = Q::one(); rhs.push(qi(b)); basis.push(cs + i);
        } else {    // a_i.x - s_i + z_i = -b_i  (z_i basic)
            for v in 0..nv { row[cx + v] = qi(rows[i][1 + v]); } row[cs + i] = -Q::one(); row[cz + i] = Q::one(); rhs.push(qi(-b)); basis.push(cz + i);
        }
        a.push(row);
    }
    let mut t = Tab { a, rhs, basis, ncol };
    // phase 1: min sum z
    let mut c1 = vec![Q::zero(); ncol]; for i in 0..m { if rows[i][0] < 0 { c1[cz + i] = Q::one(); } }
    let all = vec![true; ncol];
    let (p1, d1) = match t.minimise(&c1, &all) { Some(x) => x, None => return Verdict::Unverified("phase 1 iteration limit".into()) };
    // multipliers from the reduced costs of the s columns: for an s_i with coefficient -1 (z-rows) d = y_i, with +1 (b>=0 rows) d = -y_i'
    let mu_of = |d: &Vec<Q>| -> Vec<Q> { (0..m).map(|i| { let x = d[cs + i].clone(); if x.is_negative() { Q::zero() } else { x } }).collect() };
    if p1.is_positive() {
        let (mu, _) = integerise(&mu_of(&d1)); let zero_g = vec![0i128; nv + 1];
        // emptiness: sum mu_i r_i < 0 on the whole box
        if box_min(rows, &zero_g, nv, &BigInt::zero(), &mu).is_positive() { crate::set_xcert(BigInt::one(), mu.clone(), true); return Verdict::ProvedEmpty; }
        return Verdict::Unverified("phase 1 says empty, certificate did not verify".into());
    }
    // phase 2: min g.x, artificials may not re-enter
    let mut c2 = vec![Q::zero(); ncol]; for v in 0..nv { c2[cx + v] = qi(g[1 + v]); }
    let mut allowed = vec![true; ncol]; for i in 0..m { allowed[cz + i] = false; }
    let (val, d2) = match t.minimise(&c2, &allowed) { Some(x) => x, None => return Verdict::Unverified("phase 2 iteration limit".into()) };
    let phi = qi(g[0]) + &val;
    if phi.is_negative() {
        let mut x = vec![Q::zero(); nv]; for (i, &b) in t.basis.iter().enumerate() { if b < nv { x[b] = t.rhs[i].clone(); } }
        return Verdict::False(x);
    }
    let (mu, l) = integerise(&mu_of(&d2));
    if !box_min(rows, g, nv, &l, &mu).is_negative() { crate::set_xcert(l.clone(), mu.clone(), false); return Verdict::Proved; }
    Verdict::Unverified(format!("phase 2 optimum {} >= 0 but the dual identity did not verify", phi))
}
