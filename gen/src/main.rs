mod xlp;
// n6check.rs -- INDEPENDENT checker for N_6 certificates (FORMAT.md).  Written from FORMAT.md only; shares no code with n6c.rs.
// Trust base after PASS: this file's i128 identity checks, the tree logic, the facet formulas of FORMAT.md section 2 (Lemma P, Lemma M, cascade, Lemma ICW).
// usage: n6check DIR [table=FILE] [append=NAME] [thr=N] [trust_lists=1] [refute=1]
use std::collections::{HashMap, HashSet};
use std::io::Write;
use std::sync::{Arc, Mutex};

const NVMAX: usize = 12;
type F = [i128; NVMAX + 1];
fn zero() -> F { [0; NVMAX + 1] }
fn neg(a: &F) -> F { let mut c = zero(); for i in 0..=NVMAX { c[i] = -a[i]; } c }
fn lin_zero(a: &F) -> bool { a[1..].iter().all(|&x| x == 0) }
include!("add.rs");
include!("dom.rs");
include!("gen.rs");
include!("part.rs");

// ---------------- statement ----------------
#[derive(Clone)]
struct St { id: String, unit: bool, n: usize, nv: usize, wins: Vec<(i64, i128, i128)>, root: Vec<F>, lists: Vec<(usize, Vec<(i64, i64)>)> }
impl St {
    fn rho(&self, i: usize) -> usize { 1 + i - 2 }           // index into F
    fn yv(&self, i: usize) -> usize { 1 + (self.n - 1) + (i - 2) }
}

fn parse_hdr(path: &str) -> Result<St, String> {
    let t = std::fs::read_to_string(path).map_err(|e| format!("{}: {}", path, e))?;
    let mut st = St { id: String::new(), unit: false, n: 0, nv: 0, wins: vec![], root: vec![], lists: vec![] };
    for l in t.lines() {
        let f: Vec<&str> = l.split_whitespace().collect(); if f.is_empty() { continue; }
        match f[0] {
            "id" => st.id = f[1].to_string(),
            "mode" => st.unit = f[1] == "unit",
            "n" => st.n = f[1].parse().unwrap(),
            "nv" => st.nv = f[1].parse().unwrap(),
            "scale" => if f[1] != "8" { return Err("scale".into()); },
            "win" => st.wins.push((f[1].parse().unwrap(), f[2].parse().unwrap(), f[3].parse().unwrap())),
            "root" => { let mut r = zero(); for (i, x) in f[1..].iter().enumerate() { r[i] = x.parse().unwrap(); } st.root.push(r); }
            "list" => { let lid: usize = f[1].parse().unwrap(); if lid != st.lists.len() { return Err("list numbering".into()); } let sz: usize = f[2].parse().unwrap(); let es = f[3..].iter().map(|e| { let mut q = e.split(':'); (q.next().unwrap().parse().unwrap(), q.next().unwrap().parse().unwrap()) }).collect(); st.lists.push((sz, es)); }
            _ => {}
        }
    }
    if st.n == 0 || st.nv != (if st.unit { st.n - 1 } else { 2 * (st.n - 1) }) { return Err("header n/nv/mode inconsistent".into()); }
    Ok(st)
}

// ---------------- own statement table (production statements) ----------------
fn wl(js: &[(i64, i64)]) -> Vec<(i64, i128, i128)> { js.iter().map(|&(j, k)| (j, 8 * k as i128 + 1, 8 * k as i128 + 7)).collect() }
fn base_root(unit: bool, n: usize) -> Vec<F> {
    let nv = if unit { n - 1 } else { 2 * (n - 1) }; let mut rows = Vec::new();
    for v in 0..nv { let mut a = zero(); a[1 + v] = 8; rows.push(a); let mut b = zero(); b[0] = 8; b[1 + v] = -8; rows.push(b); }
    for i in 3..=n { let mut a = zero(); a[1 + (i - 3)] = 8; a[1 + (i - 2)] = -8; rows.push(a); }
    if !unit { for i in 2..=n { let mut a = zero(); a[1 + (i - 2)] = 8; a[1 + (n - 1) + (i - 2)] = -8; rows.push(a); } }
    rows
}
fn spec(id: &str) -> Option<St> {
    let q = |ds: &[i64]| -> Vec<(i64, i64)> { ds.iter().map(|&d| (d, 0)).collect() };
    let w3: Vec<(i64, i64)> = vec![(1,0),(2,0),(3,0),(4,0),(5,-1),(1,1),(2,1),(3,1),(4,1),(2,-1),(3,-1),(4,-1)];
    let w2: Vec<(i64, i64)> = vec![(1,0),(2,0),(3,0),(4,-1),(7,0),(8,0),(1,1),(2,1),(3,1),(6,1),(7,1),(5,3),(5,4),(2,-1),(3,-1),(7,-1),(8,-1)];
    let wa: Vec<(i64, i64)> = vec![(1,0),(2,0),(3,0),(4,0),(5,0),(1,1),(2,1),(3,1),(4,1),(5,1)];
    let (n, unit, wins, extra): (usize, bool, Vec<(i64, i128, i128)>, Vec<F>) = match id {
        "L1a" => (4, false, wl(&q(&[1, 2])), vec![]), "L1b" => (4, false, wl(&q(&[1, 3])), vec![]), "L1c" => (4, false, wl(&q(&[2, 3])), vec![]), "L1d" => (4, false, wl(&q(&[1, 2, 3])), vec![]),
        "L2_1" => (5, false, wl(&q(&[1, 2, 3, 5])), vec![]), "L2_2" => (5, false, wl(&q(&[1, 2, 4, 5])), vec![]), "L2_3" => (5, false, wl(&q(&[2, 3, 4, 5])), vec![]), "L2_0" => (5, false, wl(&q(&[1, 2, 3, 4, 5])), vec![]),
        "U" => (7, true, vec![(0, 1, 7), (0, 9, 15)], vec![{ let mut a = zero(); a[0] = -56; a[1] = 376; a }]),               // 47 rho_2 - 7 >= 0 (x8)
        "P1" => (6, false, wl(&w3), vec![{ let mut a = zero(); a[0] = -72; a[1] = 712; a }]),                                   // 89 rho_2 - 9 >= 0
        "P2a" => (6, false, wl(&w2), vec![{ let mut a = zero(); a[0] = -72; a[1] = 712; a }]),
        "P2b" => (7, true, vec![(0, 1, 7), (0, 9, 15)], vec![{ let mut a = zero(); a[0] = -56; a[1] = 632; a }, { let mut a = zero(); a[0] = 8; a[1] = -72; a }, { let mut a = zero(); a[2] = 712; a[1] = -72; a }]), // 79 rho_2 >= 7; 1 >= 9 rho_2; 89 rho_3 >= 9 rho_2
        "FB" => (6, false, wl(&wa), vec![]),
        g if g.starts_with("LS_") => { // generic list statement St(f; l): LS_<f>_<j>:<k>_<j>:<k>... (phase frame, windows [k+1/8, k+7/8] at dilation j, no extra rows)
            let p: Vec<&str> = g.split('_').collect(); let f: usize = p.get(1)?.parse().ok()?; let mut es = Vec::new();
            for e in &p[2..] { let mut q = e.split(':'); es.push((q.next()?.parse::<i64>().ok()?, q.next()?.parse::<i64>().ok()?)); }
            if es.is_empty() || f < 2 { return None; } (f, false, wl(&es), vec![]) }
        _ => return None,
    };
    let mut root = base_root(unit, n); root.extend(extra);
    let nv = if unit { n - 1 } else { 2 * (n - 1) };
    Some(St { id: id.to_string(), unit, n, nv, wins, root, lists: vec![] })
}

// ---------------- facets (FORMAT.md section 2) ----------------
struct Rd<'a> { b: &'a [u8], p: usize }
impl<'a> Rd<'a> {
    fn u8(&mut self) -> Result<u8, String> { if self.p >= self.b.len() { return Err("truncated stream".into()); } let c = self.b[self.p]; self.p += 1; Ok(c) }
    fn u(&mut self) -> Result<u64, String> { let mut x = 0u64; let mut s = 0; loop { let c = self.u8()?; if s > 63 { return Err("varint".into()); } x |= ((c & 127) as u64) << s; if c < 128 { return Ok(x); } s += 7; } }
    fn i(&mut self) -> Result<i64, String> { let u = self.u()?; Ok(((u >> 1) as i64) ^ -((u & 1) as i64)) }
}

fn facets(st: &St, rd: &mut Rd, lists_ok: &dyn Fn(usize, &Vec<(i64, i64)>) -> bool) -> Result<Vec<F>, String> {
    let n = st.n;
    let kind = rd.u8()?;
    let nw = st.wins.len();
    if kind == 0 {
        let bid = rd.u()?; let mask = rd.u()?; let w = rd.u()? as usize;
        if w >= nw { return Err("window index".into()); }
        let k = mask.count_ones() as usize; if k > n - 1 || mask != (1u64 << k) - 1 { return Err("mask is not the k slowest".into()); }
        let tr: Vec<usize> = (2..=k + 1).collect(); let g: Vec<usize> = (k + 2..=n).collect();
        let (j, a8, b8) = st.wins[w]; let j = j as i128;
        let mut jf = zero(); let mut val: Vec<F> = Vec::new();
        if bid > 0 {
            if (bid >> (2 * g.len())) != 0 { return Err("jump id too long".into()); }
            let mut nq = Vec::new(); for q in 0..g.len() { let d = ((bid >> (2 * q)) & 3) as i128; if d == 0 { return Err("jump digit 0".into()); } nq.push(d); jf[st.rho(g[q])] += d * 2; }
            for q in 0..g.len() { let mut v = neg(&jf); v[st.rho(g[q])] += nq[q] * 8; val.push(v); }
        } else {
            let mut l = zero();
            for q in (0..g.len()).rev() { if q + 1 < g.len() { let mut v = neg(&l); v[st.rho(g[q])] += 6; val.push(v); } let mut nl = zero(); for t in 0..=NVMAX { nl[t] = 2 * l[t]; } nl[st.rho(g[q])] += 2; l = nl; }
            jf = l;
        }
        let mut lows: Vec<F> = Vec::new(); let mut ups: Vec<F> = Vec::new();
        let mut a = zero(); a[0] = a8; lows.push(a); let mut b = zero(); b[0] = b8; ups.push(b);
        for &i in &tr {
            let m = rd.i()? as i128;
            let mut lo = zero(); lo[st.rho(i)] = 8 * m + 1; let mut up = zero(); up[st.rho(i)] = 8 * m + 7;
            if !st.unit { lo[st.yv(i)] = -8 * j; up[st.yv(i)] = -8 * j; }
            lows.push(lo); ups.push(up);
        }
        let jz = lin_zero(&jf) && jf[0] == 0;
        let nval = val.len(); LASTW.with(|w| *w.borrow_mut() = (0, k, nval)); LASTLU.with(|l| *l.borrow_mut() = Lu::K0 { nval, lows: lows.clone(), ups: ups.clone(), jz }); let mut out = val;
        for ia in 0..lows.len() { for ib in 0..ups.len() { if ia == ib && jz { continue; } let mut f = zero(); for t in 0..=NVMAX { f[t] = ups[ib][t] - lows[ia][t] - jf[t]; } out.push(f); } }
        Ok(out)
    } else if kind == 2 {
        let lid = rd.u()? as usize; let mask = rd.u()?; let pw = rd.u()?;
        if lid >= st.lists.len() { return Err("list id".into()); }
        let (f, ent) = &st.lists[lid];
        if !lists_ok(*f, ent) { return Err(format!("list {} (f={}) is not in the certified table", lid, f)); }
        if *f + 1 > n { return Err("list too large".into()); }
        let k = n - 1 - *f; if mask != (1u64 << k) - 1 { return Err("cluster mask".into()); }
        let c = k + 2; let tr: Vec<usize> = (2..=k + 1).collect();
        LASTW.with(|w| *w.borrow_mut() = (2, k, ent.len()));
        let mut los: Vec<(i128, F)> = Vec::new(); let mut ups: Vec<(i128, F)> = Vec::new();
        for (e, &(je, kap)) in ent.iter().enumerate() {
            let w = ((pw >> (6 * e)) & 63) as usize; if w >= nw { return Err("window index (cluster)".into()); }
            let (jw, a8, b8) = st.wins[w]; if !st.unit && jw != je { return Err("cluster entry window has the wrong dilation".into()); }
            let je = je as i128; let kap = kap as i128;
            let mut lo = zero(); lo[0] = a8; lo[st.rho(c)] -= 8 * kap + 1; los.push((je, lo));
            let mut up = zero(); up[0] = b8; up[st.rho(c)] -= 8 * kap + 7; ups.push((je, up));
            for &i in &tr {
                let m = rd.i()? as i128;
                let mut lo = zero(); lo[st.rho(i)] = 8 * m + 1; if !st.unit { lo[st.yv(i)] = -8 * je; } lo[st.rho(c)] -= 8 * kap + 1; los.push((je, lo));
                let mut up = zero(); up[st.rho(i)] = 8 * m + 7; if !st.unit { up[st.yv(i)] = -8 * je; } up[st.rho(c)] -= 8 * kap + 7; ups.push((je, up));
            }
        }
        { let kk = k + 1; let gl: Vec<Vec<F>> = los.chunks(kk).map(|c| c.iter().map(|x| x.1).collect()).collect(); let gu: Vec<Vec<F>> = ups.chunks(kk).map(|c| c.iter().map(|x| x.1).collect()).collect(); let nlo = los.len(); LASTLU.with(|l| *l.borrow_mut() = Lu::K2 { los: gl, ups: gu, nlo }); }
        let mut out = Vec::new();
        for (ju, up) in &ups { for (jl, lo) in &los { let mut f = zero(); for t in 0..=NVMAX { f[t] = jl * up[t] - ju * lo[t]; } f[st.rho(c)] -= 8 * ju * jl; out.push(f); } }
        Ok(out)
    } else if kind == 3 {
        // Lemma CW (integer form of the cluster witness, FABLE_SHRINK 2.1). Record: lid mask pw N(i), then m_{e,t+2}(i) for e in list order, t < k.
        // Facets (scale 8), canonical order: for e: lo_e - A_e ; B_e - hi_e ; for i in T ascending: lo_e - L_{e,i} ; U_{e,i} - hi_e,
        // lo_e = (M_e + 1/8) rho_c - j_e y_c, hi_e = (M_e + 7/8) rho_c - j_e y_c, M_e = j_e N + kappa_e, L/U = (m + 1/8 | 7/8) rho_i - j_e y_i.
        let lid = rd.u()? as usize; let mask = rd.u()?; let pw = rd.u()?; let nn = rd.i()? as i128;
        if lid >= st.lists.len() { return Err("list id (CW)".into()); }
        let (f, ent) = &st.lists[lid];
        if !lists_ok(*f, ent) { return Err(format!("CW list {} (f={}) is not in the certified table", lid, f)); }
        if *f + 1 > n { return Err("CW list too large".into()); }
        let k = n - 1 - *f; if mask != (1u64 << k) - 1 { return Err("CW mask".into()); }
        if (pw >> (6 * ent.len())) != 0 { return Err("CW window word too long".into()); }
        LASTW.with(|w| *w.borrow_mut() = (3, k, ent.len())); LASTLU.with(|l| *l.borrow_mut() = Lu::K3); let c = k + 2;
        let mut out = Vec::new();
        for (e, &(je, kap)) in ent.iter().enumerate() {
            let w = ((pw >> (6 * e)) & 63) as usize; if w >= nw { return Err("window index (CW)".into()); }
            let (jw, a8, b8) = st.wins[w]; if !st.unit && jw != je { return Err("CW entry window has the wrong dilation".into()); }
            let je = je as i128; let me = je * nn + kap as i128;
            let mut lo = zero(); lo[st.rho(c)] = 8 * me + 1; let mut hi = zero(); hi[st.rho(c)] = 8 * me + 7;
            if !st.unit { lo[st.yv(c)] = -8 * je; hi[st.yv(c)] = -8 * je; }
            let mut g = lo; g[0] -= a8; out.push(g);
            let mut g = neg(&hi); g[0] += b8; out.push(g);
            for i in 2..=k + 1 {
                let m = rd.i()? as i128;
                let mut gl = zero(); gl[st.rho(i)] = 8 * m + 1; let mut gh = zero(); gh[st.rho(i)] = 8 * m + 7;
                if !st.unit { gl[st.yv(i)] = -8 * je; gh[st.yv(i)] = -8 * je; }
                let mut f1 = zero(); let mut f2 = zero(); for t in 0..=NVMAX { f1[t] = lo[t] - gl[t]; f2[t] = gh[t] - hi[t]; }
                out.push(f1); out.push(f2);
            }
        }
        Ok(out)
    } else { Err("unknown witness kind".into()) }
}

// ---------------- Farkas prover ----------------
// Claim "g >= 0 on {x in [0,1]^nv : rows >= 0}".  Search: LP  max  g0 - sum b_i lam_i - sum u_v   s.t.  u_v - sum_i a_iv lam_i - s_v = -g_v, lam,u,s >= 0
// (f64 dense tableau, nv rows).  Certificate: integer mu_i with  D*g - sum mu_i row_i  having  e0 + sum min(e_v,0) >= 0  (checked exactly in i128).
#[derive(Default, Clone)]
struct Stats { noprove: bool, st_x: u64, st_empty: u64, shifted: u64, facts: u64, st_round: u64, st_small: u64, st_exact: u64, fail: u64, nodes: u64, leaves: u64, dead: u64, items: u64, children: u64, close1: u64, close2: u64, maxden: u64 }

struct Lp { nv: usize, m: usize, t: Vec<Vec<f64>>, basis: Vec<usize>, flip: Vec<bool>, phi: f64, x: Vec<f64> }

fn solve_lp(rows: &[F], g: &F, nv: usize) -> Option<Lp> {
    let m = rows.len(); let nc = m + 2 * nv; // columns: lam_0..lam_m-1, u_0.., s_0..
    let mut t = vec![vec![0.0f64; nc + 1]; nv]; let mut flip = vec![false; nv]; let mut basis = vec![0usize; nv];
    for v in 0..nv {
        let rhs = -(g[1 + v] as f64);
        let fl = rhs < 0.0; flip[v] = fl; let sg = if fl { -1.0 } else { 1.0 };
        for i in 0..m { t[v][i] = sg * (-(rows[i][1 + v] as f64)); }
        t[v][m + v] = sg; t[v][m + nv + v] = -sg; t[v][nc] = sg * rhs;
        basis[v] = if fl { m + nv + v } else { m + v };
    }
    // costs (maximize): lam_i: -b_i ; u_v: -1 ; s_v: 0
    let mut cost = vec![0.0f64; nc]; for i in 0..m { cost[i] = -(rows[i][0] as f64); } for v in 0..nv { cost[m + v] = -1.0; }
    // reduced-cost row d_j = c_j - sum_r c_B(r) t[r][j]; objective value = g0 + sum_r c_B(r) rhs_r
    let mut d = vec![0.0f64; nc + 1];
    for j in 0..nc { let mut s = cost[j]; for r in 0..nv { s -= cost[basis[r]] * t[r][j]; } d[j] = s; }
    let mut obj = 0.0; for r in 0..nv { obj += cost[basis[r]] * t[r][nc]; } d[nc] = -obj;
    let mut it = 0usize;
    loop {
        it += 1; if it > 20000 { return None; }
        // entering: Dantzig, then Bland after 300 iterations
        let mut q = usize::MAX; let mut best = 1e-9;
        for j in 0..nc { if d[j] > best { q = j; best = d[j]; if it > 300 { break; } } }
        if q == usize::MAX { break; }
        let mut r = usize::MAX; let mut th = f64::INFINITY;
        for i in 0..nv { if t[i][q] > 1e-9 { let x = t[i][nc] / t[i][q]; if r == usize::MAX || x < th - 1e-13 || (x <= th + 1e-13 && basis[i] < basis[r]) { th = x; r = i; } } }
        if r == usize::MAX { return None; } // unbounded: infeasible cell
        let piv = t[r][q]; for j in 0..=nc { t[r][j] /= piv; }
        for i in 0..nv { if i != r { let f = t[i][q]; if f != 0.0 { for j in 0..=nc { t[i][j] -= f * t[r][j]; } } } }
        let f = d[q]; for j in 0..=nc { d[j] -= f * t[r][j]; }
        basis[r] = q;
    }
    let phi = rows_g0(g) - d[nc];
    let x: Vec<f64> = (0..nv).map(|v| -d[m + nv + v]).collect();
    Some(Lp { nv, m, t, basis, flip, phi, x })
}
fn rows_g0(g: &F) -> f64 { g[0] as f64 }

static XALL: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
static ONLY: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static FROMITEMS: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
static ONLYSET: std::sync::OnceLock<HashSet<u64>> = std::sync::OnceLock::new();
static REFUTE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
// exact counterexample: a dyadic point p (denominator 2^50) with every cell row >= 0 and g(p) < 0, built from LP vertices (centroid pulled towards the minimiser of g)
fn refute(rows: &[F], g: &F, nv: usize) -> Option<String> {
    let l0 = solve_lp(rows, g, nv)?; if l0.phi >= 0.0 { return None; }
    let mut verts: Vec<Vec<f64>> = vec![l0.x.clone()];
    let mut sd: u64 = 88172645463325252;
    for _ in 0..(3 * nv + 6) {
        let mut f = zero(); for v in 0..nv { sd ^= sd << 13; sd ^= sd >> 7; sd ^= sd << 17; f[1 + v] = (sd % 2001) as i128 - 1000; }
        if let Some(l) = solve_lp(rows, &f, nv) { verts.push(l.x); }
    }
    let mut c = vec![0.0f64; nv]; for x in &verts { for v in 0..nv { c[v] += x[v] / verts.len() as f64; } }
    for &sh in &[6, 10, 14, 18, 22] {
        let t = 1.0 - 1.0 / (1u64 << sh) as f64;
        let p: Vec<i128> = (0..nv).map(|v| (((1.0 - t) * c[v] + t * l0.x[v]) * (1u64 << 50) as f64).round() as i128).collect();
        let ev = |r: &F| -> i128 { let mut s = r[0] << 50; for v in 0..nv { s += r[1 + v] * p[v]; } s };
        if rows.iter().all(|r| ev(r) >= 0) { let gv = ev(g); if gv < 0 { return Some(format!("REFUTED: exact point (denominator 2^50) satisfies all {} cell rows and g(p)*2^50 = {} < 0", rows.len(), gv)); } }
    }
    None
}

static ST_ON: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
static ST_N: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static ST_REJ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static ST_DIS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
// C2 control: for a zero-margin certificate (mu, d) of g on rows, bump one multiplier by +1 and check that (i) the identity check and (ii) an independent
// vertex enumeration of the box agree on the mutated certificate; count how many mutated certificates are rejected.
fn selftest(rows: &[F], g: &F, nv: usize, d: i128, mu: &[i128]) {
    use std::sync::atomic::Ordering::Relaxed;
    if !ST_ON.load(Relaxed) { return; }
    let mut done = 0;
    for i in 0..mu.len() { if mu[i] == 0 { continue; } if done >= 3 { break; } done += 1;
        let mut m2 = mu.to_vec(); m2[i] += 1; ST_N.fetch_add(1, Relaxed);
        let a = check_identity(rows, g, nv, d, &m2);
        // vertex enumeration
        let mut e = [0i128; NVMAX + 1]; for t in 0..=nv { e[t] = d * g[t]; } for (k, &m) in m2.iter().enumerate() { for t in 0..=nv { e[t] -= m * rows[k][t]; } }
        let mut mn = i128::MAX; for mask in 0..(1u32 << nv) { let mut s = e[0]; for v in 0..nv { if (mask >> v) & 1 == 1 { s += e[1 + v]; } } if s < mn { mn = s; } }
        let b = mn >= 0;
        if a != b { ST_DIS.fetch_add(1, Relaxed); }
        if !a { ST_REJ.fetch_add(1, Relaxed); }
    }
}

// exact emptiness certificate: mu >= 0 (integers) with  -1*d - sum mu_i row_i >= 0 on the box, i.e. sum mu_i row_i <= -d < 0 on [0,1]^nv,
// so the cell {row_i >= 0} has no point.  Found from the unbounded ray of the dual tableau with g = 0, then rationalised and checked exactly.
fn prove_empty(rows: &[F], nv: usize) -> bool {
    let m = rows.len(); let nc = m + 2 * nv;
    let mut t = vec![vec![0.0f64; nc + 1]; nv]; let mut basis = vec![0usize; nv];
    for v in 0..nv { for i in 0..m { t[v][i] = -(rows[i][1 + v] as f64); } t[v][m + v] = 1.0; t[v][m + nv + v] = -1.0; basis[v] = m + v; }
    let mut cost = vec![0.0f64; nc]; for i in 0..m { cost[i] = -(rows[i][0] as f64); } for v in 0..nv { cost[m + v] = -1.0; }
    let mut d = vec![0.0f64; nc + 1];
    for j in 0..nc { let mut s = cost[j]; for r in 0..nv { s -= cost[basis[r]] * t[r][j]; } d[j] = s; }
    let mut it = 0usize;
    let ray: Vec<f64>;
    loop {
        it += 1; if it > 20000 { return false; }
        let mut q = usize::MAX; let mut best = 1e-9;
        for j in 0..nc { if d[j] > best { q = j; best = d[j]; if it > 300 { break; } } }
        if q == usize::MAX { return false; } // bounded: no certificate from this LP
        let mut r = usize::MAX; let mut th = f64::INFINITY;
        for i in 0..nv { if t[i][q] > 1e-9 { let x = t[i][nc] / t[i][q]; if r == usize::MAX || x < th - 1e-13 || (x <= th + 1e-13 && basis[i] < basis[r]) { th = x; r = i; } } }
        if r == usize::MAX { // unbounded ray: entering q, basics decrease by t[i][q]
            let mut lam = vec![0.0f64; m]; if q < m { lam[q] = 1.0; }
            for i in 0..nv { if basis[i] < m { lam[basis[i]] = (-t[i][q]).max(0.0); } }
            ray = lam; break;
        }
        let piv = t[r][q]; for j in 0..=nc { t[r][j] /= piv; }
        for i in 0..nv { if i != r { let f = t[i][q]; if f != 0.0 { for j in 0..=nc { t[i][j] -= f * t[r][j]; } } } }
        let f = d[q]; for j in 0..=nc { d[j] -= f * t[r][j]; }
        basis[r] = q;
    }
    let mut g = zero(); g[0] = -1;
    let mx = ray.iter().cloned().fold(0.0f64, f64::max); if mx <= 0.0 { return false; }
    for &sc in &[1e3f64, 1e6, 1e9, 1e12, 1.7592186044416e13] {
        let mu: Vec<i128> = ray.iter().map(|&l| (l / mx * sc).round() as i128).collect();
        for dd in [1i128, 1 << 10, 1 << 20] { if check_identity(rows, &g, nv, dd, &mu) { crate::set_ecert(dd, &mu); return true; } }
    }
    for den in 1..=5040i128 {
        let mut ok = true; let mut mu = vec![0i128; m];
        for i in 0..m { let x = ray[i] / mx * den as f64; let r = x.round(); if (x - r).abs() > 1e-6 * (1.0 + x.abs()) { ok = false; break; } mu[i] = r as i128; }
        if ok { for dd in [1i128, 1 << 10] { if check_identity(rows, &g, nv, dd, &mu) { crate::set_ecert(dd, &mu); return true; } } }
    }
    false
}

fn check_identity(rows: &[F], g: &F, nv: usize, d: i128, mu: &[i128]) -> bool {
    // e = d*g - sum mu_i row_i ; need e0 + sum_v min(e_v,0) >= 0   (all arithmetic checked)
    let mut e = [0i128; NVMAX + 1];
    for t in 0..=nv { match d.checked_mul(g[t]) { Some(x) => e[t] = x, None => return false } }
    for (i, &m) in mu.iter().enumerate() { if m == 0 { continue; } for t in 0..=nv { let p = match m.checked_mul(rows[i][t]) { Some(x) => x, None => return false }; e[t] = match e[t].checked_sub(p) { Some(x) => x, None => return false }; } }
    let mut lo = e[0]; for v in 0..nv { if e[1 + v] < 0 { lo = match lo.checked_add(e[1 + v]) { Some(x) => x, None => return false }; } }
    lo >= 0
}

// exact solve of B z = rhs (nv x nv, i128, Bareiss).  returns (numerators z_k, common denominator det>0)
fn exact_solve(a: &Vec<Vec<i128>>, rhs: &Vec<i128>) -> Option<(Vec<i128>, i128)> {
    let n = a.len(); let mut m: Vec<Vec<i128>> = (0..n).map(|i| { let mut r = a[i].clone(); r.push(rhs[i]); r }).collect();
    let mut prev: i128 = 1; let mut sign = 1i128;
    for k in 0..n {
        if m[k][k] == 0 { let mut p = None; for i in k + 1..n { if m[i][k] != 0 { p = Some(i); break; } } match p { Some(i) => { m.swap(k, i); sign = -sign; } None => return None } }
        for i in k + 1..n { for j in k + 1..=n {
            let x = m[i][j].checked_mul(m[k][k])?.checked_sub(m[i][k].checked_mul(m[k][j])?)?; if x % prev != 0 { return None; } m[i][j] = x / prev; }
            m[i][k] = 0; }
        prev = m[k][k];
    }
    // back substitution in fractions over det = prev*sign : use rational with common denominator det
    let det = prev * sign; // determinant of A (up to the sign convention of swaps)
    // z_i = (rhs_i' - sum_{j>i} u_ij z_j) / u_ii ; carry numerators over det
    let mut z = vec![0i128; n]; // z_k = z[k]/det
    for i in (0..n).rev() {
        let mut s = m[i][n].checked_mul(det)?; for j in i + 1..n { s = s.checked_sub(m[i][j].checked_mul(z[j])?)?; }
        if s % m[i][i] != 0 { return None; } z[i] = s / m[i][i];
    }
    if det < 0 { for x in z.iter_mut() { *x = -*x; } return Some((z, -det)); }
    if det == 0 { return None; }
    Some((z, det))
}

fn exact_rung(rows: &[F], g: &F, nv: usize, stats: &mut Stats) -> Result<(), String> {
    let rv: Vec<Vec<i128>> = rows.iter().map(|r| r[..=nv].to_vec()).collect(); let gv: Vec<i128> = g[..=nv].to_vec();
    match xlp::decide(&rv, &gv, nv) {
        xlp::Verdict::Proved => { stats.st_x += 1; Ok(()) }
        xlp::Verdict::ProvedEmpty => { stats.st_x += 1; stats.st_empty += 1; Ok(()) }
        xlp::Verdict::False(x) => { stats.fail += 1; Err(format!("FALSE (exact LP): exact point x = [{}] satisfies all {} cell rows and g(x) < 0", x.iter().map(|q| q.to_string()).collect::<Vec<_>>().join(", "), rows.len())) }
        xlp::Verdict::Unverified(m) => { stats.fail += 1; Err(format!("exact rung could not verify: {}", m)) }
    }
}
fn prove(rows: &[F], g: &F, nv: usize, stats: &mut Stats) -> Result<(), String> {
    if stats.noprove { return Ok(()); }
    stats.facts += 1; LAST.with(|l| *l.borrow_mut() = None);
    // trivial: constant facet
    if lin_zero(g) { return if g[0] >= 0 { Ok(()) } else { Err("constant facet is negative".into()) }; }
    if XALL.load(std::sync::atomic::Ordering::Relaxed) { return exact_rung(rows, g, nv, stats); }
    // skip box rows (they are implied by the form of the check)
    let lp = match solve_lp(rows, g, nv) { Some(l) => l, None => { if prove_empty(rows, nv) { stats.st_empty += 1; return Ok(()); } return exact_rung(rows, g, nv, stats); } };
    let m = lp.m;
    let mut lam = vec![0.0f64; m];
    let nc = m + 2 * nv; for r in 0..nv { let c = lp.basis[r]; if c < m { lam[c] = lp.t[r][nc].max(0.0); } }
    if lp.phi < -1e-6 * (1.0 + (g[0] as f64).abs()) { return exact_rung(rows, g, nv, stats); }
    // stage a: rounding at 2^44
    let dd: i128 = 1i128 << 44;
    let mu: Vec<i128> = lam.iter().map(|&l| (l * 17592186044416.0).round() as i128).collect();
    if check_identity(rows, g, nv, dd, &mu) { set_last(dd, &mu); stats.st_round += 1; return Ok(()); }
    // stage b: small common denominator
    for d in 1..=5040i128 {
        let mut ok = true; let mut mu = vec![0i128; m];
        for i in 0..m { let x = lam[i] * d as f64; let r = x.round(); if (x - r).abs() > 1e-6 * (1.0 + x.abs()) { ok = false; break; } mu[i] = r as i128; }
        if ok && check_identity(rows, g, nv, d, &mu) { set_last(d, &mu); selftest(rows, g, nv, d, &mu); stats.st_small += 1; if d as u64 > stats.maxden { stats.maxden = d as u64; } return Ok(()); }
    }
    // stage c: exact solve of the final basis
    {
        let mut a = vec![vec![0i128; nv]; nv]; let mut rhs = vec![0i128; nv];
        for v in 0..nv { rhs[v] = if lp.flip[v] { g[1 + v] } else { -g[1 + v] }; }
        for (k, &c) in lp.basis.iter().enumerate() {
            for v in 0..nv { let sg: i128 = if lp.flip[v] { -1 } else { 1 };
                a[v][k] = if c < m { sg * (-rows[c][1 + v]) } else if c < m + nv { if c - m == v { sg } else { 0 } } else { if c - m - nv == v { -sg } else { 0 } }; }
        }
        if let Some((z, det)) = exact_solve(&a, &rhs) {
            if z.iter().all(|&x| x >= 0) {
                let mut mu = vec![0i128; m]; for (k, &c) in lp.basis.iter().enumerate() { if c < m { mu[c] = z[k]; } }
                if check_identity(rows, g, nv, det, &mu) { set_last(det, &mu); selftest(rows, g, nv, det, &mu); stats.st_exact += 1; return Ok(()); }
            }
        }
    }
    if prove_empty(rows, nv) { stats.st_empty += 1; return Ok(()); }
    return exact_rung(rows, g, nv, stats);
    #[allow(unreachable_code)] { stats.fail += 1; }
    let ev = if REFUTE.load(std::sync::atomic::Ordering::Relaxed) { refute(rows, g, nv).unwrap_or("no exact counterexample found".to_string()) } else { String::new() };
    Err(format!("not proved by rounding, small denominator or exact basis solve; LP optimum {:.3e}; {}", lp.phi, ev))
}

// ---------------- the walker ----------------
struct Ctx { st: St, dir: String, lists_ok: Box<dyn Fn(usize, &Vec<(i64, i64)>) -> bool + Send + Sync>, done: HashMap<u64, (String, u64, u64)>, jobs: Mutex<Vec<(u64, Vec<F>)>>, refd: Mutex<HashSet<u64>>, errs: Mutex<Vec<String>>, stats: Mutex<Stats>, active: Mutex<usize> }

fn nrm(st: &St, rows: &Vec<F>) -> usize { let _ = st; rows.len() }

fn walk(cx: &Ctx, rd: &mut Rd, rows: &mut Vec<F>, stats: &mut Stats, depth: usize) -> Result<(), String> {
    let tag = rd.u8()?;
    match tag {
        4 => { let mut id = 0u64; for i in 0..8 { id |= (rd.u8()? as u64) << (8 * i); } stats.items += 1;
            { let mut r = cx.refd.lock().unwrap(); if !r.insert(id) { return Err(format!("item {:016x} referenced twice", id)); } }
            if !FROMITEMS.load(std::sync::atomic::Ordering::Relaxed) { cx.jobs.lock().unwrap().push((id, rows.clone())); } Ok(()) } // fromitems: listed items run from their own paths only (no double walk of nested listed items)
        6 => Err("UNRES record: certificate incomplete".into()),
        7 => Err("BAD record: a bad cell was found (not a certificate)".into()),
        1 => {
            stats.nodes += 1;
            let my = if dom_on() { DS.with(|d| { let mut db = d.borrow_mut(); let s = db.as_mut().unwrap(); let m = s.ctr; s.ctr += 1; m }) } else { 0 };
            let collapsed = if dom_on() && !stats.noprove { try_collapse(cx, rd.b, rows, my)? } else { false };
            let inside = dom_on() && defrag_on() && !collapsed && DS.with(|d| my < d.borrow().as_ref().unwrap().coll_end);
            let fs = facets(&cx.st, rd, &*cx.lists_ok)?; let mylu = if dom_on() { LASTLU.with(|l| l.borrow().clone()) } else { Lu::K3 }; let hins = hist_enter(&fs, rows); DUMP.with(|d| if let Some(dm) = d.borrow_mut().as_mut() { dm.nodes += 1; });
            for f in &fs { if lin_zero(f) && f[0] < 0 { return Err("witness has a constant negative facet".into()); } }
            let base = rows.len(); let mut cuts: Vec<usize> = Vec::new(); let mut lastrow: Option<F> = None;
            loop {
                let tag2 = rd.u8()?; match tag2 {
                    2 | 8 | 11 => { let tg = tag2; let idx = rd.u8()? as usize; if idx >= fs.len() { return Err("facet index out of range".into()); } stats.children += 1;
                        // h: tag 2 -> F_idx (scale 8); tag 8 (retired, n6c6) -> 65536 F_idx - 1; tag 11 -> 65536 F_idx - e, e unsigned LEB128
                        let h: F = if tg == 2 { fs[idx] } else { let e: i128 = if tg == 8 { 1 } else { rd_uleb(rd)? as i128 }; stats.shifted += 1; let mut h = zero(); for t in 0..=NVMAX { h[t] = 65536 * fs[idx][t]; } h[0] -= e; h };
                        let (child, cont) = split(&h);
                        for t in 0..=NVMAX { if child[t] + cont[t] != 0 { return Err("split: child + continuation != 0".into()); } }
                        dump_child(&cont, cx.st.nv); hist_rv(&child, true); rows.push(child); walk(cx, rd, rows, stats, depth + 1)?; rows.pop(); hist_rv(&child, false); hist_rv(&cont, true); rows.push(cont); cuts.push(idx); lastrow = Some(cont); }
                    5 => { let idx = rd.u8()? as usize; if idx >= fs.len() { return Err("facet index out of range".into()); } stats.dead += 1;
                        prove(rows, &fs[idx], cx.st.nv, stats).map_err(|e| format!("DEAD child facet {}: {}", idx, e))?; rows.push(fs[idx]); cuts.push(idx); lastrow = Some(fs[idx]); }
                    3 => { let flag = rd.u8()?;
                        match flag {
                            0 => { stats.leaves += 1; if dom_on() { if !stats.noprove { leaf_add(0, rows, &fs, &cuts, &mylu, cx.st.nv); if defrag_on() && !collapsed && !inside { leaf_add(1, rows, &fs, &cuts, &mylu, cx.st.nv); } } } else { let mut ft: Vec<[String; 3]> = Vec::new(); for (i, f) in fs.iter().enumerate() { if cuts.contains(&i) { continue; } prove(rows, f, cx.st.nv, stats).map_err(|e| format!("leaf facet {}: {}", i, e))?; if dump_on() { let z = ["0".to_string(), "0".to_string(), "0".to_string()]; let t = DUMP.with(|d| fact_tokens(rows, f, cx.st.nv, d.borrow_mut().as_mut().unwrap())); ft.push(t.unwrap_or(z)); } } if dump_on() { dump_tok("0"); dump_tok(&format!("{:x}", ft.len())); for t in &ft { for s in t { dump_tok(s); } } } } }
                            1 => { stats.close1 += 1; let lr = lastrow.ok_or("CLOSE 1 without a peeled facet")?; rows.pop(); prove(rows, &neg(&lr), cx.st.nv, stats).map_err(|e| format!("inner-empty claim: {}", e))?; rows.push(lr); }
                            2 => { stats.close2 += 1; dump_tok("2"); walk(cx, rd, rows, stats, depth + 1)?; }
                            _ => return Err("bad CLOSE flag".into()),
                        }
                        hist_leave(&hins, &rows[base..]); rows.truncate(base); return Ok(()); }
                    _ => return Err("unexpected tag inside node".into()),
                }
            }
        }
        _ => Err(format!("unexpected tag {}", tag)),
    }
}

static C6FLIP: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
// control C6(i): c6flip=1 makes split return (h, h) -- a deliberately broken cover; the assertion must reject it
fn split(h: &F) -> (F, F) { if C6FLIP.load(std::sync::atomic::Ordering::Relaxed) { (*h, *h) } else { (neg(h), *h) } }
fn rd_uleb(rd: &mut Rd) -> Result<u64, String> { let mut x = 0u64; let mut sh = 0; loop { let c = rd.u8()?; if sh > 56 { return Err("LEB128 too long".into()); } x |= ((c & 127) as u64) << sh; if c < 128 { return Ok(x); } sh += 7; } }

// streaming mode (fromitems=1): rebuild an item's cell from its path file items/<id>.item (fnv(path) must equal id).
// Used only for early checks during a run; the full verification still walks the tree from the seed.
fn rows_from_path(st: &St, dir: &str, id: u64, lists_ok: &dyn Fn(usize, &Vec<(i64, i64)>) -> bool) -> Result<Vec<F>, String> {
    let b = std::fs::read(format!("{}/items/{:016x}.item", dir, id)).map_err(|e| format!("item path: {}", e))?;
    if fnv(&b) != id { return Err("item path hash differs from its id".into()); }
    let mut rd = Rd { b: &b, p: 0 }; let mut rows = st.root.clone();
    let n = rd.u()? as usize;
    for _ in 0..n {
        let l = rd.u()? as usize; let enter = b[rd.p..rd.p + l].to_vec(); rd.p += l;
        let mut er = Rd { b: &enter, p: 0 }; let fs = facets(st, &mut er, lists_ok)?;
        let nc = rd.u()? as usize;
        for _ in 0..nc { let c = rd.u()? as usize; if c >= 256 { let e = rd.u()? as i128; let i = c - 256; if i >= fs.len() { return Err("path cut index".into()); } let mut h = zero(); for t in 0..=NVMAX { h[t] = 65536 * fs[i][t]; } h[0] -= e; rows.push(h); } else { if c >= fs.len() { return Err("path cut index".into()); } rows.push(fs[c]); } }
        let fin = rd.u()? as usize;
        if fin >= 1000 { let e = rd.u()? as i128; let i = fin - 1000; if i >= fs.len() { return Err("path fin index".into()); } let mut h = zero(); for t in 0..=NVMAX { h[t] = 65536 * fs[i][t]; } h[0] -= e; rows.push(neg(&h)); }
        else if fin > 0 { if fin - 1 >= fs.len() { return Err("path fin index".into()); } rows.push(neg(&fs[fin - 1])); }
    }
    Ok(rows)
}

fn fnv(b: &[u8]) -> u64 { let mut h: u64 = 0xcbf29ce484222325; for &c in b { h ^= c as u64; h = h.wrapping_mul(0x100000001b3); } h }

fn run_job(cx: &Ctx, id: u64, mut rows: Vec<F>, st: &mut Stats) -> Result<(), String> {
    let only = ONLY.load(std::sync::atomic::Ordering::Relaxed);
    if FROMITEMS.load(std::sync::atomic::Ordering::Relaxed) && !ONLYSET.get().map(|x| x.contains(&id)).unwrap_or(false) { return Ok(()); }
    if only != 0 { st.noprove = !ONLYSET.get().map(|x| x.contains(&id)).unwrap_or(false); if id != 0 && !cx.done.contains_key(&id) { return Ok(()); } }
    let path = if id == 0 { format!("{}/seed.bin", cx.dir) } else { format!("{}/pieces/{:016x}.bin", cx.dir, id) };
    let buf = std::fs::read(&path).map_err(|e| format!("{}: {}", path, e))?;
    let (hash, bytes) = if id == 0 { cx.done.get(&0).map(|x| (x.1, x.2)).ok_or("no seed line in done.log")? } else { cx.done.get(&id).map(|x| (x.1, x.2)).ok_or(format!("item {:016x} not in done.log", id))? };
    if fnv(&buf) != hash || buf.len() as u64 != bytes { return Err(format!("{}: hash or size mismatch with done.log", path)); }
    if hist_on() { st.noprove = true; let mut m = Vec::new(); let mut r1 = Rd { b: &buf, p: 0 }; collect(cx, &mut r1, &mut m)?; HIST.with(|h| { let mut hb = h.borrow_mut(); let h = hb.as_mut().unwrap(); h.masks = m; h.ctr = 0; }); }
    if dump_on() && !st.noprove { let nv = cx.st.nv; DUMP.with(|d| { let mut db = d.borrow_mut(); let dm = db.as_mut().unwrap(); if dm.s0.is_none() { dm.s0 = Some(pack_stack(&rows, nv)); } }); }
    if dom_on() && defrag_on() { let mut pre = Vec::new(); let mut r0 = Rd { b: &buf, p: 0 }; cpre(cx, &mut r0, &mut pre)?; DS.with(|d| { let mut db = d.borrow_mut(); let s = db.as_mut().unwrap(); s.pre = pre; s.ctr = 0; s.coll_end = 0; }); }
    else if dom_on() { DS.with(|d| { let mut db = d.borrow_mut(); let s = db.as_mut().unwrap(); s.ctr = 0; s.coll_end = 0; }); }
    let mut rd = Rd { b: &buf, p: 0 };
    walk(cx, &mut rd, &mut rows, st, 0)?;
    if rd.p != buf.len() { return Err(format!("{}: trailing bytes", path)); }
    Ok(())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() > 2 && args[2].starts_with("gen=") { gen_main(&args); return; }
    if args.len() > 2 && args[2].starts_with("plan=") { plan_main(&args); return; }
    if args.len() > 2 && args[2].starts_with("part=") { part_main(&args); return; }
    if args.len() > 1 && args[1].starts_with("lean=") { lean_main(&args); return; }
    let dir = args[1].clone();
    let get = |k: &str| -> Option<String> { let p = format!("{}=", k); args.iter().find(|a| a.starts_with(&p)).map(|a| a[p.len()..].to_string()) };
    if get("hist").is_some() { HIST_ON.set(true).unwrap(); } if let Some(p) = get("dump") { DUMP_PATH.set((p, get("name").unwrap_or("Item".into()), get("chunk").map(|x| x.parse().unwrap()).unwrap_or(1500))).unwrap(); }
    let thr: usize = get("thr").map(|x| x.parse().unwrap()).unwrap_or(1);
    let trust = get("trust_lists").is_some();
    if get("c6flip").is_some() { C6FLIP.store(true, std::sync::atomic::Ordering::Relaxed); }
    if get("xall").is_some() { XALL.store(true, std::sync::atomic::Ordering::Relaxed); }
    if get("selftest").is_some() { ST_ON.store(true, std::sync::atomic::Ordering::Relaxed); }
    if get("emptytest").is_some() { let h = parse_hdr(&format!("{}/hdr.txt", dir)).unwrap(); let r0 = prove_empty(&h.root, h.nv); let mut r1 = h.root.clone(); let mut c = zero(); c[0] = -1; r1.push(c); let e1 = prove_empty(&r1, h.nv);
        let mut r2 = h.root.clone(); let mut a = zero(); a[1] = 8; a[0] = -4; r2.push(a); let mut b = zero(); b[1] = -8; b[0] = 3; r2.push(b); let e2 = prove_empty(&r2, h.nv);
        let mut r3 = h.root.clone(); let mut a3 = zero(); a3[1] = 8; a3[0] = -4; r3.push(a3); let mut b3 = zero(); b3[1] = -8; b3[0] = 4; r3.push(b3); let e3 = prove_empty(&r3, h.nv);
        println!("emptytest: root(nonempty)->{} root+(-1>=0)->{} root+(x1>=1/2,x1<=3/8)->{} root+(x1=1/2 slab, nonempty if root allows)->{}", r0, e1, e2, e3); return; }
    if let Some(o) = get("only") { let set: HashSet<u64> = o.split(',').filter(|x| !x.is_empty()).map(|x| u64::from_str_radix(x, 16).unwrap()).collect(); ONLY.store(1, std::sync::atomic::Ordering::Relaxed); ONLYSET.set(set).unwrap(); }
    if get("split").is_some() { SPLITMODE.store(true, std::sync::atomic::Ordering::Relaxed); }
    if let Some(x) = get("samp") { SAMP.store(x.parse().unwrap(), std::sync::atomic::Ordering::Relaxed); }
    if get("dom").is_some() { DOM_ON.store(true, std::sync::atomic::Ordering::Relaxed); }
    if get("defrag").is_some() { DEFRAG_ON.store(true, std::sync::atomic::Ordering::Relaxed); }
    if let Some(x) = get("smax") { SMAX.store(x.parse().unwrap(), std::sync::atomic::Ordering::Relaxed); }
    if let Some(x) = get("cmax") { CMAX.store(x.parse().unwrap(), std::sync::atomic::Ordering::Relaxed); }
    if get("refute").is_some() { REFUTE.store(true, std::sync::atomic::Ordering::Relaxed); }
    let hdr = match parse_hdr(&format!("{}/hdr.txt", dir)) { Ok(h) => h, Err(e) => { println!("VERDICT REJECT header: {}", e); std::process::exit(2); } };
    // statement table comparison
    let mut notes: Vec<String> = Vec::new();
    match spec(&hdr.id) {
        Some(sp) => {
            let mut a: Vec<_> = sp.root.iter().map(|r| r.to_vec()).collect(); let mut b: Vec<_> = hdr.root.iter().map(|r| r.to_vec()).collect(); a.sort(); b.sort();
            if sp.n != hdr.n || sp.unit != hdr.unit || sp.wins != hdr.wins || a != b { println!("VERDICT REJECT header of statement {} differs from the checker's own table (n/mode/windows/root rows)", hdr.id); std::process::exit(2); }
            notes.push(format!("statement {} matches the checker's table (windows, root rows)", hdr.id));
        }
        None => notes.push(format!("statement id '{}' is not in the checker's table: root rows and windows are taken from the header (unchecked against a spec)", hdr.id)),
    }
    // certified-list table
    let table: Vec<(usize, Vec<(i64, i64)>)> = match get("table") { Some(f) => std::fs::read_to_string(&f).unwrap_or_default().lines().filter(|l| l.starts_with("L ")).map(|l| { let p: Vec<&str> = l.split_whitespace().collect(); let f: usize = p[1].parse().unwrap(); let es: Vec<(i64, i64)> = p[2..p.len() - 1].iter().map(|e| { let mut q = e.split(':'); (q.next().unwrap().parse().unwrap(), q.next().unwrap().parse().unwrap()) }).collect(); (f, es) }).collect(), None => vec![] };
    if trust { notes.push("WARNING trust_lists=1: menu lists were not looked up in a certified table".into()); }
    let lists_ok = move |f: usize, es: &Vec<(i64, i64)>| -> bool { trust || table.iter().any(|(tf, te)| *tf == f && te == es) };
    // done.log
    let mut done: HashMap<u64, (String, u64, u64)> = HashMap::new();
    let dl = std::fs::read_to_string(format!("{}/done.log", dir)).unwrap_or_default();
    for l in dl.lines() { let f: Vec<&str> = l.split(' ').collect(); if f.len() < 16 { continue; }
        let hash = u64::from_str_radix(f[13], 16).unwrap_or(0); let bytes: u64 = f[11].parse().unwrap_or(0);
        let key = if f[0] == "seed" { 0 } else { u64::from_str_radix(f[0], 16).unwrap_or(1) };
        let un: u64 = f[9].parse().unwrap_or(1) + f[10].parse().unwrap_or(1);
        if un != 0 && ONLY.load(std::sync::atomic::Ordering::Relaxed) != 0 { done.insert(key, (f[1].to_string(), hash, bytes)); continue; }
        if un != 0 { println!("VERDICT REJECT done.log line for {} reports bad/unresolved/unproved counts {} (certificate incomplete)", f[0], un); std::process::exit(2); }
        done.insert(key, (f[1].to_string(), hash, bytes)); }
    if !done.contains_key(&0) && std::path::Path::new(&format!("{}/seed.bin", dir)).exists() == false { println!("VERDICT REJECT no seed.bin"); std::process::exit(2); }
    // for single-file trees (tree=FILE runs) allow DIR to hold only seed.bin with a synthetic done line
    let cx = Arc::new(Ctx { st: hdr.clone(), dir: dir.clone(), lists_ok: Box::new(lists_ok), done, jobs: Mutex::new(vec![(0, hdr.root.clone())]), refd: Mutex::new(HashSet::new()), errs: Mutex::new(vec![]), stats: Mutex::new(Stats::default()), active: Mutex::new(0) });
    if get("fromitems").is_some() { FROMITEMS.store(true, std::sync::atomic::Ordering::Relaxed); let set = ONLYSET.get().cloned().unwrap_or_default(); let mut j = cx.jobs.lock().unwrap(); j.clear();
        for id in set { if !cx.done.contains_key(&id) { println!("note: item {:016x} not closed yet", id); continue; }
            match rows_from_path(&cx.st, &cx.dir, id, &*cx.lists_ok) { Ok(r) => j.push((id, r)), Err(e) => { println!("error: {:016x}: {}", id, e); println!("VERDICT REJECT"); std::process::exit(1); } } } }
    let mut hs = Vec::new();
    for _ in 0..thr {
        let cx = cx.clone();
        hs.push(std::thread::Builder::new().stack_size(256 << 20).spawn(move || {
            let mut st = Stats::default(); init_tls(cx.st.nv); dom_init();
            loop {
                if !cx.errs.lock().unwrap().is_empty() { break; }
                let job = { let mut j = cx.jobs.lock().unwrap(); let x = j.pop(); if x.is_some() { *cx.active.lock().unwrap() += 1; } x };
                match job {
                    Some((id, rows)) => { if let Err(e) = run_job(&cx, id, rows, &mut st) { cx.errs.lock().unwrap().push(format!("{:016x}: {}", id, e)); } *cx.active.lock().unwrap() -= 1; }
                    None => { if *cx.active.lock().unwrap() == 0 { break; } std::thread::sleep(std::time::Duration::from_millis(20)); }
                }
            }
            finish(); dom_finish(); let mut g = cx.stats.lock().unwrap(); g.facts += st.facts; g.st_round += st.st_round; g.st_small += st.st_small; g.st_exact += st.st_exact; g.fail += st.fail; g.nodes += st.nodes; g.leaves += st.leaves; g.dead += st.dead; g.items += st.items; g.children += st.children; g.close1 += st.close1; g.close2 += st.close2; g.maxden = g.maxden.max(st.maxden); g.st_empty += st.st_empty; g.st_x += st.st_x; g.shifted += st.shifted;
        }).unwrap());
    }
    for h in hs { h.join().unwrap(); }
    let errs = cx.errs.lock().unwrap().clone();
    let s = cx.stats.lock().unwrap().clone();
    for n in &notes { println!("note: {}", n); }
    if let Some(g) = GDOM.lock().unwrap().as_ref() { dom_print(g); }
    println!("stats: nodes={} leaves={} children={} dead={} close_empty={} close_split={} items={} facts={} proved_by_rounding={} small_den={} exact_basis={} exact_lp={} empty_cells={} shifted_cuts={} maxden={} failures={}", s.nodes, s.leaves, s.children, s.dead, s.close1, s.close2, s.items, s.facts, s.st_round, s.st_small, s.st_exact, s.st_x, s.st_empty, s.shifted, s.maxden, s.fail);
    if ST_ON.load(std::sync::atomic::Ordering::Relaxed) { println!("selftest C2: mutated certificates={} rejected={} disagreements(identity vs vertex enumeration)={}", ST_N.load(std::sync::atomic::Ordering::Relaxed), ST_REJ.load(std::sync::atomic::Ordering::Relaxed), ST_DIS.load(std::sync::atomic::Ordering::Relaxed)); }
    if !errs.is_empty() { for e in errs.iter().take(5) { println!("error: {}", e); } println!("VERDICT REJECT {}", dir); std::process::exit(1); }
    // coverage of items
    let refd = cx.refd.lock().unwrap();
    let all: HashSet<u64> = cx.done.keys().filter(|&&k| k != 0).cloned().collect();
    if ONLY.load(std::sync::atomic::Ordering::Relaxed) != 0 { let miss: Vec<_> = refd.iter().filter(|k| !all.contains(k)).collect(); if !miss.is_empty() { println!("error: {} referenced items missing from done.log (e.g. {:016x})", miss.len(), miss[0]); println!("VERDICT REJECT {}", dir); std::process::exit(1); } println!("note: only-mode: {} referenced items all present in done.log; whole-tree coverage is checked only in full mode", refd.len()); }
    else if *refd != all { println!("error: items referenced ({}) differ from items closed in done.log ({})", refd.len(), all.len()); println!("VERDICT REJECT {}", dir); std::process::exit(1); }
    // statement hash
    let mut ids: Vec<(&u64, &(String, u64, u64))> = cx.done.iter().collect(); ids.sort_by_key(|x| *x.0);
    let mut h = 0xcbf29ce484222325u64; for (id, v) in ids { h = fnv(&[h.to_le_bytes().as_slice(), &id.to_le_bytes(), &v.1.to_le_bytes()].concat()); }
    println!("VERDICT PASS {} id={} hash={:016x}", dir, hdr.id, h);
    if let (Some(name), Some(tf)) = (get("append"), get("table")) {
        let mut f = std::fs::OpenOptions::new().append(true).create(true).open(tf).unwrap();
        // a statement that proves St(m; l): its list is the one named in the header id table via args "listdef="
        if let Some(ld) = get("listdef") { writeln!(f, "L {} {} {:016x} # {}", m_of(&ld), entries_of(&ld), h, name).unwrap(); }
    }
}
fn m_of(ld: &str) -> usize { ld.split(',').next().unwrap().parse().unwrap() }
fn entries_of(ld: &str) -> String { ld.split(',').skip(1).collect::<Vec<_>>().join(" ") }
