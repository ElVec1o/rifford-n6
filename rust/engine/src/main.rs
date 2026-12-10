mod exact7;
// n6c.rs -- N_6 exact-layer engine. Port of LP_CHAINS/n6_fable_f/pcv11.rs (FABLE_N6F 7.2) with:
//   * the exact (integer Farkas) layer of FABLE_N6F 7.4 (rounding, small denominator, fail counted),
//   * the tree-only certificate stream (grammar in FORMAT.md),
//   * the resumable work queue of FABLE_N6F 7.5.
// Search behaviour (candidate order, peel order, LP, pool, path cache) is unchanged from pcv11.rs; options pfix, pool, kn, score=2, subs=0,
// wtry=8, wtry2=8, mm=1 are hard-wired to the brief's values.  Everything numerical in the SEARCH is f64; only the proofs are exact.
use std::env;
use std::time::Instant;
use std::io::Write;
use std::collections::{HashSet, VecDeque};
use std::sync::{Arc, Mutex};

const MV: usize = 12;
const NM: usize = 28;
const SC: f64 = 8.0; const SCR: f64 = 524288.0; // SCR: engine-internal integer row scale (8 * 2^16), so shifted cuts g -/+ 2^-19 stay integral
const T_CHILDS: u8 = 8; const T_CHILD11: u8 = 11; // integer scale of all rows: every coefficient of every row is a multiple of 1/8
static CCL: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static CTRY: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(4);
static CBASE: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(100000);
static SAMP: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static IL: std::sync::OnceLock<Vec<(usize, Vec<(i64, i64)>)>> = std::sync::OnceLock::new();
fn nlists() -> usize { IL.get().map(|v| v.len()).unwrap_or(0) }
fn clist(lid: usize) -> (usize, Vec<(i64, i64)>) { if let Some(v) = IL.get() { if lid < v.len() { return v[lid].clone(); } } (99, Vec::new()) }
const K: usize = MV + 1;
type Form = [f64; MV + 1]; // [0] constant, [1+v] coefficient of variable v; the cell keeps form >= 0
const EPS: f64 = 1e-11;    // reduced cost tolerance

#[derive(Clone, Copy)]
struct Row { g: [f64; MV], h: f64, ir: [i64; MV + 1] }

#[derive(Clone)]
struct Lp { ids: [i32; K], binv: [[f64; K]; K], lam: [f64; K], y: [f64; K], piv: u32 }

fn zf() -> Form { [0.0; MV + 1] }
fn fsub(a: &Form, b: &Form) -> Form { let mut c = zf(); for i in 0..=MV { c[i] = a[i] - b[i]; } c }
fn fneg(a: &Form) -> Form { let mut c = zf(); for i in 0..=MV { c[i] = -a[i]; } c }
fn fscale(a: &Form, k: f64) -> Form { let mut c = zf(); for i in 0..=MV { c[i] = a[i] * k; } c }
fn feval(a: &Form, x: &[f64; K]) -> f64 { let mut s = a[0]; for v in 0..MV { s += a[1 + v] * x[v]; } s }
fn fkey(g: &Form) -> [i32; MV + 1] { let mut k = [0i32; MV + 1]; for i in 0..=MV { k[i] = (g[i] * SC).round() as i32; } k }
fn frac(s: &str) -> (f64, f64) { let mut it = s.split('/'); let a: f64 = it.next().unwrap().parse().unwrap(); let b: f64 = it.next().map(|x| x.parse().unwrap()).unwrap_or(1.0); (a, b) }

// ---- varints ----
fn put_u(o: &mut Vec<u8>, mut x: u64) { while x >= 128 { o.push((x & 127) as u8 | 128); x >>= 7; } o.push(x as u8); }
fn put_i(o: &mut Vec<u8>, x: i64) { put_u(o, ((x << 1) ^ (x >> 63)) as u64); }
fn get_u(b: &[u8], p: &mut usize) -> u64 { let mut x = 0u64; let mut s = 0; loop { let c = b[*p]; *p += 1; x |= ((c & 127) as u64) << s; if c < 128 { return x; } s += 7; } }
fn get_i(b: &[u8], p: &mut usize) -> i64 { let u = get_u(b, p); ((u >> 1) as i64) ^ -((u & 1) as i64) }
fn fnv(h: u64, b: &[u8]) -> u64 { let mut h = h; for &c in b { h ^= c as u64; h = h.wrapping_mul(0x100000001b3); } h }
const FNV0: u64 = 0xcbf29ce484222325;

// stream tags (FORMAT.md)
const T_ENTER: u8 = 1; const T_CHILD: u8 = 2; const T_CLOSE: u8 = 3; const T_ITEM: u8 = 4; const T_DEAD: u8 = 5; const T_UNRES: u8 = 6; const T_BAD: u8 = 7;

#[derive(Clone)]
struct Seg { enter: Vec<u8>, cuts: Vec<(u16, u64)>, fin: u16, fine: u64 } // fin: 0 = remainder (all cuts apply), 1+idx = child of facet idx, 1000+idx = child of the shifted facet {f <= 2^-19}; cuts: idx, or 256+idx = shifted cut f >= 2^-19

struct Eng {
    n: usize, d: f64, nv: usize, wins: Vec<(i64, f64, f64)>, rows: Vec<Row>,
    nodes: u64, bad: u64, lps: u64, pivs: u64, anomalies: u64, thin: u64, refac: u64, cold: u64, budget: u64, tlim: f64, start: Instant, trunc: bool, bhit: bool, abort: bool,
    wlps: u64, maxrows: usize, first_bad: Option<Vec<f64>>, first_unres: Option<Vec<f64>>, stop: bool, maxdepth: usize, wtry: usize, hist: [u64; 16],
    zp: bool, mm: bool, subs: bool, sb: f64, leaves: u64, pieces: u64, unres: u64, rmin: f64, kmin: usize, score: u32, wl: [u64; 40], kl: [u64; 9],
    wtry2: usize, skipc: u64, newpts: Vec<[f64; K]>, known: HashSet<[i32; MV + 1]>, trail: Vec<[i32; MV + 1]>, khit: u64, nk: HashSet<[i32; MV + 1]>, trail2: Vec<[i32; MV + 1]>, ncert: u64, ncert0: u64,
    want: bool, cert: Option<([i32; K], [f64; K], f64)>, docert: bool, calive: u64, cnone: u64, cc0: u64, cok1: u64, cok2: u64, cok3: u64, cfail: u64, cdmax: u32, inexact: u64, icl: u32, tol: f64, cl: [u64; 8],
    // exact-layer / certificate output
    unproved: u64, rgraft: u64, rfixed: u64, rnodes: u64, rnull: u64, rnocover: u64, rbad: u64, tiny: u64, residual: u64, xtrue: u64, xfalse: u64, xempty: u64, xunk: u64, ban: Vec<Vec<u8>>, cempty: u64, fdepth: u32, forced: u64, hardfail: u64, qmode: bool, path: Vec<Seg>, newitems: Vec<(u64, Vec<u8>)>, sbuf: Vec<u8>, sw: Option<std::io::BufWriter<std::fs::File>>, sbytes: u64, shash: u64, nitems: u64,
    uthin: u64, nrootrows: usize, kn: bool,
}

impl Eng {
    fn r(&self, i: usize) -> usize { 1 + i - 2 }
    fn y(&self, i: usize) -> usize { 1 + self.n - 1 + i - 2 }
    fn over(&mut self) -> bool {
        if self.trunc { return true; }
        if self.nodes >= self.budget { self.trunc = true; self.bhit = true; }
        if (self.lps & 1023 == 0 && self.start.elapsed().as_secs_f64() > self.tlim) || (self.stop && self.bad > 0) { self.trunc = true; self.abort = true; }
        self.trunc
    }
    fn push(&mut self, f: &Form) {
        let mut s = 0.0; for v in 0..self.nv { s += f[1 + v] * f[1 + v]; }
        let s = s.sqrt();
        let mut ir = [0i64; MV + 1]; for i in 0..=MV { ir[i] = (f[i] * SCR).round() as i64; if (f[i] * SCR - ir[i] as f64).abs() > 1e-9 { self.inexact += 1; } }
        if s < 1e-300 { self.rows.push(Row { g: [0.0; MV], h: if f[0] > 0.0 { 10.0 } else { 0.0 }, ir }); return; } // constant form: "t <= 10" (no constraint) or "t <= 0" (dead)
        let mut g = [0.0; MV]; for v in 0..self.nv { g[v] = -f[1 + v] / s; }
        self.rows.push(Row { g, h: f[0] / s, ir });
        if self.rows.len() > self.maxrows { self.maxrows = self.rows.len(); }
    }
    fn cold(&mut self, lp: &mut Lp) {
        self.cold += 1;
        let kk = self.nv + 1;
        for k in 0..kk { lp.ids[k] = -(k as i32) - 1; for c in 0..kk { lp.binv[k][c] = if k == c { 1.0 } else { 0.0 }; } lp.lam[k] = 0.0; }
        lp.lam[self.nv] = 1.0; lp.piv = 0;
    }
    fn refactor(&mut self, lp: &mut Lp) -> bool {
        self.refac += 1;
        let kk = self.nv + 1; let nv = self.nv;
        // B[c][k] = entry c of basic column k
        let mut a = [[0.0f64; 2 * K]; K];
        for k in 0..kk {
            let id = lp.ids[k];
            if id < 0 { a[(-id - 1) as usize][k] = 1.0; } else { let r = &self.rows[id as usize]; for v in 0..nv { a[v][k] = r.g[v]; } a[nv][k] = 1.0; }
        }
        for c in 0..kk { a[c][kk + c] = 1.0; }
        for col in 0..kk {
            let mut p = col; let mut best = a[col][col].abs();
            for r in col + 1..kk { if a[r][col].abs() > best { best = a[r][col].abs(); p = r; } }
            if best < 1e-13 { return false; }
            if p != col { a.swap(p, col); }
            let inv = 1.0 / a[col][col];
            for c in 0..2 * kk { a[col][c] *= inv; }
            for r in 0..kk { if r != col { let f = a[r][col]; if f != 0.0 { for c in 0..2 * kk { a[r][c] -= f * a[col][c]; } } } }
        }
        for k in 0..kk { for c in 0..kk { lp.binv[k][c] = a[k][kk + c]; } lp.lam[k] = lp.binv[k][nv]; if lp.lam[k] < -1e-7 { return false; } }
        lp.piv = 0;
        true
    }
    // true = the cell given by self.rows (all of them) has inradius > TOL; lp must be a dual-feasible basis for a prefix of rows
    fn lp_solve(&mut self, lp: &mut Lp) -> bool {
        self.lps += 1;
        let kk = self.nv + 1; let nv = self.nv; let m = self.rows.len();
        if lp.piv > 24 { if !self.refactor(lp) { self.cold(lp); } }
        let mut it = 0u32; let mut bland = false;
        loop {
            let mut cb = [0.0f64; K];
            for k in 0..kk { cb[k] = if lp.ids[k] < 0 { 2.0 } else { self.rows[lp.ids[k] as usize].h }; }
            let mut obj = 0.0; for k in 0..kk { obj += cb[k] * lp.lam[k]; }
            if obj <= self.tol && (!self.want || obj < -1e-6) { if obj > -1e-7 { self.thin += 1; } if self.want { self.cert = Some((lp.ids, lp.lam, obj)); } return false; }
            for c in 0..kk { let mut s = 0.0; for k in 0..kk { s += cb[k] * lp.binv[k][c]; } lp.y[c] = s; }
            let mut best = -EPS; let mut q = usize::MAX;
            let yt = lp.y[nv];
            for i in 0..m {
                let r = &self.rows[i]; let mut s = r.h - yt; for v in 0..nv { s -= r.g[v] * lp.y[v]; }
                if s < best { best = s; q = i; if bland { break; } }
            }
            if q == usize::MAX { if self.want && obj <= self.tol { self.cert = Some((lp.ids, lp.lam, obj)); return false; } return yt > self.tol; }
            let rq = self.rows[q];
            let mut dc = [0.0f64; K];
            for k in 0..kk { let mut s = lp.binv[k][nv]; for v in 0..nv { s += lp.binv[k][v] * rq.g[v]; } dc[k] = s; }
            let mut r = usize::MAX; let mut th = f64::INFINITY;
            for k in 0..kk { if dc[k] > 1e-11 { let x = lp.lam[k].max(0.0) / dc[k];
                if r == usize::MAX || x < th - 1e-15 || (x <= th + 1e-15 && !bland && dc[k] > dc[r]) { th = x; r = k; } } }
            if r == usize::MAX { self.anomalies += 1; return true; }
            let inv = 1.0 / dc[r];
            for c in 0..kk { lp.binv[r][c] *= inv; }
            lp.lam[r] = th;
            for k in 0..kk { if k != r { let f = dc[k]; if f != 0.0 { for c in 0..kk { lp.binv[k][c] -= f * lp.binv[r][c]; } lp.lam[k] -= f * th; } } }
            lp.ids[r] = q as i32; lp.piv += 1; self.pivs += 1; it += 1;
            if it == 300 { bland = true; if !self.refactor(lp) { self.cold(lp); } }
            if it > 6000 { self.anomalies += 1; return true; }
        }
    }
    // push one cut and solve from a copy of lp; returns the new state if alive (the row stays pushed in both cases)
    fn cut(&mut self, lp: &Lp, f: &Form) -> Option<Lp> {
        self.push(f);
        let mut q = lp.clone();
        if self.lp_solve(&mut q) { Some(q) } else { None }
    }
    fn wlo(&self, w: usize) -> f64 { self.wins[w].1 }
    fn whi(&self, w: usize) -> f64 { self.wins[w].2 }
    // inradius of cell ∩ {f >= 0}, or None if dead
    fn radius_with(&mut self, lp: &Lp, f: &Form) -> Option<[f64; K]> {
        let m = self.rows.len(); let r = self.cut(lp, f).map(|q| q.y); self.rows.truncate(m); r
    }
    // jump form for skipping runners k+1..n (nested cascade), and its validity forms (each must be >= 0)
    // Witness = (window w, tracked set T (bitmask, bit i-2 for runner i), one gap per tracked runner, jump id for the skipped set G).
    // Sufficient condition: the common part of the window and the chosen gaps is an interval of length >= J_G.
    // id = 0: nested cascade over G (fastest first: L = 2 L' + a_g, valid when L' <= (1 - 2/D) rho_g).
    // id > 0: Lemma M (FABLE_SHRINK section 2) with C = 0, multiplicity n_g = 2-bit digit of id (order: increasing runner index in G):
    //         J = sum n_g a_g (a_g = 2 rho_g / D), valid when J <= n_g rho_g for every g in G.
    fn skipped(&self, mask: i64) -> Vec<usize> { (2..=self.n).filter(|i| (mask >> (i - 2)) & 1 == 0).collect() }
    fn jump(&self, mask: i64, id: i64) -> (Form, Vec<Form>) {
        let d = self.d; let mut l = zf(); let mut val = Vec::new();
        let g = self.skipped(mask);
        if id > 0 {
            for (q, &i) in g.iter().enumerate() { let ni = ((id >> (2 * q)) & 3) as f64; l[self.r(i)] += ni * 2.0 / d; }
            for (q, &i) in g.iter().enumerate() { let ni = ((id >> (2 * q)) & 3) as f64; let mut c = fneg(&l); c[self.r(i)] += ni; val.push(c); }
            return (l, val);
        }
        for (q, &i) in g.iter().enumerate().rev() {
            if q + 1 < g.len() { let mut c = fneg(&l); c[self.r(i)] += (d - 2.0) / d; val.push(c); }
            let mut nl = fscale(&l, 2.0); nl[self.r(i)] += 2.0 / d; l = nl;
        }
        (l, val)
    }
    fn cands(&mut self, c: &[f64; K]) -> Vec<(f64, usize, usize, [i64; NM])> {
        let n = self.n; let d = self.d;
        let mut cands: Vec<(f64, usize, usize, [i64; NM])> = Vec::new();
        let mut arcs: Vec<(f64, f64)> = Vec::new();
        let full: i64 = (1i64 << (n - 1)) - 1;
        for mask in 0..=full {
            let k = mask.count_ones() as usize;
            if k + 1 < self.kmin { continue; }
            if !self.subs && mask != (1i64 << k) - 1 { continue; } // subs=0: only "slowest k tracked" (suffix skipped)
            let nf = n - 1 - k;
            let mut bid: i64 = -1; let mut bl = f64::INFINITY;
            let tot: i64 = if self.mm && nf >= 1 { 1i64 << (2 * nf) } else { 1 };
            for id in 0..tot {
                if id > 0 { let mut okd = true; for q in 0..nf { if (id >> (2 * q)) & 3 == 0 { okd = false; break; } } if !okd { continue; } }
                let (lk, val) = self.jump(mask, id);
                if val.iter().any(|f| feval(f, c) <= 0.0) { continue; }
                let lv = feval(&lk, c); if lv < bl { bl = lv; bid = id; }
            }
            if bid < 0 { continue; }
            let lval = bl;
            'win: for w in 0..self.wins.len() {
                let j = self.wins[w].0 as f64;
                let wl = self.wlo(w); let wh = self.whi(w);
                if wh - wl < lval { continue; }
                arcs.clear();
                for i in 2..=n {
                    if (mask >> (i - 2)) & 1 == 0 { continue; }
                    let rho = c[self.r(i) - 1]; if rho <= 1e-12 { continue 'win; }
                    let o = if self.zp { 0.0 } else { j * c[self.y(i) - 1] }; let h = rho / d;
                    let m0 = ((wl + o - h) / rho).floor() as i64; let m1 = ((wh + o + h) / rho).ceil() as i64;
                    if m1 - m0 > 4000 { continue 'win; }
                    for m in m0..=m1 { let ctr = m as f64 * rho - o; arcs.push((ctr - h, ctr + h)); }
                }
                arcs.sort_by(|x, y| x.0.partial_cmp(&y.0).unwrap());
                let mut e = wl;
                let mut gaps: Vec<(f64, f64)> = Vec::new();
                for &(l, r) in arcs.iter() {
                    if l > e { let hi = l.min(wh); if hi - e - lval > 0.0 { gaps.push((e, hi)); } }
                    if r > e { e = r; }
                    if e >= wh { break; }
                }
                if e < wh && wh - e - lval > 0.0 { gaps.push((e, wh)); }
                for &(g0, g1) in gaps.iter() {
                    let t = 0.5 * (g0 + g1);
                    let mut mi = [0i64; NM]; mi[0] = bid; mi[1] = mask;
                    for i in 2..=n { if (mask >> (i - 2)) & 1 == 0 { continue; } let rho = c[self.r(i) - 1]; let o = if self.zp { 0.0 } else { j * c[self.y(i) - 1] }; mi[i] = ((t + o) / rho).floor() as i64; }
                    let rel = (g1 - g0 - lval) / (wh - wl).max(1e-12);
                    let sc = match self.score { 0 => rel, 1 => g1 - g0 - lval, 2 => rel / j.max(1.0), _ => rel / j.max(1.0) * self.sb.powi(nf as i32) };
                    cands.push((sc, w, k, mi));
                }
            }
        }
        if self.icl > 0 { self.icands(c, &mut cands); }
        if CCL.load(std::sync::atomic::Ordering::Relaxed) > 0 { self.ccands(c, &mut cands); }
        cands.sort_by(|x, y| y.0.partial_cmp(&x.0).unwrap());
        cands
    }
    // ---- witness records (FORMAT.md) ----
    fn enc_wit(&self, w: usize, mi: &[i64; NM], o: &mut Vec<u8>) {
        if mi[0] <= -201 {
            let lid = (-201 - mi[0]) as usize; let (f, l) = clist(lid); let k = self.n - f - 1;
            o.push(3); put_u(o, lid as u64); put_u(o, mi[1] as u64); put_u(o, mi[3] as u64); put_i(o, mi[NM - 2]);
            for e in 0..l.len() { for t in 0..k { put_i(o, mi[4 + e * k + t]); } }
        } else if mi[0] <= -101 {
            let lid = (-101 - mi[0]) as usize; let (f, l) = clist(lid); let k = self.n - f - 1;
            o.push(2); put_u(o, lid as u64); put_u(o, mi[1] as u64); put_u(o, mi[3] as u64);
            for e in 0..l.len() { for t in 0..k { put_i(o, mi[4 + e * k + t]); } }
        } else {
            o.push(0); put_u(o, mi[0] as u64); put_u(o, mi[1] as u64); put_u(o, w as u64);
            for i in 2..=self.n { if (mi[1] >> (i - 2)) & 1 == 1 { put_i(o, mi[i]); } }
        }
    }
    fn dec_wit(&self, b: &[u8]) -> (usize, [i64; NM]) {
        let mut p = 0usize; let mut mi = [0i64; NM];
        let kind = b[p]; p += 1;
        if kind == 3 {
            let lid = get_u(b, &mut p) as usize; let (f, l) = clist(lid); let k = self.n - f - 1;
            mi[0] = -201 - lid as i64; mi[1] = get_u(b, &mut p) as i64; mi[3] = get_u(b, &mut p) as i64; mi[NM - 2] = get_i(b, &mut p);
            for e in 0..l.len() { for t in 0..k { mi[4 + e * k + t] = get_i(b, &mut p); } }
            (((mi[3] & 63) as usize), mi)
        } else if kind == 2 {
            let lid = get_u(b, &mut p) as usize; let (f, l) = clist(lid); let k = self.n - f - 1;
            mi[0] = -101 - lid as i64; mi[1] = get_u(b, &mut p) as i64; mi[3] = get_u(b, &mut p) as i64;
            for e in 0..l.len() { for t in 0..k { mi[4 + e * k + t] = get_i(b, &mut p); } }
            (((mi[3] & 63) as usize), mi)
        } else {
            mi[0] = get_u(b, &mut p) as i64; mi[1] = get_u(b, &mut p) as i64; let w = get_u(b, &mut p) as usize;
            for i in 2..=self.n { if (mi[1] >> (i - 2)) & 1 == 1 { mi[i] = get_i(b, &mut p); } }
            (w, mi)
        }
    }
    // ---- stream output ----
    fn wr(&mut self, b: &[u8]) {
        if let Some(w) = self.sw.as_mut() { w.write_all(b).unwrap(); self.sbytes += b.len() as u64; self.shash = fnv(self.shash, b); }
    }
    fn serialize_path(&self) -> Vec<u8> {
        let mut b = Vec::new(); put_u(&mut b, self.path.len() as u64);
        for s in &self.path { put_u(&mut b, s.enter.len() as u64); b.extend_from_slice(&s.enter); put_u(&mut b, s.cuts.len() as u64); for &(c, e) in &s.cuts { put_u(&mut b, c as u64); if c >= 256 { put_u(&mut b, e); } } put_u(&mut b, s.fin as u64); if s.fin >= 1000 { put_u(&mut b, s.fine); } }
        b
    }
    fn emit_item(&mut self) {
        let b = self.serialize_path(); let id = fnv(FNV0, &b);
        self.newitems.push((id, b)); self.nitems += 1;
        let mut t = vec![T_ITEM]; t.extend_from_slice(&id.to_le_bytes()); self.wr(&t);
    }
    fn wr_unres(&mut self, kind: u8) { self.wr(&[T_UNRES, kind]); }
    fn wr_bad(&mut self, c: &[f64; K]) { if self.sw.is_some() { let mut t = vec![T_BAD]; for v in 0..self.nv { t.extend_from_slice(&c[v].to_bits().to_le_bytes()); } self.wr(&t); } }
    fn fidx(fs: &[Form], g: &Form) -> usize { fs.iter().position(|x| x == g).unwrap() }
    // ---- exact layer: integer Farkas proof of "g >= 0 on the cell (rows as they stand)" ----
    // Uses the f64 dual vector of the dead LP "cell with -g >= 0".  Returns 1 = rounded multipliers (scale 2^44) with box slack,
    // 2 = small common denominator (<= 5040), 0 = not proved by these two stages.  The check itself is exact i128 arithmetic.
    fn certify_ge(&mut self, lp: &Lp, g: &Form) -> u32 {
        let nv = self.nv; let m = self.rows.len();
        self.want = true; self.cert = None;
        let dead = self.radius_with(lp, &fneg(g)).is_none();
        self.want = false;
        if !dead { self.calive += 1; return 0; }
        let (ids, lam, _obj) = match self.cert.take() { Some(c) => c, None => { self.cnone += 1; return 0; } };
        let gi = { let mut k = [0i128; MV + 1]; for i in 0..=MV { k[i] = (g[i] * SCR).round() as i128; } k };
        let norm = |ir: &[i64; MV + 1]| -> f64 { let mut s = 0.0; for v in 0..nv { let a = ir[1 + v] as f64 / SCR; s += a * a; } s.sqrt() };
        let mut mc = 0.0f64; let mut terms: Vec<(i32, f64)> = Vec::new();
        for k in 0..=nv { let id = ids[k]; let l = lam[k]; if l <= 0.0 { continue; }
            if id < 0 { terms.push((id, l * SCR)); }
            else if id as usize == m { let mut s = 0.0; for v in 0..nv { s += g[1 + v] * g[1 + v]; } mc = l / s.sqrt(); }
            else { let s = norm(&self.rows[id as usize].ir); if s < 1e-300 { continue; } terms.push((id, l / s)); } }
        if mc <= 1e-14 { self.cc0 += 1; return 0; }
        let try_scale = |eng: &Eng, sc: f64, exactint: bool| -> bool {
            let mcr = (mc * sc).round(); if mcr < 1.0 { return false; }
            let mut e = [0i128; MV + 1]; for i in 0..=MV { e[i] = (mcr as i128) * gi[i]; }
            for &(id, w) in &terms { let x = w * sc; let r = x.round(); if exactint && (x - r).abs() > 1e-5 * (1.0 + x.abs()) { return false; } let mu = r as i128; if mu <= 0 { continue; }
                if id < 0 { let v = (-id - 1) as usize; if v < nv { e[0] -= 2 * mu; e[1 + v] += mu; } else { e[0] -= 2 * mu; } }
                else { let ir = &eng.rows[id as usize].ir; for i in 0..=MV { e[i] -= mu * ir[i] as i128; } } }
            let mut lo = e[0]; for v in 0..nv { if e[1 + v] < 0 { lo += e[1 + v]; } }
            lo >= 0 };
        if try_scale(self, 17592186044416.0, false) { self.cok1 += 1; return 1; }
        for d in 1..=5040u32 { if try_scale(self, d as f64 / mc, true) { self.cok2 += 1; if d > self.cdmax { self.cdmax = d; } return 2; } }
        self.cfail += 1; 0
    }
    fn prove(&mut self, lp: &Lp, g: &Form) -> bool {
        if !self.docert { return true; }
        if self.certify_ge(lp, g) != 0 { return true; }
        let mut gx = [0i128; ex::NVMAX + 1]; for i in 0..=MV { let x = g[i] * SCR; let r = x.round(); if (x - r).abs() > 1e-9 { self.unproved += 1; return false; } gx[i] = r as i128; }
        let rows: Vec<ex::F> = self.rows.iter().map(|r| { let mut f = [0i128; ex::NVMAX + 1]; for i in 0..=MV { f[i] = r.ir[i] as i128; } f }).collect();
        if ex::prove_x(&rows, &gx, self.nv) { self.cok3 += 1; return true; }
        // exact rung (DESIGN_THIN 2.1): rational simplex, warm-started from the f64 basis
        let nv = self.nv;
        let warm: Vec<usize> = ex::solve_lp(&rows, &gx, nv).map(|l| l.basis.clone()).unwrap_or_default();
        let rv: Vec<Vec<i128>> = rows.iter().map(|r| r[..=nv].to_vec()).collect(); let gv: Vec<i128> = gx[..=nv].to_vec();
        match exact7::decide(&rv, &gv, nv, &warm) {
            exact7::Fx::True => { self.xtrue += 1; true }
            exact7::Fx::Empty => { self.xempty += 1; true }
            exact7::Fx::False => { self.xfalse += 1; self.unproved += 1; false }
            exact7::Fx::Unknown => { self.xunk += 1; self.unproved += 1; false }
        }
    }

    // ---- interval-form cluster witnesses (Lemma ICW of FABLE_N6F): free real t instead of the integer nn; needs a common t-interval of length >= rho_c ----
    // mi layout: [0] = -101 - lid, [1] = mask, [3] = packed window indices, [4 + e*k + t] = gap indices (as for the integer form)
    fn icands(&mut self, c: &[f64; K], cands: &mut Vec<(f64, usize, usize, [i64; NM])>) {
        let n = self.n; let d = self.d;
        for lid in 0..nlists() {
            if (self.icl >> lid) & 1 == 0 { continue; }
            let (f, l) = clist(lid);
            if f + 1 > n { continue; }
            let a = n - f; let k = a - 1;
            if 4 + l.len() * k > NM { continue; }
            let cc = a + 1; let rc = c[self.r(cc) - 1]; if rc <= 1e-12 { continue; }
            let mask: i64 = (1i64 << k) - 1;
            // cur: list of (t_lo, t_hi, mi)
            let mut cur: Vec<(f64, f64, [i64; NM])> = Vec::new();
            let mut m0 = [0i64; NM]; m0[0] = -101 - lid as i64; m0[1] = mask;
            cur.push((f64::NEG_INFINITY, f64::INFINITY, m0));
            for (e, &(jp, kap)) in l.iter().enumerate() {
                let jf = jp as f64;
                // allowed t-intervals of this entry
                let mut lst: Vec<(f64, f64, i64, [i64; 4])> = Vec::new();
                for w in 0..self.wins.len() {
                    if !self.zp && self.wins[w].0 != jp { continue; }
                    let (wl, wh) = (self.wlo(w), self.whi(w));
                    // gaps of the tracked runners inside the window, by recursion over runners
                    let mut gs: Vec<(f64, f64, [i64; 4])> = vec![(wl, wh, [0; 4])];
                    for i in 2..=a {
                        let rho = c[self.r(i) - 1]; if rho <= 1e-12 { gs.clear(); break; }
                        let oi = if self.zp { 0.0 } else { jf * c[self.y(i) - 1] };
                        let mut ng = Vec::new();
                        for &(g0, g1, mm) in gs.iter() {
                            let ma = ((g0 + oi) / rho - 1.0).floor() as i64; let mb = ((g1 + oi) / rho).ceil() as i64;
                            if mb - ma > 4000 { continue; }
                            for m in ma..=mb { let lo = (m as f64 + 1.0 / d) * rho - oi; let hi = (m as f64 + 1.0 - 1.0 / d) * rho - oi;
                                let (x0, x1) = (g0.max(lo), g1.min(hi)); if x1 - x0 > (1.0 - 2.0 / d) * rc { let mut m2 = mm; m2[i - 2] = m; ng.push((x0, x1, m2)); } }
                        }
                        gs = ng;
                    }
                    for &(g0, g1, mm) in gs.iter() {
                        let t0 = (g0 - (kap as f64 + 1.0 / d) * rc) / jf; let t1 = (g1 - (kap as f64 + 1.0 - 1.0 / d) * rc) / jf;
                        if t1 > t0 { lst.push((t0, t1, w as i64, mm)); }
                    }
                }
                let mut nxt = Vec::new();
                for &(a0, a1, mi) in cur.iter() { for &(t0, t1, w, mm) in lst.iter() {
                    let (x0, x1) = (a0.max(t0), a1.min(t1));
                    if x1 - x0 > rc { let mut m2 = mi; m2[3] |= w << (6 * e); for q in 0..k { m2[4 + e * k + q] = mm[q]; } nxt.push((x0, x1, m2)); }
                } }
                cur = nxt; if cur.is_empty() { break; }
                if cur.len() > 20000 { cur.clear(); break; }
            }
            for &(x0, x1, mi) in cur.iter() { let mut mi = mi; mi[NM - 1] = (1000.0 * (x1 - x0) / rc.max(1e-9)).min(1e15) as i64; let w0 = (mi[3] & 63) as usize; cands.push((1e6_f64 * 2.0 * (x1 - x0 - rc) / rc.max(1e-9), w0, k, mi)); }
        }
    }
    // ---- integer-form cluster witness (Lemma CW, unit frame): fixed integer N; entry (j,kappa) uses the base-runner period M = j N + kappa ----
    // facets: (M+1/D) rho_c >= A, (M+1-1/D) rho_c <= B, (M+1/D) rho_c >= (m+1/D) rho_i, (M+1-1/D) rho_c <= (m+1-1/D) rho_i for tracked i.
    fn ccands(&mut self, c: &[f64; K], out: &mut Vec<(f64, usize, usize, [i64; NM])>) {
        let mut cv: Vec<(f64, usize, usize, [i64; NM])> = Vec::new();
        self.ccands0(c, &mut cv);
        cv.sort_by(|x, y| y.0.partial_cmp(&x.0).unwrap()); cv.truncate(16); out.extend(cv);
    }
    fn ccands0(&mut self, c: &[f64; K], cands: &mut Vec<(f64, usize, usize, [i64; NM])>) {
        let n = self.n; let d = self.d; let ccl = CCL.load(std::sync::atomic::Ordering::Relaxed); let cbase = CBASE.load(std::sync::atomic::Ordering::Relaxed) as f64;
        let wmax = self.wins.iter().map(|w| w.2).fold(0.0, f64::max);
        for lid in 0..nlists() {
            if (ccl >> lid) & 1 == 0 { continue; }
            let (f, l) = clist(lid);
            if f + 1 > n { continue; }
            let a = n - f; let k = a - 1;
            if 4 + l.len() * k > NM - 2 { continue; }
            let cc = a + 1; let rc = c[self.r(cc) - 1]; if rc <= 1e-3 { continue; }
            let mask: i64 = (1i64 << k) - 1;
            let jmin = l.iter().map(|e| e.0).min().unwrap() as f64;
            let yc = if self.zp { 0.0 } else { c[self.y(cc) - 1] };
            let (n0, n1) = if self.zp { (0i64, (wmax / rc / jmin) as i64 + 2) } else { ((-3.0 / rc) as i64 - 2, (4.0 / rc) as i64 + 2) };
            'nn: for nn in n0..=n1 {
                let mut mi = [0i64; NM]; mi[0] = -201 - lid as i64; mi[1] = mask; mi[NM - 2] = nn;
                let mut slack = f64::INFINITY;
                for (e, &(jp, kap)) in l.iter().enumerate() {
                    let jf = jp as f64; let base = jf * (nn as f64 * rc - yc) + kap as f64 * rc;
                    if self.zp && jp * nn + kap < 0 { continue 'nn; }
                    let a0 = base + rc / d; let b0 = base + (1.0 - 1.0 / d) * rc;
                    let mut wsel = usize::MAX;
                    for w in 0..self.wins.len() { if !self.zp && self.wins[w].0 != jp { continue; } if a0 > self.wlo(w) && b0 < self.whi(w) { wsel = w; slack = slack.min(a0 - self.wlo(w)).min(self.whi(w) - b0); break; } }
                    if wsel == usize::MAX { continue 'nn; }
                    mi[3] |= (wsel as i64) << (6 * e);
                    for i in 2..=a {
                        let rho = c[self.r(i) - 1]; if rho <= 1e-12 { continue 'nn; }
                        let oi = if self.zp { 0.0 } else { jf * c[self.y(i) - 1] };
                        let g = ((a0 + oi) / rho - 1.0 / d).floor(); let lo = (g + 1.0 / d) * rho - oi; let hi = (g + 1.0 - 1.0 / d) * rho - oi;
                        if !(a0 > lo && b0 < hi) { continue 'nn; }
                        slack = slack.min(a0 - lo).min(hi - b0);
                        mi[4 + e * k + (i - 2)] = g as i64;
                    }
                }
                cands.push((cbase * (1.0 + slack / rc), (mi[3] & 63) as usize, k, mi));
            }
        }
    }
    fn cfacets(&self, mi: &[i64; NM]) -> Vec<Form> {
        let d = self.d; let lid = (-201 - mi[0]) as usize; let (f, l) = clist(lid);
        let a = self.n - f; let k = a - 1; let cc = a + 1; let nn = mi[NM - 2];
        let mut out = Vec::new();
        for (e, &(jp, kap)) in l.iter().enumerate() {
            let jf = jp as f64; let m = (jp * nn + kap) as f64; let w = ((mi[3] >> (6 * e)) & 63) as usize;
            // lo_s = (M + 1/D) rho_c - j y_c ; hi_s = (M + 1 - 1/D) rho_c - j y_c   (y_c absent in the unit frame)
            let mut los = zf(); los[self.r(cc)] = m + 1.0 / d; let mut his = zf(); his[self.r(cc)] = m + 1.0 - 1.0 / d;
            if !self.zp { los[self.y(cc)] = -jf; his[self.y(cc)] = -jf; }
            let mut g = los; g[0] -= self.wlo(w); out.push(g);
            let mut g = fneg(&his); g[0] += self.whi(w); out.push(g);
            for i in 2..=a {
                let mg = mi[4 + e * k + (i - 2)] as f64;
                let mut gl = zf(); gl[self.r(i)] = mg + 1.0 / d; let mut gh = zf(); gh[self.r(i)] = mg + 1.0 - 1.0 / d;
                if !self.zp { gl[self.y(i)] = -jf; gh[self.y(i)] = -jf; }
                out.push(fsub(&los, &gl)); out.push(fsub(&gh, &his));
            }
        }
        out
    }
    fn ifacets(&self, mi: &[i64; NM]) -> Vec<Form> {
        let d = self.d; let lid = (-101 - mi[0]) as usize; let (f, l) = clist(lid);
        let a = self.n - f; let k = a - 1; let cc = a + 1;
        // lower bounds j' t >= A - (kappa + 1/D) rho_c ; upper bounds j' t <= B - (kappa + 1 - 1/D) rho_c
        let mut los: Vec<(f64, Form)> = Vec::new(); let mut ups: Vec<(f64, Form)> = Vec::new();
        for (e, &(jp, kap)) in l.iter().enumerate() {
            let jf = jp as f64; let w = ((mi[3] >> (6 * e)) & 63) as usize;
            let mut lo = zf(); lo[0] = self.wlo(w); lo[self.r(cc)] -= kap as f64 + 1.0 / d; los.push((jf, lo));
            let mut up = zf(); up[0] = self.whi(w); up[self.r(cc)] -= kap as f64 + 1.0 - 1.0 / d; ups.push((jf, up));
            for i in 2..=a {
                let m = mi[4 + e * k + (i - 2)] as f64;
                let mut lo = zf(); lo[self.r(i)] = m + 1.0 / d; if !self.zp { lo[self.y(i)] = -jf; } lo[self.r(cc)] -= kap as f64 + 1.0 / d; los.push((jf, lo));
                let mut up = zf(); up[self.r(i)] = m + 1.0 - 1.0 / d; if !self.zp { up[self.y(i)] = -jf; } up[self.r(cc)] -= kap as f64 + 1.0 - 1.0 / d; ups.push((jf, up));
            }
        }
        let mut out = Vec::new();
        for (ju, up) in ups.iter() { for (jl, lo) in los.iter() {
            // up/ju - lo/jl - rho_c >= 0, multiplied by ju*jl
            let mut g = fsub(&fscale(up, *jl), &fscale(lo, *ju)); g[self.r(cc)] -= ju * jl; out.push(g);
        } }
        out
    }
    fn facets(&self, w: usize, _k: usize, mi: &[i64; NM]) -> Vec<Form> {
        if mi[0] <= -201 { return self.cfacets(mi); }
        if mi[0] <= -101 { return self.ifacets(mi); }
        let d = self.d; let j = self.wins[w].0 as f64; let mask = mi[1];
        let (lk, val) = self.jump(mask, mi[0]);
        let lz = lk.iter().all(|&x| x == 0.0);
        let mut lows: Vec<Form> = Vec::new(); let mut ups: Vec<Form> = Vec::new();
        let mut f = zf(); f[0] = self.wlo(w); lows.push(f); let mut f = zf(); f[0] = self.whi(w); ups.push(f);
        for i in 2..=self.n {
            if (mask >> (i - 2)) & 1 == 0 { continue; }
            let m = mi[i] as f64;
            let mut lo = zf(); lo[self.r(i)] = m + 1.0 / d; if !self.zp { lo[self.y(i)] = -j; }
            let mut hi = zf(); hi[self.r(i)] = m + 1.0 - 1.0 / d; if !self.zp { hi[self.y(i)] = -j; }
            lows.push(lo); ups.push(hi);
        }
        let mut out = val;
        for (ia, lo) in lows.iter().enumerate() { for (ib, up) in ups.iter().enumerate() {
            if ia == ib && lz { continue; }
            out.push(fsub(&fsub(up, lo), &lk));
        } }
        out
    }
    // point-pool variant of violated: facets with a pool point outside are counted without an LP (radius -1 = not computed)
    fn violated2(&mut self, lp: &Lp, fs: &[Form], cap: usize, pts: &[[f64; K]]) -> Option<Vec<(f64, Form)>> {
        let mut v = Vec::new(); let mut rest: Vec<Form> = Vec::new();
        for g in fs {
            if g[1..].iter().all(|&x| x == 0.0) { if g[0] < 0.0 { return None; } continue; }
            if self.kn && self.known.contains(&fkey(g)) { self.khit += 1; continue; }
            if pts.iter().any(|x| feval(g, x) < -1e-9) { v.push((-1.0, *g)); if v.len() > cap { return None; } } else { rest.push(*g); }
        }
        for g in rest { self.wlps += 1; if let Some(y) = self.radius_with(lp, &fneg(&g)) { v.push((y[self.nv], g)); self.newpts.push(y); if v.len() > cap { return None; } } else if self.kn { let k = fkey(&g); if self.known.insert(k) { self.trail.push(k); } } }
        Some(v)
    }
    fn inrows(&self, x: &[f64; K], from: usize) -> bool {
        for r in &self.rows[from..] { let mut s = 0.0; for v in 0..self.nv { s += r.g[v] * x[v]; } if s > r.h + 1e-12 { return false; } } true
    }
    fn solve2(&mut self, lp: Lp, depth: usize, ppts: &[[f64; K]], prow: usize) {
        let (m1, m2) = (self.trail.len(), self.trail2.len());
        let np = self.path.len(); let tsave = self.tol;
        self.solve2i(lp, depth, ppts, prow); self.tol = tsave;
        self.path.truncate(np);
        while self.trail.len() > m1 { let k = self.trail.pop().unwrap(); self.known.remove(&k); }
        while self.trail2.len() > m2 { let k = self.trail2.pop().unwrap(); self.nk.remove(&k); }
    }
    fn solve2i(&mut self, lp: Lp, depth: usize, ppts: &[[f64; K]], prow: usize) {
        let qrest = |s: &Eng| s.qmode && s.bhit && !s.abort;
        if self.over() { if qrest(self) { self.emit_item(); } return; }
        self.nodes += 1;
        if depth > self.maxdepth { self.maxdepth = depth; }
        let c = lp.y; let nv = self.nv;
        self.tol = (1e-7 * c[nv]).max(1e-14).min(1e-9); if c[nv] < 1e-12 { self.tiny += 1; }
        if c[nv] < self.rmin { self.unres += 1; if self.first_unres.is_none() { self.first_unres = Some(self.point(&c)); } self.wr_unres(1); return; }
        let mut pts: Vec<[f64; K]> = Vec::new();
        for x in ppts { if self.inrows(x, prow) { pts.push(*x); } } pts.push(c);
        let nrow = self.rows.len();
        let cands = self.cands(&c);
        if cands.is_empty() && self.sw.is_some() { // f64 centre uncovered (often outside the domain in a thin cell): decide the cell exactly (rnode) before any BAD
            let mut ob = Vec::new(); let rb0 = self.rbad; self.rgraft += 1; let ok = self.rnode(&mut ob, 0);
            if ok { self.rfixed += 1; self.wr(&ob); return; }
            if self.rbad == rb0 { self.residual += 1; self.unres += 1; self.wr(&ob); return; } // open, not bad: residual
        }
        if cands.is_empty() { self.bad += 1; if self.first_bad.is_none() { self.first_bad = Some(self.point(&c)); } self.wr_bad(&c); return; }
        let mut best: Option<(usize, Vec<Form>, Vec<(f64, Form)>)> = None;
        let banned: Vec<bool> = cands.iter().map(|&(_, w, _, mi)| { if self.ban.is_empty() { return false; } let mut e = Vec::new(); self.enc_wit(w, &mi, &mut e); self.ban.contains(&e) }).collect();
        let idxs: Vec<usize> = { let mut ct = CTRY.load(std::sync::atomic::Ordering::Relaxed) as usize; let (mut a, mut b) = (0usize, 0usize);
            if cands.iter().any(|x| x.3[0] <= -101 && x.3[0] > -201 && x.0 >= 2e6) { ct = 0; }
            let (mut vi, mut vc, mut vo) = (Vec::new(), Vec::new(), Vec::new());
            for i in 0..cands.len() { if banned[i] { continue; } let t = cands[i].3[0];
                if t <= -201 { if a < ct { a += 1; vc.push(i); } } else if b < self.wtry2 { b += 1; if t <= -101 { vi.push(i); } else { vo.push(i); } } }
            vi.extend(vc); vi.extend(vo); vi };
        for &ci in &idxs { let (_, w, k, mi) = cands[ci];
            let fs = self.facets(w, k, &mi);
            if fs.iter().any(|g| feval(g, &c) < 0.0) { continue; }
            let cap = match &best { Some(b) => b.2.len().saturating_sub(1), None => usize::MAX };
            let r = self.violated2(&lp, &fs, cap, &pts);
            { let np = std::mem::take(&mut self.newpts); pts.extend(np); if pts.len() > 64 { let d = pts.len() - 64; pts.drain(0..d); } }
            match r { None => { self.skipc += 1; }, Some(v) => { let better = match &best { None => true, Some(b) => v.len() < b.2.len() }; if better { let z = v.is_empty(); best = Some((ci, fs, v)); if z { break; } } } }
        }
        let (ci, fs, viol0) = match best { Some(b) => b, None => { self.unres += 1; self.wr_unres(2); return; } };
        let (w_sel, k_sel, mi_sel) = { let (_, w, k, mi) = cands[ci]; (w, k, mi) };
        if mi_sel[0] <= -201 { self.cl[k_sel.min(3)] += 1; } else if mi_sel[0] <= -101 { self.cl[4 + k_sel.min(3)] += 1; } self.wl[w_sel.min(39)] += 1; self.kl[k_sel] += 1;
        if SAMP.load(std::sync::atomic::Ordering::Relaxed) > 0 && self.nodes % SAMP.load(std::sync::atomic::Ordering::Relaxed) == 0 {
            let mut t = format!("S d={} r={:.3e} k={} icw={} bid={} nv={} rows={} z=", depth, c[nv], k_sel, if mi_sel[0] <= -201 { -1200 - mi_sel[0] } else if mi_sel[0] <= -101 { -100 - mi_sel[0] } else { 0 }, mi_sel[0], viol0.len(), self.rows.len());
            for v in 0..nv { t += &format!("{:.5},", 1.0 / c[v]); }
            t += " m="; for i in 2..=self.n { t += &format!("{},", mi_sel[i]); } t += &format!(" w={}", w_sel);
            println!("{}", t);
        }
        // certificate stream: ENTER record
        if self.sw.is_some() || self.qmode {
            let mut e = vec![T_ENTER]; self.enc_wit(w_sel, &mi_sel, &mut e); self.wr(&e);
            if self.qmode { self.path.push(Seg { enter: e[1..].to_vec(), cuts: Vec::new(), fin: 0, fine: 0 }); }
        }
        let mut forced: Vec<Form> = Vec::new();
        // facts: every facet of the chosen witness that is not violated on the cell must be >= 0 there
        for g in &fs { if g[1..].iter().all(|&x| x == 0.0) { continue; } if viol0.iter().any(|x| x.1 == *g) { continue; } self.ncert0 += 1; let k = fkey(g); if self.nk.insert(k) { self.trail2.push(k); self.ncert += 1; if !self.prove(&lp, g) { self.nk.remove(&k); self.trail2.pop(); forced.push(*g); } } }
        // radii of the point-detected facets
        let mut viol: Vec<(f64, Form)> = Vec::new();
        for (r, g) in viol0 { if r >= 0.0 { viol.push((r, g)); } else { self.wlps += 1; if let Some(y) = self.radius_with(&lp, &fneg(&g)) { viol.push((y[nv], g)); } else if !self.prove(&lp, &g) { viol.push((-1.0, g)); } } }
        for g in forced { viol.push((-1.0, g)); }
        let sw = self.sw.is_some();
        if viol.is_empty() { self.leaves += 1; self.hist[0] += 1; if sw { self.wr(&[T_CLOSE, 0]); } return; }
        self.hist[viol.len().min(15)] += 1;
        let m0 = self.rows.len(); debug_assert!(m0 == nrow);
        let mut cur = lp;
        loop {
            if viol.is_empty() { self.leaves += 1; if sw { self.wr(&[T_CLOSE, 0]); } break; }
            if qrest(self) { // budget exhausted: the remainder cell is a pending item (this node becomes a pure split)
                if sw { self.wr(&[T_CLOSE, 2]); } self.emit_item(); break; }
            let mut b = 0;
            for i in 1..viol.len() { if viol[i].0 > viol[b].0 { b = i; } }
            let g = viol[b].1; let gi = Eng::fidx(&fs, &g) as u8;
            let m1 = self.rows.len();
            // (1) ordinary child {g <= 0}, or DEAD only with an exact proof of g >= 0 on cur
            let mut handled = false; let mut esh: u64 = 0;
            match self.cut(&cur, &fneg(&g)) {
                Some(q) => { if sw { self.wr(&[T_CHILD, gi]); } if self.qmode { let l = self.path.len(); self.path[l - 1].fin = 1 + gi as u16; } self.solve2(q, depth + 1, &pts, nrow); if self.qmode { let l = self.path.len(); self.path[l - 1].fin = 0; } self.rows.truncate(m1); handled = true; }
                None => { self.rows.truncate(m1); if self.prove(&cur, &g) { if sw { self.wr(&[T_DEAD, gi]); } handled = true; } }
            }
            // (2) g >= 0 is not provable and the child is f64-dead: radius-proportional shifted child (record 11), witness banned
            if !handled {
                let cc = cur.y; let r = cc[nv]; let gcv = feval(&g, &cc); let mut gn = 0.0; for v in 0..nv { gn += g[1 + v] * g[1 + v]; } let gn = gn.sqrt();
                let emax = ((gcv * 0.5 * SCR).floor()).max(0.0) as u64;
                let mut e = ((2f64.powi(-10) * r * gn).min(gcv * 0.5) * SCR).ceil().max(1.0) as u64; if e > emax { e = emax; }
                let mut q0 = None;
                if self.fdepth < 24 && emax >= 1 { loop { let mut gc = fneg(&g); gc[0] += e as f64 / SCR; q0 = self.cut(&cur, &gc); if q0.is_some() { break; } self.rows.truncate(m1); if e >= emax { break; } e = (e.saturating_mul(8)).min(emax); } }
                match q0 {
                    Some(q) => { self.forced += 1; self.fdepth += 1; let mut wb = Vec::new(); self.enc_wit(w_sel, &mi_sel, &mut wb); self.ban.push(wb);
                        if sw { let mut rb = vec![T_CHILD11, gi]; put_u(&mut rb, e); self.wr(&rb); }
                        if self.qmode { let l = self.path.len(); self.path[l - 1].fin = 1000 + gi as u16; self.path[l - 1].fine = e; }
                        self.solve2(q, depth + 1, &pts, nrow);
                        if self.qmode { let l = self.path.len(); self.path[l - 1].fin = 0; self.path[l - 1].fine = 0; }
                        self.ban.pop(); self.fdepth -= 1; self.rows.truncate(m1); esh = e; }
                    None => { self.rows.truncate(m1); // residual: the rest of this cell is left open (UNRES), never accepted
                        self.residual += 1; self.unres += 1; if sw { self.wr(&[T_CLOSE, 2]); self.wr_unres(4); } break; }
                }
            }
            if self.over() && !qrest(self) { break; }
            let mut gp = g; gp[0] -= esh as f64 / SCR;
            let m2 = self.rows.len();
            match self.cut(&cur, &gp) { Some(q) => cur = q, None => { self.rows.truncate(m2);
                if self.prove(&cur, &fneg(&gp)) { if sw { self.wr(&[T_CLOSE, 1]); } break; }
                // continuation f64-dead but not provably empty: residual (open, rejected by the checker), never a CLOSE 1 without proof
                self.residual += 1; self.unres += 1;
                if sw { self.wr(&[T_CLOSE, 2]); self.wr_unres(4); } break; } }
            if self.qmode { let l = self.path.len(); if esh > 0 { self.path[l - 1].cuts.push((256 + gi as u16, esh)); } else { self.path[l - 1].cuts.push((gi as u16, 0)); } }
            self.pieces += 1;
            if esh == 0 { let k = fkey(&g); if self.nk.insert(k) { self.trail2.push(k); } if self.known.insert(k) { self.trail.push(k); } }
            let old = std::mem::take(&mut viol);
            for (i, (_, f)) in old.iter().enumerate() { if i == b { continue; } self.wlps += 1; if let Some(y) = self.radius_with(&cur, &fneg(f)) { viol.push((y[nv], *f)); } else if !self.prove(&cur, f) { viol.push((-1.0, *f)); } }
        }
        self.rows.truncate(m0);
    }
    fn point(&self, c: &[f64; K]) -> Vec<f64> {
        let mut v = Vec::new(); for i in 2..=self.n { v.push(1.0 / c[self.r(i) - 1]); } if !self.zp { for i in 2..=self.n { v.push(c[self.y(i) - 1] / c[self.r(i) - 1]); } } v.push(c[self.nv]); v
    }
}

#[derive(Clone)]
struct Cfg { n: usize, d: f64, zp: bool, nv: usize, wins: Vec<(i64, f64, f64)>, rootf: Vec<Form>, icl: u32, rmin: f64, tol: f64, tlim: f64, budget: u64, stop: bool, wtry: usize, wtry2: usize, docert: bool, nostream: bool, args: String }

fn build(cfg: &Cfg) -> (Eng, Lp) {
    let mut e = Eng { n: cfg.n, d: cfg.d, nv: cfg.nv, wins: cfg.wins.clone(), rows: Vec::new(), nodes: 0, bad: 0, lps: 0, pivs: 0, anomalies: 0, thin: 0, refac: 0, cold: 0,
        budget: cfg.budget, tlim: cfg.tlim, start: Instant::now(), trunc: false, bhit: false, abort: false, wlps: 0, maxrows: 0, first_bad: None, first_unres: None, stop: cfg.stop, maxdepth: 0,
        wtry: cfg.wtry, hist: [0; 16], zp: cfg.zp, mm: true, subs: false, sb: 2.0, leaves: 0, pieces: 0, unres: 0, rmin: cfg.rmin, kmin: 1, score: 2, wl: [0; 40], kl: [0; 9],
        wtry2: cfg.wtry2, skipc: 0, newpts: Vec::new(), known: HashSet::new(), trail: Vec::new(), khit: 0, nk: HashSet::new(), trail2: Vec::new(), ncert: 0, ncert0: 0,
        want: false, cert: None, docert: cfg.docert, calive: 0, cnone: 0, cc0: 0, cok1: 0, cok2: 0, cok3: 0, cfail: 0, cdmax: 0, inexact: 0, icl: cfg.icl, tol: cfg.tol, cl: [0; 8],
        unproved: 0, rgraft: 0, rfixed: 0, rnodes: 0, rnull: 0, rnocover: 0, rbad: 0, tiny: 0, residual: 0, xtrue: 0, xfalse: 0, xempty: 0, xunk: 0, ban: Vec::new(), cempty: 0, fdepth: 0, forced: 0, hardfail: 0, qmode: false, path: Vec::new(), newitems: Vec::new(), sbuf: Vec::new(), sw: None, sbytes: 0, shash: FNV0, nitems: 0, uthin: 0, nrootrows: 0, kn: true };
    for f in &cfg.rootf { e.push(f); }
    e.nrootrows = e.rows.len();
    let mut lp = Lp { ids: [0; K], binv: [[0.0; K]; K], lam: [0.0; K], y: [0.0; K], piv: 0 };
    e.cold(&mut lp); e.cold = 0;
    let alive = e.lp_solve(&mut lp);
    assert!(alive, "empty root");
    (e, lp)
}

fn parse_cfg(args: &[String]) -> Cfg {
    let get = |k: &str, dflt: &str| -> String { let p = format!("{}=", k); for a in args { if a.starts_with(&p) { return a[p.len()..].to_string(); } } dflt.to_string() };
    { let il = get("il", ""); let mut v = Vec::new(); if !il.is_empty() { for part in il.split(';') { let mut it = part.split(','); let f: usize = it.next().unwrap().parse().unwrap(); let es: Vec<(i64, i64)> = it.map(|e| { let mut q = e.split(':'); (q.next().unwrap().parse().unwrap(), q.next().unwrap().parse().unwrap()) }).collect(); v.push((f, es)); } } IL.set(v).ok(); }
    let n: usize = get("n", "5").parse().unwrap(); let d: f64 = get("D", "8").parse().unwrap();
    assert!(d == 8.0, "level 1/8 only");
    let zp = get("zp", "0") == "1";
    let nv = if zp { n - 1 } else { 2 * (n - 1) }; assert!(nv <= MV);
    let wins: Vec<(i64, f64, f64)> = get("wins", "1:0,2:0,3:0,4:0,5:0").split(',').map(|s| { let mut it = s.split(':'); let j: i64 = it.next().unwrap().parse().unwrap(); let ks = it.next().unwrap();
        if ks.contains('~') { let mut t = ks.split('~'); let (a, b) = frac(t.next().unwrap()); let (c, e) = frac(t.next().unwrap()); (j, a / b, c / e) } else { let (a, b) = frac(ks); (j, a / b + 1.0 / d, a / b + 1.0 - 1.0 / d) } }).collect();
    // root rows in the order of pcv11.rs
    let r = |i: usize| 1 + i - 2; let yv = |i: usize| 1 + n - 1 + i - 2;
    let mut rootf: Vec<Form> = Vec::new();
    for v in 0..nv { let mut f = zf(); f[1 + v] = 1.0; rootf.push(f); let mut f = zf(); f[0] = 1.0; f[1 + v] = -1.0; rootf.push(f); }
    for i in 3..=n { let mut f = zf(); f[r(i - 1)] = 1.0; f[r(i)] = -1.0; rootf.push(f); }
    if !zp { for i in 2..=n { let mut f = zf(); f[r(i)] = 1.0; f[yv(i)] = -1.0; rootf.push(f); } }
    let w2 = get("w2max", ""); if !w2.is_empty() { let (a, b) = frac(&w2); let mut f = zf(); f[r(2)] = a; f[0] = -b; rootf.push(f); }
    let w2m = get("w2min", ""); if !w2m.is_empty() { let (a, b) = frac(&w2m); let mut f = zf(); f[r(2)] = -a; f[0] = b; rootf.push(f); }
    let caps = get("caps", ""); if !caps.is_empty() { for (idx, s) in caps.split(',').enumerate() { let i = idx + 3; if i > n { break; } if s == "-" { continue; } let (a, b) = frac(s); let mut f = zf(); f[r(i)] = a; f[r(i - 1)] = -b; rootf.push(f); } }
    let lows = get("lows", ""); if !lows.is_empty() { for (idx, s) in lows.split(',').enumerate() { let i = idx + 3; if i > n || s == "-" { continue; } let (a, b) = frac(s); let mut f = zf(); f[r(i)] = -a; f[r(i - 1)] = b; rootf.push(f); } }
    // extra root rows (integer coefficients, scaled 1): "xrow=c0:c1:...:cnv" meaning c0 + sum c_v x_v >= 0
    for a in args { if a.starts_with("xrow=") { let mut f = zf(); for (q, t) in a[5..].split(':').enumerate() { let (x, y) = frac(t); f[q] = x / y; } rootf.push(f); } }
    Cfg { n, d, zp, nv, wins, rootf, icl: get("icl", "0").parse().unwrap(), rmin: get("rmin", "1e-7").parse().unwrap(), tol: get("tol", "1e-9").parse().unwrap(), tlim: get("tlim", "1e12").parse().unwrap(),
        budget: get("nb", "18446744073709551615").parse().unwrap(), stop: get("stop", "0") == "1", wtry: get("wtry", "8").parse().unwrap(), wtry2: get("wtry2", "8").parse().unwrap(), docert: get("cert", "0") == "1", nostream: get("nostream", "0") == "1", args: args[1..].join(" ") }
}

// rebuild the cell of an item (path) from the root; returns None if some cut is dead in f64
fn replay(e: &mut Eng, mut lp: Lp, path: &[Seg]) -> Option<Lp> {
    for s in path {
        let (w, mi) = e.dec_wit(&s.enter); let fs = e.facets(w, 0, &mi);
        for &(c, ev) in &s.cuts { if c >= 256 { let mut f = fs[c as usize - 256]; f[0] -= ev as f64 / SCR; lp = e.cut(&lp, &f)?; } else { lp = e.cut(&lp, &fs[c as usize])?; } }
        if s.fin >= 1000 { let mut f = fneg(&fs[s.fin as usize - 1000]); f[0] += s.fine as f64 / SCR; lp = e.cut(&lp, &f)?; } else if s.fin > 0 { lp = e.cut(&lp, &fneg(&fs[s.fin as usize - 1]))?; }
    }
    Some(lp)
}
fn parse_path(b: &[u8]) -> Vec<Seg> {
    let mut p = 0usize; let n = get_u(b, &mut p) as usize; let mut v = Vec::new();
    for _ in 0..n { let l = get_u(b, &mut p) as usize; let enter = b[p..p + l].to_vec(); p += l; let nc = get_u(b, &mut p) as usize; let mut cuts = Vec::new(); for _ in 0..nc { let c = get_u(b, &mut p) as u16; let ev = if c >= 256 { get_u(b, &mut p) } else { 0 }; cuts.push((c, ev)); } let fin = get_u(b, &mut p) as u16; let fine = if fin >= 1000 { get_u(b, &mut p) } else { 0 }; v.push(Seg { enter, cuts, fin, fine }); }
    v
}

fn write_hdr(cfg: &Cfg, path: &str) {
    let mut s = String::new();
    s += "N6CERT 1\n"; s += &format!("args {}\n", cfg.args); { let id = cfg.args.split(' ').find(|t| t.starts_with("id=")).map(|t| t[3..].to_string()).unwrap_or("adhoc".to_string()); s += &format!("id {}\n", id); }
    s += &format!("mode {}\nn {}\nnv {}\nscale 8\n", if cfg.zp { "unit" } else { "phase" }, cfg.n, cfg.nv);
    for w in &cfg.wins { s += &format!("win {} {} {}\n", w.0, (w.1 * 8.0).round() as i64, (w.2 * 8.0).round() as i64); }
    for f in &cfg.rootf { s += "root"; for i in 0..=cfg.nv { let x = f[i] * SC; assert!((x - x.round()).abs() < 1e-9, "root row not integral at scale 8"); s += &format!(" {}", x.round() as i64); } s += "\n"; }
    for lid in 0..nlists() { let (f, l) = clist(lid); s += &format!("list {} {}", lid, f); for (j, k) in l { s += &format!(" {}:{}", j, k); } s += "\n"; }
    s += &format!("icl {}\n", cfg.icl);
    std::fs::write(path, s).unwrap();
}

fn summary(e: &Eng, secs: f64) -> String {
    format!("n6c {} nodes={} leaves={} pieces={} bad={} unres={} lps={} secs={:.3} nodes_per_s={:.0} maxrows={} maxdepth={} thin={} anomalies={} hist={:?} | ncert={} ncert0={} cert_round={} cert_smallden={} cert_fail={} cert_alive={} cert_none={} cert_c0={} dmax={} unproved={} inexact_rows={} items={} stream_bytes={} stream_hash={:016x} forced={} hardfail={} exact_rung={} empty_rung={} x_true={} x_false={} x_empty={} x_unknown={} residual={} tiny_nodes={}",
        if e.trunc { "TRUNCATED" } else { "COMPLETE" }, e.nodes, e.leaves, e.pieces, e.bad, e.unres, e.lps, secs, e.nodes as f64 / secs.max(1e-9), e.maxrows, e.maxdepth, e.thin, e.anomalies, e.hist,
        e.ncert, e.ncert0, e.cok1, e.cok2, e.cfail, e.calive, e.cnone, e.cc0, e.cdmax, e.unproved, e.inexact, e.nitems, e.sbytes, e.shash, e.forced, e.hardfail, e.cok3, e.cempty, e.xtrue, e.xfalse, e.xempty, e.xunk, e.residual, e.tiny)
}

struct Shared { q: VecDeque<u64>, running: usize, stop: bool }

fn read_done(dir: &str) -> HashSet<u64> {
    let mut s = HashSet::new();
    if let Ok(t) = std::fs::read_to_string(format!("{}/done.log", dir)) { for l in t.lines() { let f: Vec<&str> = l.split(' ').collect(); if f.len() >= 16 && f[0] != "seed" { if let Ok(id) = u64::from_str_radix(f[0], 16) { s.insert(id); } } } }
    s
}

fn process_item(cfg: &Cfg, dir: &str, id: u64, qb: u64, sh: &Arc<Mutex<Shared>>) -> String {
    let t0 = Instant::now();
    let bytes = std::fs::read(format!("{}/items/{:016x}.item", dir, id)).unwrap();
    let path = parse_path(&bytes);
    let mut c2 = cfg.clone(); c2.budget = qb;
    let (mut e, lp) = build(&c2);
    e.qmode = true; e.docert = cfg.docert;
    let tmp = format!("{}/pieces/{:016x}.tmp", dir, id);
    if !cfg.nostream { e.sw = Some(std::io::BufWriter::with_capacity(1 << 20, std::fs::File::create(&tmp).unwrap())); }
    let mut replay_dead = 0u64;
    match replay(&mut e, lp, &path) {
        Some(lp2) => { e.nodes = 0; e.lps = 0; e.path = path.clone(); e.solve2(lp2, 0, &[], 0); }
        None => { replay_dead = 1; e.wr_unres(3); }
    }
    if let Some(w) = e.sw.as_mut() { w.flush().unwrap(); } e.sw = None;
    let (sb, sh_) = (e.sbytes, e.shash);
    if !(e.abort) && !cfg.nostream { std::fs::rename(&tmp, format!("{}/pieces/{:016x}.bin", dir, id)).unwrap(); }
    let split = !e.newitems.is_empty();
    {
        let mut g = sh.lock().unwrap();
        let mut ql = std::fs::OpenOptions::new().append(true).create(true).open(format!("{}/queue.log", dir)).unwrap();
        for (nid, b) in e.newitems.iter() {
            let pth = format!("{}/items/{:016x}.item", dir, nid);
            if !std::path::Path::new(&pth).exists() { std::fs::write(&pth, b).unwrap(); writeln!(ql, "{:016x}", nid).unwrap(); g.q.push_back(*nid); }
        }
        if e.bad > 0 { let mut f = std::fs::OpenOptions::new().append(true).create(true).open(format!("{}/bad.txt", dir)).unwrap(); writeln!(f, "item {:016x} first_bad {:?}", id, e.first_bad).unwrap(); if cfg.stop { g.stop = true; } }
    }
    format!("{:016x} {} {} {} {} {} {} {} {} {} {} {} {} {:016x} {:.1} {}", id, if split { "split" } else { "done" }, e.nodes, e.leaves, e.lps, e.ncert, e.cok1 + e.cok2, e.cfail, e.unproved, e.bad, e.unres + replay_dead + e.anomalies, sb, e.cdmax, sh_, t0.elapsed().as_secs_f64(), e.newitems.len())
}

fn run_queue(cfg: Cfg, dir: String, thr: usize, seedn: u64, qb: u64, wall: f64) {
    let t_start = Instant::now();
    std::fs::create_dir_all(format!("{}/items", dir)).unwrap(); std::fs::create_dir_all(format!("{}/pieces", dir)).unwrap();
    if !std::path::Path::new(&format!("{}/hdr.txt", dir)).exists() { write_hdr(&cfg, &format!("{}/hdr.txt", dir)); }
    let mut dl = std::fs::OpenOptions::new().append(true).create(true).open(format!("{}/done.log", dir)).unwrap();
    if !std::path::Path::new(&format!("{}/seed.done", dir)).exists() {
        let mut c2 = cfg.clone(); c2.budget = seedn;
        let (mut e, lp) = build(&c2); e.qmode = true; e.docert = cfg.docert;
        if !cfg.nostream { e.sw = Some(std::io::BufWriter::with_capacity(1 << 20, std::fs::File::create(format!("{}/seed.bin", dir)).unwrap())); }
        let t0 = Instant::now(); e.solve2(lp, 0, &[], 0);
        if let Some(w) = e.sw.as_mut() { w.flush().unwrap(); } e.sw = None;
        let mut ql = std::fs::OpenOptions::new().append(true).create(true).open(format!("{}/queue.log", dir)).unwrap();
        for (nid, b) in e.newitems.iter() { let pth = format!("{}/items/{:016x}.item", dir, nid); if !std::path::Path::new(&pth).exists() { std::fs::write(&pth, b).unwrap(); writeln!(ql, "{:016x}", nid).unwrap(); } }
        writeln!(dl, "seed {} {} {} {} {} {} {} {} {} {} {} {} {:016x} {:.1} {}", if e.newitems.is_empty() { "done" } else { "split" }, e.nodes, e.leaves, e.lps, e.ncert, e.cok1 + e.cok2, e.cfail, e.unproved, e.bad, e.unres + e.anomalies, e.sbytes, e.cdmax, e.shash, t0.elapsed().as_secs_f64(), e.newitems.len()).unwrap();
        dl.flush().unwrap();
        if e.bad > 0 { let mut f = std::fs::OpenOptions::new().append(true).create(true).open(format!("{}/bad.txt", dir)).unwrap(); writeln!(f, "seed first_bad {:?}", e.first_bad).unwrap(); }
        std::fs::write(format!("{}/seed.done", dir), "1").unwrap();
        println!("seed: {}", summary(&e, t0.elapsed().as_secs_f64()));
    }
    // queue = queue.log order minus done
    let done = read_done(&dir);
    let mut q = VecDeque::new();
    if let Ok(t) = std::fs::read_to_string(format!("{}/queue.log", dir)) { for l in t.lines() { if let Ok(id) = u64::from_str_radix(l.trim(), 16) { if !done.contains(&id) { q.push_back(id); } } } }
    println!("queue: {} open items, {} done", q.len(), done.len()); 
    let sh = Arc::new(Mutex::new(Shared { q, running: 0, stop: false }));
    let dlm = Arc::new(Mutex::new(dl));
    let mut hs = Vec::new();
    for _ in 0..thr {
        let (sh, dlm, cfg, dir, t_start) = (sh.clone(), dlm.clone(), cfg.clone(), dir.clone(), t_start);
        hs.push(std::thread::Builder::new().stack_size(512 << 20).spawn(move || {
            loop {
                if std::path::Path::new(&format!("{}/STOP", dir)).exists() || t_start.elapsed().as_secs_f64() > wall { break; }
                let id = { let mut g = sh.lock().unwrap(); if g.stop { break; } match g.q.pop_front() { Some(id) => { g.running += 1; Some(id) }, None => { if g.running == 0 { break; } None } } };
                match id {
                    None => std::thread::sleep(std::time::Duration::from_millis(200)),
                    Some(id) => {
                        let line = process_item(&cfg, &dir, id, qb, &sh);
                        { let mut d = dlm.lock().unwrap(); writeln!(d, "{}", line).unwrap(); d.flush().unwrap(); }
                        sh.lock().unwrap().running -= 1;
                    }
                }
            }
        }).unwrap());
    }
    for h in hs { h.join().unwrap(); }
    let g = sh.lock().unwrap();
    println!("queue finished: open items left {}, stop flag {}", g.q.len(), g.stop);
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let get = |k: &str, dflt: &str| -> String { let p = format!("{}=", k); for a in &args { if a.starts_with(&p) { return a[p.len()..].to_string(); } } dflt.to_string() };
    let cfg = parse_cfg(&args);
    let rf = get("resfix", ""); if !rf.is_empty() { let ids: Vec<u64> = rf.split(',').filter(|x| !x.is_empty()).map(|x| u64::from_str_radix(x, 16).unwrap()).collect(); resfix(&cfg, &get("dir", ""), &ids); return; }
    SAMP.store(get("samp","0").parse().unwrap(), std::sync::atomic::Ordering::Relaxed);
    CCL.store(get("ccl","0").parse().unwrap(), std::sync::atomic::Ordering::Relaxed); CTRY.store(get("ctry","4").parse().unwrap(), std::sync::atomic::Ordering::Relaxed); CBASE.store(get("cbase","100000").parse().unwrap(), std::sync::atomic::Ordering::Relaxed);
    let gd = get("geom", ""); if !gd.is_empty() { geom(&cfg, &gd); return; }
    let out = get("out", "");
    if !out.is_empty() { run_queue(cfg, out, get("thr", "1").parse().unwrap(), get("seedn", "20000").parse().unwrap(), get("qb", "2000000").parse().unwrap(), get("wall", "1e12").parse().unwrap()); return; }
    let (mut e, lp) = build(&cfg);
    let tree = get("tree", "");
    if !tree.is_empty() { std::fs::create_dir_all(&tree).unwrap(); e.sw = Some(std::io::BufWriter::with_capacity(1 << 20, std::fs::File::create(format!("{}/seed.bin", tree)).unwrap())); write_hdr(&cfg, &format!("{}/hdr.txt", tree)); }
    e.solve2(lp, 0, &[], 0);
    if let Some(w) = e.sw.as_mut() { w.flush().unwrap(); }
    if !tree.is_empty() { let mut dl = std::fs::File::create(format!("{}/done.log", tree)).unwrap(); writeln!(dl, "seed done {} {} {} {} {} {} {} {} {} {} {} {:016x} {:.1} 0", e.nodes, e.leaves, e.lps, e.ncert, e.cok1 + e.cok2, e.cfail, e.unproved, e.bad, e.unres + e.anomalies, e.sbytes, e.cdmax, e.shash, e.start.elapsed().as_secs_f64()).unwrap(); }
    let secs = e.start.elapsed().as_secs_f64();
    println!("{}", summary(&e, secs));
    if let Some(v) = &e.first_bad { println!("first_bad(z,X..,inradius)={:?}", v); }
    if let Some(v) = &e.first_unres { println!("first_unres={:?}", v); }
}
// ---- residual solver (DESIGN_THIN 2.4): re-search every UNRES cell of a closed piece in exact mode and graft the result in place ----
impl Eng {
    fn wit_len(&self, b: &[u8]) -> usize {
        let mut p = 0usize; let kind = b[p]; p += 1;
        if kind == 3 { let lid = get_u(b, &mut p) as usize; let (f, l) = clist(lid); let k = self.n - f - 1; get_u(b, &mut p); get_u(b, &mut p); get_i(b, &mut p); for _ in 0..l.len() * k { get_i(b, &mut p); } }
        else if kind == 2 { let lid = get_u(b, &mut p) as usize; let (f, l) = clist(lid); let k = self.n - f - 1; get_u(b, &mut p); get_u(b, &mut p); for _ in 0..l.len() * k { get_i(b, &mut p); } }
        else { get_u(b, &mut p); let mask = get_u(b, &mut p); get_u(b, &mut p); for i in 2..=self.n { if (mask >> (i - 2)) & 1 == 1 { get_i(b, &mut p); } } }
        p
    }
    fn rows_int(&self) -> Vec<Vec<i128>> { let nv = self.nv; self.rows.iter().map(|r| r.ir[..=nv].iter().map(|&x| x as i128).collect()).collect() }
    fn form_int(&self, g: &Form) -> Option<Vec<i128>> { let mut v = Vec::new(); for i in 0..=self.nv { let x = g[i] * SCR; let r = x.round(); if (x - r).abs() > 1e-9 { return None; } v.push(r as i128); } Some(v) }
    fn shifted(f: &Form, e: u64) -> Form { let mut h = *f; h[0] -= e as f64 / SCR; h }
    /// rows-only replay of an item path (no f64 LP, so thin cells are fine)
    fn rreplay(&mut self, path: &[Seg]) {
        for s in path {
            let (w, mi) = self.dec_wit(&s.enter); let fs = self.facets(w, 0, &mi);
            for &(c, ev) in &s.cuts { if c >= 256 { let h = Eng::shifted(&fs[c as usize - 256], ev); self.push(&h); } else { self.push(&fs[c as usize]); } }
            if s.fin >= 1000 { let h = Eng::shifted(&fs[s.fin as usize - 1000], s.fine); self.push(&fneg(&h)); } else if s.fin > 0 { self.push(&fneg(&fs[s.fin as usize - 1])); }
        }
    }
    /// copy one node (or ITEM / UNRES) of a piece stream, tracking the cell rows; UNRES records are replaced by an exact-mode subtree
    fn rwalk(&mut self, b: &[u8], p: &mut usize, out: &mut Vec<u8>) {
        let tag = b[*p];
        match tag {
            4 => { out.extend_from_slice(&b[*p..*p + 9]); *p += 9; }
            7 => { *p += 1 + 8 * self.nv; self.rgraft += 1; let ok = self.rnode(out, 0); eprintln!("BADCELL rnode -> {}", ok); if ok { self.rfixed += 1; } }
            6 => { *p += 2; self.rgraft += 1; let ok = self.rnode(out, 0); if ok { self.rfixed += 1; } }
            1 => {
                let l = self.wit_len(&b[*p + 1..]); let enter = b[*p + 1..*p + 1 + l].to_vec(); out.extend_from_slice(&b[*p..*p + 1 + l]); *p += 1 + l;
                let (w, mi) = self.dec_wit(&enter); let fs = self.facets(w, 0, &mi);
                let m0 = self.rows.len();
                loop {
                    let t = b[*p];
                    match t {
                        2 => { let idx = b[*p + 1] as usize; out.extend_from_slice(&b[*p..*p + 2]); *p += 2; let m1 = self.rows.len(); self.push(&fneg(&fs[idx])); self.rwalk(b, p, out); self.rows.truncate(m1); self.push(&fs[idx]); }
                        8 | 11 => { let idx = b[*p + 1] as usize; let st = *p; *p += 2; let e = if t == 8 { 1 } else { get_u(b, p) }; out.extend_from_slice(&b[st..*p]);
                            let h = Eng::shifted(&fs[idx], e); let m1 = self.rows.len(); self.push(&fneg(&h)); self.rwalk(b, p, out); self.rows.truncate(m1); self.push(&h); }
                        5 => { let idx = b[*p + 1] as usize; out.extend_from_slice(&b[*p..*p + 2]); *p += 2; self.push(&fs[idx]); }
                        3 => { let flag = b[*p + 1]; out.extend_from_slice(&b[*p..*p + 2]); *p += 2; if flag == 2 { self.rwalk(b, p, out); } self.rows.truncate(m0); return; }
                        _ => panic!("rwalk: unexpected tag {} inside node", t),
                    }
                }
            }
            _ => panic!("rwalk: unexpected tag {}", tag),
        }
    }
    /// exact-mode search of the cell given by self.rows; writes one node; false = gave up (UNRES written)
    fn rnode(&mut self, out: &mut Vec<u8>, depth: u32) -> bool {
        let nv = self.nv;
        if depth > 40 { { self.tiny += 0; RUNRES.fetch_add(1, std::sync::atomic::Ordering::Relaxed); out.extend_from_slice(&[T_UNRES, 4]); } return false; }
        self.rnodes += 1;
        let rv = self.rows_int();
        // exact interior point: maximise t subject to row_i(x) >= w_i t  (w_i = L1 norm of the linear part), t in [0,1]
        let mut r2: Vec<Vec<i128>> = Vec::new();
        for r in &rv { let mut x = vec![0i128; nv + 2]; for k in 0..=nv { x[k] = r[k]; } let w: i128 = (1..=nv).map(|k| r[k].abs()).sum(); x[nv + 1] = -w; r2.push(x); }
        let mut gt = vec![0i128; nv + 2]; gt[nv + 1] = -1;
        let (p, tq): (Vec<num_rational::BigRational>, num_rational::BigRational) = match exact7::argmin(&r2, &gt, nv + 1) {
            Some((phi, x)) => (x[..nv].to_vec(), -phi),
            None => {
                if exact7::is_empty(&rv, nv) { // empty cell: any witness; every fact holds by the emptiness certificate
                    let c = [0.0f64; K]; let cands = self.cands(&c);
                    if let Some(&(_, w, _, mi)) = cands.first() { let mut e = vec![T_ENTER]; self.enc_wit(w, &mi, &mut e); out.extend_from_slice(&e); out.extend_from_slice(&[T_CLOSE, 0]); return true; }
                }
                { self.tiny += 0; RUNRES.fetch_add(1, std::sync::atomic::Ordering::Relaxed); out.extend_from_slice(&[T_UNRES, 4]); } return false; }
        };
        if !num_traits::Signed::is_positive(&tq) { self.rnull += 1; { self.tiny += 0; RUNRES.fetch_add(1, std::sync::atomic::Ordering::Relaxed); out.extend_from_slice(&[T_UNRES, 4]); } return false; } // no interior (null cell): not handled
        let mut c = [0.0f64; K]; for v in 0..nv { c[v] = exact7::qf(&p[v]); } c[nv] = exact7::qf(&tq);
        let cands = self.cands(&c);
        if cands.is_empty() { self.rbad += 1; eprintln!("RESBAD exact point {:?}", p.iter().map(|q| q.to_string()).collect::<Vec<_>>()); { self.tiny += 0; RUNRES.fetch_add(1, std::sync::atomic::Ordering::Relaxed); out.extend_from_slice(&[T_UNRES, 4]); } return false; }
        // choose the witness covering p exactly with the fewest facets not provable on the cell
        let mut best: Option<(usize, Vec<Form>, Vec<usize>)> = None;
        for (ci, &(_, w, k, mi)) in cands.iter().enumerate().take(24) {
            let fs = self.facets(w, k, &mi);
            let mut okp = true; let mut gi = Vec::new();
            for g in &fs { match self.form_int(g) { Some(gv) => { if num_traits::Signed::is_negative(&exact7::eval(&gv, &p, nv)) { okp = false; break; } gi.push(gv); } None => { okp = false; break; } } }
            if !okp { continue; }
            let mut bad = Vec::new();
            for (i, gv) in gi.iter().enumerate() { if gv[1..].iter().all(|&x| x == 0) { continue; } if !matches!(exact7::decide(&rv, gv, nv, &[]), exact7::Fx::True | exact7::Fx::Empty) { bad.push(i); } }
            let better = match &best { None => true, Some(b) => bad.len() < b.2.len() };
            if better { let z = bad.is_empty(); best = Some((ci, fs, bad)); if z { break; } }
        }
        let (ci, fs, bad) = match best { Some(b) => b, None => { self.rnocover += 1; { self.tiny += 0; RUNRES.fetch_add(1, std::sync::atomic::Ordering::Relaxed); out.extend_from_slice(&[T_UNRES, 4]); } return false; } };
        let (_, w, _, mi) = cands[ci];
        let mut e = vec![T_ENTER]; self.enc_wit(w, &mi, &mut e); out.extend_from_slice(&e);
        let m0 = self.rows.len(); let mut ok = true;
        for &i in &bad {
            let g = fs[i]; let gv = self.form_int(&g).unwrap();
            if matches!(exact7::decide(&self.rows_int(), &gv, nv, &[]), exact7::Fx::True | exact7::Fx::Empty) { continue; }
            out.extend_from_slice(&[T_CHILD, i as u8]);
            let m1 = self.rows.len(); self.push(&fneg(&g)); if !self.rnode(out, depth + 1) { ok = false; } self.rows.truncate(m1); self.push(&g);
        }
        out.extend_from_slice(&[T_CLOSE, 0]);
        self.rows.truncate(m0);
        ok
    }
}

/// resfix mode: for every listed closed item (or the seed, id 0), rebuild its cell from the root + path, walk its piece and replace each UNRES
/// by an exact-mode subtree; writes pieces/<id>.bin.res and prints a done.log replacement line (bytes, hash, remaining unres).
fn resfix(cfg: &Cfg, dir: &str, ids: &[u64]) {
    for &id in ids {
        RUNRES.store(0, std::sync::atomic::Ordering::Relaxed); let (mut e, _lp) = build(cfg); e.docert = true;
        let path = if id == 0 { Vec::new() } else { parse_path(&std::fs::read(format!("{}/items/{:016x}.item", dir, id)).unwrap()) };
        e.rreplay(&path);
        let src = if id == 0 { format!("{}/seed.bin", dir) } else { format!("{}/pieces/{:016x}.bin", dir, id) };
        let b = std::fs::read(&src).unwrap(); let mut p = 0usize; let mut out = Vec::new();
        while p < b.len() { e.rwalk(&b, &mut p, &mut out); }
        let rem = RUNRES.swap(0, std::sync::atomic::Ordering::Relaxed); // exact count: UNRES records written by rnode for this item (every original UNRES/BAD is replaced)
        std::fs::write(format!("{}.res", src), &out).unwrap();
        println!("RESFIX {:016x} grafts={} fixed={} exact_nodes={} null={} nocover={} badpts={} bytes {} -> {} hash {:016x} unres={}", id, e.rgraft, e.rfixed, e.rnodes, e.rnull, e.rnocover, e.rbad, b.len(), out.len(), fnv(FNV0, &out), rem);
    }
}

static RUNRES: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
#[allow(dead_code)]
mod ex {
pub const NVMAX: usize = 12;
pub type F = [i128; NVMAX + 1];
pub fn zero() -> F { [0; NVMAX + 1] }
pub fn neg(a: &F) -> F { let mut c = zero(); for i in 0..=NVMAX { c[i] = -a[i]; } c }
pub fn lin_zero(a: &F) -> bool { a[1..].iter().all(|&x| x == 0) }
pub struct Lp { nv: usize, m: usize, t: Vec<Vec<f64>>, pub basis: Vec<usize>, flip: Vec<bool>, phi: f64, x: Vec<f64> }

pub fn solve_lp(rows: &[F], g: &F, nv: usize) -> Option<Lp> {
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
pub fn rows_g0(g: &F) -> f64 { g[0] as f64 }
pub fn check_identity(rows: &[F], g: &F, nv: usize, d: i128, mu: &[i128]) -> bool {
    // e = d*g - sum mu_i row_i ; need e0 + sum_v min(e_v,0) >= 0   (all arithmetic checked)
    let mut e = [0i128; NVMAX + 1];
    for t in 0..=nv { match d.checked_mul(g[t]) { Some(x) => e[t] = x, None => return false } }
    for (i, &m) in mu.iter().enumerate() { if m == 0 { continue; } for t in 0..=nv { let p = match m.checked_mul(rows[i][t]) { Some(x) => x, None => return false }; e[t] = match e[t].checked_sub(p) { Some(x) => x, None => return false }; } }
    let mut lo = e[0]; for v in 0..nv { if e[1 + v] < 0 { lo = match lo.checked_add(e[1 + v]) { Some(x) => x, None => return false }; } }
    lo >= 0
}
pub fn exact_solve(a: &Vec<Vec<i128>>, rhs: &Vec<i128>) -> Option<(Vec<i128>, i128)> {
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

pub fn prove_x(rows: &[F], g: &F, nv: usize) -> bool {
    // trivial: constant facet
    if lin_zero(g) { return g[0] >= 0; }
    // skip box rows (they are implied by the form of the check)
    let lp = match solve_lp(rows, g, nv) { Some(l) => l, None => return false };
    let m = lp.m;
    let mut lam = vec![0.0f64; m];
    let nc = m + 2 * nv; for r in 0..nv { let c = lp.basis[r]; if c < m { lam[c] = lp.t[r][nc].max(0.0); } }
    if lp.phi < -1e-6 * (1.0 + (g[0] as f64).abs()) { return false; }
    // stage a: rounding at 2^44
    let dd: i128 = 1i128 << 44;
    let mu: Vec<i128> = lam.iter().map(|&l| (l * 17592186044416.0).round() as i128).collect();
    if check_identity(rows, g, nv, dd, &mu) { return true; }
    // stage b: small common denominator
    for d in 1..=5040i128 {
        let mut ok = true; let mut mu = vec![0i128; m];
        for i in 0..m { let x = lam[i] * d as f64; let r = x.round(); if (x - r).abs() > 1e-6 * (1.0 + x.abs()) { ok = false; break; } mu[i] = r as i128; }
        if ok && check_identity(rows, g, nv, d, &mu) { return true; }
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
                if check_identity(rows, g, nv, det, &mu) { return true; }
            }
        }
    }
    false
}
pub fn refute(rows: &[F], g: &F, nv: usize) -> Option<String> {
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
pub fn prove_empty(rows: &[F], nv: usize) -> bool {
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
        for dd in [1i128, 1 << 10, 1 << 20] { if check_identity(rows, &g, nv, dd, &mu) { return true; } }
    }
    for den in 1..=5040i128 {
        let mut ok = true; let mut mu = vec![0i128; m];
        for i in 0..m { let x = ray[i] / mx * den as f64; let r = x.round(); if (x - r).abs() > 1e-6 * (1.0 + x.abs()) { ok = false; break; } mu[i] = r as i128; }
        if ok { for dd in [1i128, 1 << 10] { if check_identity(rows, &g, nv, dd, &mu) { return true; } } }
    }
    false
}
}
// ---- FABLE_SHRINK diagnostic: geometry of every item cell of a statement directory (read-only on DIR) ----
fn geom(cfg: &Cfg, dir: &str) {
    let mut names: Vec<String> = std::fs::read_dir(format!("{}/items", dir)).unwrap().filter_map(|e| e.ok()).map(|e| e.file_name().to_string_lossy().to_string()).filter(|s| s.ends_with(".item")).collect();
    names.sort();
    for nm in names {
        let bytes = match std::fs::read(format!("{}/items/{}", dir, nm)) { Ok(b) => b, Err(_) => continue };
        let path = parse_path(&bytes);
        let (mut e, lp) = build(cfg);
        let ncut: usize = path.iter().map(|s| s.cuts.len() + if s.fin > 0 { 1 } else { 0 }).sum();
        let nicw = path.iter().filter(|s| s.enter[0] == 2).count();
        let lp2 = match replay(&mut e, lp, &path) { Some(q) => q, None => { println!("G {} dead", &nm[..16]); continue; } };
        let c = lp2.y; let nv = e.nv;
        let mut s = format!("G {} seg={} cut={} icw={} r={:.3e} z=", &nm[..16], path.len(), ncut, nicw, c[nv]);
        { let pt = e.point(&c); for v in 0..nv { s += &format!("{:.6},", pt[v]); } }
        s += " box=";
        for v in 0..nv {
            // bisection for min and max of x_v on the cell
            let (mut lo, mut hi) = (c[v], 1.0f64);
            for _ in 0..34 { let m = 0.5 * (lo + hi); let mut f = zf(); f[1 + v] = 1.0; f[0] = -m; if e.radius_with(&lp2, &f).is_some() { lo = m; } else { hi = m; } }
            let mx = lo;
            let (mut lo, mut hi) = (0.0f64, c[v]);
            for _ in 0..34 { let m = 0.5 * (lo + hi); let mut f = zf(); f[1 + v] = -1.0; f[0] = m; if e.radius_with(&lp2, &f).is_some() { hi = m; } else { lo = m; } }
            s += &format!("{:.6e}:{:.6e},", hi, mx);
        }
        println!("{}", s);
    }
}
