// ---- n6gen (seat N6L-C, 2026-12-11): Lean data generator for lean-mathlib/LRSpectrumFull/RiffordN6C/Ck.lean ----
// Untrusted producer: its output is plain data that the kernel checks with Ck.chkSlice.
// usage: n6gen DIR gen=OUTDIR [slice=B] [items=seed|all|hex,hex,...] [maxleaves=N]
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

thread_local! {
    pub static ECERT: RefCell<Option<(i128, Vec<i128>)>> = RefCell::new(None);
    pub static XCERT: RefCell<Option<(BigInt, Vec<BigInt>, bool)>> = RefCell::new(None);
}
pub fn set_ecert(d: i128, mu: &[i128]) { ECERT.with(|c| *c.borrow_mut() = Some((d, mu.to_vec()))); }
pub fn set_xcert(d: BigInt, mu: Vec<BigInt>, empty: bool) { XCERT.with(|c| *c.borrow_mut() = Some((d, mu, empty))); }

#[derive(Default)]
pub struct Wr { pub b: Vec<u8>, pub toks: u64 }
impl Wr {
    pub fn u(&mut self, mut x: u64) { self.toks += 1; loop { let c = (x & 127) as u8; x >>= 7; if x == 0 { self.b.push(c); return; } self.b.push(c | 128); } }
    pub fn big(&mut self, x: &BigInt) { assert!(!x.is_negative()); self.toks += 1; let mut v = x.clone(); let m = BigInt::from(128);
        loop { let c: u8 = (&v % &m).try_into().unwrap(); v = &v / &m; if v.is_zero() { self.b.push(c); return; } self.b.push(c | 128); } }
    pub fn ui(&mut self, x: i128) { assert!(x >= 0); if x < (1i128 << 63) { self.u(x as u64); } else { self.big(&BigInt::from(x)); } }
    pub fn z(&mut self, x: i128) { let u: u128 = if x >= 0 { (x as u128) << 1 } else { (((-x - 1) as u128) << 1) | 1 }; assert!(u < (1u128 << 64)); self.u(u as u64); }
}

/// the certified list table, identical to Ck.table
fn lean_table() -> Vec<(usize, Vec<(i64, i64)>)> {
    let s = "4 1:0 2:0;4 1:0 3:0;4 2:0 3:0;4 1:0 2:0 3:0;5 1:0 2:0 3:0 5:0;5 1:0 2:0 4:0 5:0;5 2:0 3:0 4:0 5:0;5 1:0 2:0 3:0 4:0 5:0;5 1:-1 2:-1 3:-1 5:-1;5 1:-1 2:-1 4:-1 5:-1;5 2:-1 3:-1 4:-1 5:-1;4 1:-1 2:-1;4 1:-1 3:-1;4 2:-1 3:-1;4 1:-1 2:-1 3:-1;4 1:0 1:1;4 1:0 1:2;4 1:0 1:3;4 1:0 1:4;4 1:0 1:6;4 1:0 2:-5;4 1:0 2:-4;4 1:0 2:-3;4 1:0 2:-2;4 1:0 2:-1;4 1:0 2:1;4 1:0 2:2;4 1:0 2:3;4 1:0 2:4;4 1:0 2:5;4 1:0 2:6;4 1:0 3:-5;4 1:0 3:-4;4 1:0 3:-3;4 1:0 3:-2;4 1:0 3:-1;4 1:0 3:1;4 1:0 3:2;4 1:0 3:3;4 1:0 3:4;4 1:0 3:5;4 2:0 3:-2;4 2:0 3:-1;4 2:0 3:1;4 2:0 2:1;4 2:0 2:2;4 2:0 2:3;4 3:0 3:1;4 3:0 3:2;4 3:0 3:3";
    s.split(';').map(|l| { let p: Vec<&str> = l.split(' ').collect(); (p[0].parse().unwrap(), p[1..].iter().map(|e| { let mut q = e.split(':'); (q.next().unwrap().parse().unwrap(), q.next().unwrap().parse().unwrap()) }).collect()) }).collect()
}

fn subf(a: &F, b: &F) -> F { let mut c = zero(); for t in 0..=NVMAX { c[t] = a[t] - b[t]; } c }
fn unitf(p: usize, c: i128) -> F { let mut a = zero(); a[p] = c; a }

pub struct Gen { st: St, nv: usize, lmap: Vec<usize>, budget: u64, pub gidx: HashMap<u64, usize>, pub gcells: Vec<Vec<F>>, pub queue: Vec<(u64, Vec<F>)>,
    pub cutset: HashMap<usize, usize>, slices: Vec<Wr>, acc: Vec<u64>, sfacts: Vec<u64>, umap: HashMap<usize, usize>, ulist: Vec<usize>, cells: Vec<Vec<F>>, sizes: Vec<u64>, sctr: usize,
    pub facts: u64, pub leaves: u64, pub terms: u64, pub bigcerts: u64, pub ecerts: u64, pub lps: u64 }

impl Gen {
    fn lean_idx(rows: &[F], i: usize) -> u64 { (rows.len() - 1 - i) as u64 }
    /// index of Rust row i in the leaf's local row table
    fn uidx(&mut self, i: usize) -> u64 { if let Some(&u) = self.umap.get(&i) { return u as u64; } let u = self.ulist.len(); self.umap.insert(i, u); self.ulist.push(i); u as u64 }
    /// one certificate of g >= 0 on rows (Ck.fact): tag d n (i mu)^n
    fn cert(&mut self, rows: &[F], g: &F, w: &mut Wr) -> Result<(), String> {
        self.facts += 1;
        if lin_zero(g) { if g[0] >= 0 { w.u(0); w.u(1); w.u(0); return Ok(()); } return Err("negative constant fact".into()); }
        LAST.with(|l| *l.borrow_mut() = None); ECERT.with(|c| *c.borrow_mut() = None); XCERT.with(|c| *c.borrow_mut() = None);
        let mut st = Stats::default(); prove(rows, g, self.nv, &mut st)?;
        if let Some((d, mu)) = LAST.with(|l| l.borrow().clone()) {
            let ts: Vec<(usize, i128)> = mu.iter().enumerate().filter(|x| *x.1 != 0).map(|(i, &m)| (i, m)).collect();
            w.u(0); w.ui(d); w.u(ts.len() as u64); for (i, m) in &ts { assert!(*m > 0); let u = self.uidx(*i); w.u(u); w.ui(*m); } self.terms += ts.len() as u64; return Ok(()); }
        if let Some((d, mu)) = ECERT.with(|c| c.borrow().clone()) {
            self.ecerts += 1; let ts: Vec<(usize, i128)> = mu.iter().enumerate().filter(|x| *x.1 != 0).map(|(i, &m)| (i, m)).collect();
            w.u(1); w.ui(d); w.u(ts.len() as u64); for (i, m) in &ts { assert!(*m > 0); let u = self.uidx(*i); w.u(u); w.ui(*m); } return Ok(()); }
        if let Some((d, mu, empty)) = XCERT.with(|c| c.borrow().clone()) {
            self.bigcerts += 1; let ts: Vec<(usize, BigInt)> = mu.iter().enumerate().filter(|x| !x.1.is_zero()).map(|(i, m)| (i, m.clone())).collect();
            w.u(if empty { 1 } else { 0 }); if empty { w.u(1); } else { w.big(&d); } w.u(ts.len() as u64); for (i, m) in &ts { let u = self.uidx(*i); w.u(u); w.big(m); } return Ok(()); }
        Err("prove succeeded without a certificate".into())
    }
    fn ge0(&mut self, rows: &[F], g: &F) -> bool { self.lps += 1; ge0(rows, g, self.nv) }
    /// Ck.block: flags then dominance certificates; returns kept indices
    fn block(&mut self, rows: &[F], ends: &[F], maxi: bool, w: &mut Wr) -> Result<Vec<usize>, String> {
        let n = ends.len(); let mut d = vec![vec![false; n]; n];
        for i in 0..n { for j in 0..n { if i != j { let g = if maxi { subf(&ends[i], &ends[j]) } else { subf(&ends[j], &ends[i]) }; d[i][j] = self.ge0(rows, &g); } } }
        let mut inm = vec![false; n];
        for i in 0..n { inm[i] = !(0..n).any(|j| j != i && d[j][i] && (!d[i][j] || j < i)); }
        let mut dom = vec![usize::MAX; n];
        for i in 0..n { if inm[i] { continue; } match (0..n).find(|&m| inm[m] && d[m][i]) { Some(m) => dom[i] = m, None => inm[i] = true } }
        for i in 0..n { w.u(if inm[i] { 0 } else { dom[i] as u64 + 1 }); }
        for i in 0..n { if inm[i] { continue; } let m = dom[i]; let g = if maxi { subf(&ends[m], &ends[i]) } else { subf(&ends[i], &ends[m]) }; self.cert(rows, &g, w)?; }
        Ok((0..n).filter(|&i| inm[i]).collect())
    }
    fn runf(&self, j: i128, i: usize, c: i128) -> F { let mut f = zero(); f[i - 1] = c; if !self.st.unit { f[self.st.n - 1 + i - 1] = -8 * j; } f }
    fn leaf(&mut self, wb: &[u8], rows: &[F], w: &mut Wr) -> Result<(), String> {
        self.leaves += 1; self.umap.clear(); self.ulist.clear();
        let mut body = Wr::default(); self.leaf_body(wb, rows, &mut body)?;
        w.u(1); w.u(self.ulist.len() as u64); for &i in &self.ulist.clone() { w.u(Self::lean_idx(rows, i)); }
        w.b.extend(&body.b); w.toks += body.toks; Ok(())
    }
    fn leaf_body(&mut self, wb: &[u8], rows: &[F], w: &mut Wr) -> Result<(), String> {
        let mut rd = Rd { b: wb, p: 0 }; let kind = rd.u8()?; let n = self.st.n;
        w.u(kind as u64);
        if kind == 0 {
            let bid = rd.u()?; let mask = rd.u()?; let wi = rd.u()? as usize; let k = mask.count_ones() as usize;
            let ms: Vec<i128> = (0..k).map(|_| rd.i().map(|x| x as i128)).collect::<Result<_, _>>()?;
            w.u(bid); w.u(k as u64); w.u(wi as u64); for &m in &ms { w.z(m); }
            let (j, a8, b8) = self.st.wins[wi]; let j = j as i128;
            let g: Vec<usize> = (k + 2..=n).collect();
            let (jf, vals): (F, Vec<F>) = if bid == 0 {
                // cascF: L(g::gs) = 2 L(gs) + 2 rho_g, vals head first: 6 rho_g - L(gs)
                let mut l = zero(); let mut vs: Vec<F> = Vec::new();
                for &gg in g.iter().rev() { vs.push(subf(&unitf(gg - 1, 6), &l)); let mut nl = zero(); for t in 0..=NVMAX { nl[t] = 2 * l[t]; } nl[gg - 1] += 2; l = nl; }
                vs.reverse(); (l, vs)
            } else {
                let mut jf = zero(); let mut ds = Vec::new(); let mut b = bid;
                for &gg in &g { let d = (b % 4) as i128; b /= 4; ds.push((gg, d)); jf[gg - 1] += 2 * d; }
                (jf, ds.iter().map(|&(gg, d)| subf(&unitf(gg - 1, 8 * d), &jf)).collect())
            };
            let mut lows = vec![unitf(0, a8)]; let mut ups = vec![unitf(0, b8)];
            for (t, &m) in ms.iter().enumerate() { lows.push(self.runf(j, t + 2, 8 * m + 1)); ups.push(self.runf(j, t + 2, 8 * m + 7)); }
            let kl = self.block(rows, &lows, true, w)?; let ku = self.block(rows, &ups, false, w)?;
            for v in &vals { self.cert(rows, v, w)?; }
            for &a in &kl { for &b in &ku { let f = subf(&subf(&ups[b], &lows[a]), &jf); self.cert(rows, &f, w)?; } }
            Ok(())
        } else if kind == 2 || kind == 3 {
            let lid = rd.u()? as usize; let _mask = rd.u()?; let pw = rd.u()?; let nn: i128 = if kind == 3 { rd.i()? as i128 } else { 0 };
            let (f, ent) = self.st.lists[lid].clone(); let k = n - 1 - f; let c = k + 2;
            w.u(self.lmap[lid] as u64); if kind == 3 { w.z(nn); }
            let mut ksets: Vec<(i128, Vec<F>, Vec<F>)> = Vec::new();
            for (e, &(je, kap)) in ent.iter().enumerate() {
                let wi = ((pw >> (6 * e)) & 63) as usize; let (_jw, a8, b8) = self.st.wins[wi]; let je = je as i128; let kap = kap as i128;
                let ms: Vec<i128> = (0..k).map(|_| rd.i().map(|x| x as i128)).collect::<Result<_, _>>()?;
                w.u(wi as u64); for &m in &ms { w.z(m); }
                if kind == 2 {
                    let sl = unitf(c - 1, 8 * kap + 1); let su = unitf(c - 1, 8 * kap + 7);
                    let mut los = vec![subf(&unitf(0, a8), &sl)]; let mut ups = vec![subf(&unitf(0, b8), &su)];
                    for (t, &m) in ms.iter().enumerate() { los.push(subf(&self.runf(je, t + 2, 8 * m + 1), &sl)); ups.push(subf(&self.runf(je, t + 2, 8 * m + 7), &su)); }
                    let kl = self.block(rows, &los, true, w)?; let ku = self.block(rows, &ups, false, w)?;
                    ksets.push((je, kl.iter().map(|&i| los[i]).collect(), ku.iter().map(|&i| ups[i]).collect()));
                } else {
                    let me = je * nn + kap; let lo = self.runf(je, c, 8 * me + 1); let hi = self.runf(je, c, 8 * me + 7);
                    for (t, &m) in ms.iter().enumerate() { let f1 = subf(&lo, &self.runf(je, t + 2, 8 * m + 1)); self.cert(rows, &f1, w)?; let f2 = subf(&self.runf(je, t + 2, 8 * m + 7), &hi); self.cert(rows, &f2, w)?; }
                    let f1 = subf(&lo, &unitf(0, a8)); self.cert(rows, &f1, w)?; let f2 = subf(&unitf(0, b8), &hi); self.cert(rows, &f2, w)?;
                }
            }
            if kind == 2 {
                let lows: Vec<(i128, F)> = ksets.iter().flat_map(|(j, l, _)| l.iter().map(move |f| (*j, *f))).collect();
                let ups: Vec<(i128, F)> = ksets.iter().flat_map(|(j, _, u)| u.iter().map(move |f| (*j, *f))).collect();
                for (ju, up) in &ups { for (jl, lo) in &lows { let mut f = zero(); for t in 0..=NVMAX { f[t] = jl * up[t] - ju * lo[t]; } f[c - 1] -= 8 * ju * jl; self.cert(rows, &f, w)?; } }
            }
            Ok(())
        } else { Err("leaf kind".into()) }
    }
    /// leaves of the node at rd (preorder list of node sizes, ITEM = 0)
    fn size(&mut self, rd: &mut Rd) -> Result<u64, String> {
        let tag = rd.u8()?;
        match tag {
            4 => { for _ in 0..8 { rd.u8()?; } Ok(0) }
            1 => { let me = self.sizes.len(); self.sizes.push(0); let _ = facets(&self.st, rd, &|_, _| true)?; let mut s = 0u64;
                loop { let t2 = rd.u8()?; match t2 {
                    2 | 8 | 11 => { rd.u8()?; if t2 == 11 { rd_uleb(rd)?; } s += self.size(rd)?; }
                    5 => { return Err("DEAD record not supported by the Lean checker".into()); }
                    3 => { let fl = rd.u8()?; if fl == 0 { s += 1; } else if fl == 2 { s += self.size(rd)?; } else { return Err("CLOSE 1 not supported".into()); } break; }
                    _ => return Err("size: tag".into()) } }
                self.sizes[me] = s; Ok(s) }
            _ => Err("size: tag0".into()) }
    }
    fn new_slice(&mut self, rows: &[F]) -> usize { let k = self.slices.len(); self.slices.push(Wr::default()); self.acc.push(0); self.sfacts.push(0); let mut r = rows.to_vec(); r.reverse(); self.cells.push(r); k }
    fn cut(&self, cur: usize, s: u64) -> bool { s > 0 && self.acc[cur] + s > self.budget && (s * 8 >= self.budget || self.acc[cur] >= 2 * self.budget) }
    fn emit_tok(&mut self, cur: usize, f: impl FnOnce(&mut Wr)) { f(&mut self.slices[cur]); }
    /// emit the node at rd into slice cur (may switch slices for subtrees)
    fn node(&mut self, rd: &mut Rd, rows: &mut Vec<F>, cur0: usize) -> Result<(), String> {
        let mut cur = cur0;
        let tag = rd.u8()?;
        match tag {
            4 => { let mut id = 0u64; for i in 0..8 { id |= (rd.u8()? as u64) << (8 * i); } let g = *self.gidx.get(&id).ok_or("unknown item")?; self.emit_tok(cur, |w| { w.u(4); w.u(g as u64); }); Ok(()) }
            1 => {
                let me = self.sctr; self.sctr += 1; let mut rest = self.sizes[me];
                let wstart = rd.p; let fs = facets(&self.st, rd, &|_, _| true)?; let wb = rd.b[wstart..rd.p].to_vec();
                let base = rows.len();
                loop { let t2 = rd.u8()?; match t2 {
                    2 | 8 | 11 => { let idx = rd.u8()? as usize; let h: F = if t2 == 2 { fs[idx] } else { let e: i128 = if t2 == 8 { 1 } else { rd_uleb(rd)? as i128 }; let mut h = zero(); for t in 0..=NVMAX { h[t] = 65536 * fs[idx][t]; } h[0] -= e; h };
                        let nv = self.nv; self.emit_tok(cur, |w| { w.u(0); for t in 0..=nv { w.z(h[t]); } });
                        // child subtree: size = size of the next node in preorder (or 0 for an ITEM)
                        let cs = if rd.b[rd.p] == 1 { self.sizes[self.sctr] } else { 0 };
                        rows.push(neg(&h));
                        if let Some(&gk) = self.cutset.get(&rd.p) { self.emit_tok(cur, |w| { w.u(4); w.u(gk as u64); }); self.skip(rd)?; }
                        else if self.cut(cur, cs) { let k = self.new_slice(rows); self.emit_tok(cur, |w| { w.u(3); w.u(k as u64); }); self.node(rd, rows, k)?; }
                        else { self.node(rd, rows, cur)?; }
                        rows.pop(); rows.push(h); rest -= cs;
                        if self.cut(cur, rest) { let k = self.new_slice(rows); self.emit_tok(cur, |w| { w.u(3); w.u(k as u64); }); cur = k; } }
                    3 => { let fl = rd.u8()?;
                        if fl == 0 { let mut w = std::mem::take(&mut self.slices[cur]); let f0 = self.facts; let r = self.leaf(&wb, rows, &mut w); self.slices[cur] = w; r?; self.acc[cur] += 1; self.sfacts[cur] += self.facts - f0; }
                        else if let Some(&gk) = self.cutset.get(&rd.p) { self.emit_tok(cur, |w| { w.u(4); w.u(gk as u64); }); self.skip(rd)?; }
                        else { self.node(rd, rows, cur)?; }
                        rows.truncate(base); return Ok(()); }
                    _ => return Err("node: tag".into()) } }
            }
            _ => Err("node: tag0".into()) }
    }
    /// discovery walk (no certificates): register every ITEM with its cell
    fn disc(&mut self, rd: &mut Rd, rows: &mut Vec<F>) -> Result<(), String> {
        let tag = rd.u8()?;
        match tag {
            4 => { let mut id = 0u64; for i in 0..8 { id |= (rd.u8()? as u64) << (8 * i); } if !self.gidx.contains_key(&id) { let g = self.gcells.len(); self.gidx.insert(id, g); let mut r = rows.clone(); r.reverse(); self.gcells.push(r); self.queue.push((id, rows.clone())); } Ok(()) }
            1 => { let fs = facets(&self.st, rd, &|_, _| true)?; let base = rows.len();
                loop { let t2 = rd.u8()?; match t2 {
                    2 | 8 | 11 => { let idx = rd.u8()? as usize; let h: F = if t2 == 2 { fs[idx] } else { let e: i128 = if t2 == 8 { 1 } else { rd_uleb(rd)? as i128 }; let mut h = zero(); for t in 0..=NVMAX { h[t] = 65536 * fs[idx][t]; } h[0] -= e; h };
                        rows.push(neg(&h)); self.disc(rd, rows)?; rows.pop(); rows.push(h); }
                    3 => { let fl = rd.u8()?; if fl == 2 { self.disc(rd, rows)?; } rows.truncate(base); return Ok(()); }
                    _ => return Err("disc: tag".into()) } } }
            _ => Err("disc: tag0".into()) }
    }
    fn write_cells(w: &mut Wr, cells: &[Vec<F>], nv: usize) { w.u(cells.len() as u64); for c in cells { w.u(c.len() as u64); for r in c { for t in 0..=nv { w.z(r[t]); } } } }
    /// one bundle: root rows -> file
    fn bundle(&mut self, buf: &[u8], root: &[F], path: &str) -> Result<(), String> {
        self.sizes.clear(); self.sctr = 0; let mut r0 = Rd { b: buf, p: 0 }; self.size(&mut r0)?;
        self.slices.clear(); self.acc.clear(); self.sfacts.clear(); self.cells.clear();
        let mut rows = root.to_vec(); let k0 = self.new_slice(&rows);
        let mut rd = Rd { b: buf, p: 0 }; self.node(&mut rd, &mut rows, k0)?;
        if rd.p != buf.len() { return Err("trailing bytes".into()); }
        let mut w = Wr::default(); w.u(0x4e36); w.u(self.nv as u64); Self::write_cells(&mut w, &self.cells, self.nv);
        w.u(self.slices.len() as u64); for s in &self.slices { w.u(s.b.len() as u64); w.u(s.toks); w.b.extend(&s.b); }
        std::fs::write(path, &w.b).map_err(|e| e.to_string())?;
        let mut t = String::new(); for (k, s) in self.slices.iter().enumerate() { t.push_str(&format!("{} {} {} {} {}\n", k, self.acc[k], self.sfacts[k], s.toks, self.cells[k].len())); } std::fs::write(format!("{}.txt", path), t).map_err(|e| e.to_string())?;
        let toks: u64 = self.slices.iter().map(|s| s.toks).sum();
        let mx = self.acc.iter().max().copied().unwrap_or(0);
        println!("BUNDLE {} slices={} leaves={} max_slice_leaves={} tokens={} bytes={}", path, self.slices.len(), self.acc.iter().sum::<u64>(), mx, toks, w.b.len());
        Ok(())
    }
}

fn gen_main(args: &[String]) {
    let dir = args[1].clone(); let out = args[2][4..].to_string();
    let get = |k: &str| -> Option<String> { let p = format!("{}=", k); args.iter().find(|a| a.starts_with(&p)).map(|a| a[p.len()..].to_string()) };
    let budget: u64 = get("slice").map(|x| x.parse().unwrap()).unwrap_or(30);
    let st = parse_hdr(&format!("{}/hdr.txt", dir)).unwrap();
    // the statement must match the checker's own table
    let sp = spec(&st.id).expect("statement not in the table");
    { let mut a: Vec<_> = sp.root.iter().map(|r| r.to_vec()).collect(); let mut b: Vec<_> = st.root.iter().map(|r| r.to_vec()).collect(); a.sort(); b.sort();
      assert!(sp.n == st.n && sp.unit == st.unit && sp.wins == st.wins && a == b, "header differs from spec"); }
    let tab = lean_table();
    let lmap: Vec<usize> = st.lists.iter().map(|l| tab.iter().position(|t| *t == *l).unwrap_or(usize::MAX)).collect();
    let nv = st.nv; init_tls(nv);
    let mut g = Gen { st: st.clone(), nv, lmap, budget, cutset: HashMap::new(), gidx: HashMap::new(), gcells: vec![], queue: vec![], slices: vec![], acc: vec![], cells: vec![], sizes: vec![], sctr: 0, sfacts: vec![], umap: HashMap::new(), ulist: vec![], facts: 0, leaves: 0, terms: 0, bigcerts: 0, ecerts: 0, lps: 0 };
    std::fs::create_dir_all(&out).unwrap();
    // discovery
    let seed = std::fs::read(format!("{}/seed.bin", dir)).unwrap();
    { let mut rows = st.root.clone(); let mut rd = Rd { b: &seed, p: 0 }; g.disc(&mut rd, &mut rows).unwrap(); }
    let mut qi = 0; while qi < g.queue.len() { let (id, mut rows) = g.queue[qi].clone(); qi += 1; let buf = std::fs::read(format!("{}/pieces/{:016x}.bin", dir, id)).unwrap(); let mut rd = Rd { b: &buf, p: 0 }; g.disc(&mut rd, &mut rows).unwrap(); }
    { let mut w = Wr::default(); w.u(0x4e36); w.u(nv as u64); Gen::write_cells(&mut w, &g.gcells, nv); std::fs::write(format!("{}/gcells.bin", out), &w.b).unwrap();
      let mut lst = String::new(); for (i, (id, _)) in g.queue.iter().enumerate() { let sz = std::fs::metadata(format!("{}/pieces/{:016x}.bin", dir, id)).map(|m| m.len()).unwrap_or(0); lst.push_str(&format!("{} {:016x} {}\n", i, id, sz)); }
      std::fs::write(format!("{}/items.txt", out), lst).unwrap(); println!("GCELLS {} items", g.gcells.len()); }
    let which = get("items").unwrap_or("seed".into());
    let mut todo: Vec<(String, Vec<u8>, Vec<F>)> = Vec::new();
    for w in which.split(',') {
        if w == "seed" { todo.push(("seed".into(), seed.clone(), st.root.clone())); }
        else if w == "all" { for (id, rows) in g.queue.clone() { todo.push((format!("{:016x}", id), std::fs::read(format!("{}/pieces/{:016x}.bin", dir, id)).unwrap(), rows)); } }
        else if let Some(ix) = w.strip_prefix("#") { let i: usize = ix.parse().unwrap(); let (id, rows) = g.queue[i].clone(); todo.push((format!("{:016x}", id), std::fs::read(format!("{}/pieces/{:016x}.bin", dir, id)).unwrap(), rows)); }
        else { let id = u64::from_str_radix(w, 16).unwrap(); let rows = g.queue.iter().find(|x| x.0 == id).expect("item").1.clone(); todo.push((w.into(), std::fs::read(format!("{}/pieces/{:016x}.bin", dir, id)).unwrap(), rows)); }
    }
    for (name, buf, root) in todo {
        let t0 = std::time::Instant::now(); let f0 = g.facts;
        if let Err(e) = g.bundle(&buf, &root, &format!("{}/{}.bin", out, name)) { println!("ERROR {}: {}", name, e); std::process::exit(1); }
        println!("DONE {} facts={} secs={:.1}", name, g.facts - f0, t0.elapsed().as_secs_f64());
    }
    println!("TOTAL leaves={} facts={} terms={} bigcerts={} emptycerts={} lps={}", g.leaves, g.facts, g.terms, g.bigcerts, g.ecerts, g.lps);
}
