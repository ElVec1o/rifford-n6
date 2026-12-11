// ---- additions of the n6_lean seat (dump + histogram); the checker logic is unchanged ----
use std::cell::RefCell;
pub struct Dump { pub toks: Vec<String>, pub nfacts: u64, pub nterms: u64, pub nbox: u64, pub skipped: u64, pub maxmu: i128, pub maxrows: usize, pub nodes: u64, pub termhist: [u64; 40], pub nconst: u64, pub s0: Option<(usize, String, String)>, pub nv: usize }
pub struct Hist { pub by: std::collections::BTreeMap<(u8, usize, usize), [u64; 8]>, pub av: HashMap<F, u32>, pub rv: HashMap<F, u32>, pub masks: Vec<[u64; 4]>, pub ctr: usize, pub maxrows: usize, pub sumrows: u64, pub nodes: u64, pub ws: std::collections::HashSet<u64>, pub rowhist: [u64; 12] }
thread_local! {
    pub static LAST: RefCell<Option<(i128, Vec<i128>)>> = RefCell::new(None);
    pub static LASTW: RefCell<(u8, usize, usize)> = RefCell::new((0, 0, 0));
    pub static DUMP: RefCell<Option<Dump>> = RefCell::new(None);
    pub static HIST: RefCell<Option<Hist>> = RefCell::new(None);
}
pub fn set_last(d: i128, mu: &[i128]) { LAST.with(|l| *l.borrow_mut() = Some((d, mu.to_vec()))); }
pub fn hexfields(v: &[u128]) -> String { // field t at bits 128 t
    let mut s = String::new(); for t in (0..v.len()).rev() { s.push_str(&format!("{:032x}", v[t])); }
    let s = s.trim_start_matches('0').to_string(); if s.is_empty() { "0".into() } else { s } }
pub fn pack(f: &F, nv: usize) -> (String, String) {
    let p: Vec<u128> = (0..=nv).map(|t| if f[t] > 0 { f[t] as u128 } else { 0 }).collect();
    let q: Vec<u128> = (0..=nv).map(|t| if f[t] < 0 { (-f[t]) as u128 } else { 0 }).collect();
    (hexfields(&p), hexfields(&q)) }
pub fn pack_stack(rows: &[F], nv: usize) -> (usize, String, String) {
    let mut p: Vec<u128> = Vec::new(); let mut q: Vec<u128> = Vec::new();
    for r in rows { for t in 0..=nv { p.push(if r[t] > 0 { r[t] as u128 } else { 0 }); q.push(if r[t] < 0 { (-r[t]) as u128 } else { 0 }); } }
    (rows.len(), hexfields(&p), hexfields(&q)) }
// one fact: returns the three tokens (gp, gq, cert) or None (no multipliers at hand)
pub fn fact_tokens(rows: &[F], g: &F, nv: usize, dm: &mut Dump) -> Option<[String; 3]> {
    let (d, mu) = if lin_zero(g) { dm.nconst += 1; (1i128, vec![]) } else { match LAST.with(|l| l.borrow().clone()) { Some(x) => x, None => { dm.skipped += 1; return None; } } };
    let d8 = d.checked_mul(8)?; let mut e = [0i128; NVMAX + 1];
    for t in 0..=nv { e[t] = d8.checked_mul(g[t])?; }
    let mut terms: Vec<(usize, i128)> = Vec::new();
    for (i, &m) in mu.iter().enumerate() { if m == 0 { continue; } let m8 = m.checked_mul(8)?; terms.push((i, m8)); for t in 0..=nv { e[t] = e[t].checked_sub(m8.checked_mul(rows[i][t])?)?; } }
    let nmain = terms.len();
    for v in 0..nv { let ev = e[1 + v]; if ev == 0 { continue; }
        let want_hi = ev < 0;
        let idx = rows.iter().position(|r| { (0..=nv).all(|t| { let c = if t == 1 + v { if want_hi { -8 } else { 8 } } else if t == 0 { if want_hi { 8 } else { 0 } } else { 0 }; r[t] == c }) })?;
        let m = ev.abs() / 8; if m * 8 != ev.abs() { return None; }
        terms.push((idx, m)); for t in 0..=nv { e[t] -= m * rows[idx][t]; } }
    for v in 0..nv { if e[1 + v] != 0 { return None; } }
    if e[0] < 0 { return None; }
    // cert number: low 128 bits d8, then 128-bit terms (idx 16 bits, mu 112 bits)
    let mut fl: Vec<u128> = vec![d8 as u128];
    for &(i, m) in &terms { if m <= 0 || m >= (1i128 << 100) || i >= 65536 { return None; } if m > dm.maxmu { dm.maxmu = m; } fl.push((i as u128) | ((m as u128) << 16)); }
    dm.nfacts += 1; dm.nterms += terms.len() as u64; dm.nbox += (terms.len() - nmain) as u64; dm.termhist[terms.len().min(39)] += 1; if rows.len() > dm.maxrows { dm.maxrows = rows.len(); }
    let (gp, gq) = pack(g, nv);
    Some([gp, gq, hexfields(&fl)]) }
pub fn write_lean(dm: &Dump, path: &str, name: &str, chunk: usize) {
    let nv = dm.nv; let blk = 128 * (nv + 1);
    let mut o = String::new();
    o.push_str("namespace N6B\nnamespace "); o.push_str(name); o.push_str("\n");
    o.push_str(&format!("def P : Par := ⟨{}, 0x1{}, 0x1{}⟩\n", blk, "0".repeat(blk / 4), "0".repeat(32)));
    let (n, p, q) = dm.s0.clone().unwrap();
    o.push_str(&format!("def s0 : Stack := ⟨{}, 0x{}, 0x{}⟩\n", n, p, q));
    let nch = (dm.toks.len() + chunk - 1) / chunk;
    for c in (0..nch).rev() { o.push_str(&format!("def t{} : List Nat :=\n", c));
        for t in &dm.toks[c * chunk..((c + 1) * chunk).min(dm.toks.len())] { o.push_str("  nat_lit 0x"); o.push_str(t); o.push_str(" ::\n"); }
        if c + 1 < nch { o.push_str(&format!("  t{}\n", c + 1)); } else { o.push_str("  []\n"); } }
    o.push_str("end "); o.push_str(name); o.push_str("\nend N6B\n");
    std::fs::write(path, o).unwrap(); }
pub static HIST_ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
pub static DUMP_PATH: std::sync::OnceLock<(String, String, usize)> = std::sync::OnceLock::new();
pub fn hist_on() -> bool { HIST_ON.get().copied().unwrap_or(false) }
pub fn dump_on() -> bool { DUMP_PATH.get().is_some() }
pub fn init_tls(nv: usize) {
    if hist_on() { HIST.with(|h| *h.borrow_mut() = Some(Hist { by: Default::default(), av: HashMap::new(), rv: HashMap::new(), masks: vec![], ctr: 0, maxrows: 0, sumrows: 0, nodes: 0, ws: Default::default(), rowhist: [0; 12] })); }
    if dump_on() { DUMP.with(|d| *d.borrow_mut() = Some(Dump { toks: vec![], nfacts: 0, nterms: 0, nbox: 0, skipped: 0, maxmu: 0, maxrows: 0, nodes: 0, termhist: [0; 40], nconst: 0, s0: None, nv })); } }
pub fn finish() {
    HIST.with(|h| if let Some(h) = h.borrow().as_ref() {
        println!("HIST nodes={} mean_rows={:.1} max_rows={}", h.nodes, h.sumrows as f64 / h.nodes.max(1) as f64, h.maxrows);
        println!("HIST distinct_witnesses={} rowhist16={:?}", h.ws.len(), h.rowhist);
        println!("HIST kind k aux | nodes facets cuts facts sandwich inh_fact inh_row const");
        let mut tot = [0u64; 8];
        for (k, v) in &h.by { println!("HIST {} {} {} | {} {} {} {} {} {} {} {}", k.0, k.1, k.2, v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]); for i in 0..8 { tot[i] += v[i]; } }
        println!("HISTTOT nodes={} facets={} cuts={} facts={} sandwich={} inh_fact={} inh_row={} const={}", tot[0], tot[1], tot[2], tot[3], tot[4], tot[5], tot[6], tot[7]); });
    DUMP.with(|d| if let Some(dm) = d.borrow().as_ref() { let (path, name, chunk) = DUMP_PATH.get().unwrap().clone();
        println!("DUMP nodes={} tokens={} facts={} const={} skipped={} terms={} box_terms={} maxmu=2^{:.1} maxrows={}", dm.nodes, dm.toks.len(), dm.nfacts, dm.nconst, dm.skipped, dm.nterms, dm.nbox, (dm.maxmu.max(1) as f64).log2(), dm.maxrows);
        println!("DUMP termhist {:?}", &dm.termhist[..24]);
        write_lean(dm, &path, &name, chunk); });
}
pub fn hist_rv(f: &F, add: bool) { HIST.with(|h| if let Some(h) = h.borrow_mut().as_mut() { let e = h.rv.entry(*f).or_insert(0); if add { *e += 1; } else if *e > 0 { *e -= 1; } }); }
pub fn hist_leave(ins: &[F], popped: &[F]) { HIST.with(|h| if let Some(h) = h.borrow_mut().as_mut() { for f in ins { if let Some(e) = h.av.get_mut(f) { if *e > 0 { *e -= 1; } if *e == 0 { h.av.remove(f); } } } for f in popped { if let Some(e) = h.rv.get_mut(f) { if *e > 0 { *e -= 1; } if *e == 0 { h.rv.remove(f); } } } }); }
pub fn hist_enter(fs: &[F], rows: &[F]) -> Vec<F> { HIST.with(|h| { let mut hb = h.borrow_mut(); if let Some(h) = hb.as_mut() {
    let me = h.ctr; h.ctr += 1; let mask = h.masks[me]; let (kind, k, aux) = LASTW.with(|w| *w.borrow());
    let mut ins = Vec::new(); let mut nf = 0u64; let mut ncut = 0u64; let mut nc = 0u64; let mut inhf = 0u64; let mut inhr = 0u64;
    for (i, f) in fs.iter().enumerate() { if (mask[i / 64] >> (i % 64)) & 1 == 1 { ncut += 1; continue; } if lin_zero(f) { nc += 1; continue; } nf += 1;
        if h.rv.get(f).copied().unwrap_or(0) > 0 { inhr += 1; } else if h.av.get(f).copied().unwrap_or(0) > 0 { inhf += 1; } ins.push(*f); }
    let sand = (match kind { 0 => (aux + 2 * (k + 1)) as u64, 2 => (2 * aux * (k + 1)) as u64, _ => nf }).min(nf);
    let e = h.by.entry((kind, k, aux)).or_insert([0; 8]); e[0] += 1; e[1] += fs.len() as u64; e[2] += ncut; e[3] += nf; e[4] += sand; e[5] += inhf; e[6] += inhr; e[7] += nc;
    { let mut hh: u64 = 0xcbf29ce484222325; for f in fs.iter() { for &c in f.iter() { hh ^= c as u64; hh = hh.wrapping_mul(0x100000001b3); hh ^= (c >> 64) as u64; hh = hh.wrapping_mul(0x100000001b3); } } h.ws.insert(hh); h.rowhist[(rows.len() / 16).min(11)] += 1; }
    h.nodes += 1; h.sumrows += rows.len() as u64; if rows.len() > h.maxrows { h.maxrows = rows.len(); }
    for f in &ins { *h.av.entry(*f).or_insert(0) += 1; }
    ins } else { Vec::new() } }) }
pub fn collect(cx: &Ctx, rd: &mut Rd, masks: &mut Vec<[u64; 4]>) -> Result<(), String> {
    let tag = rd.u8()?;
    match tag {
        4 => { for _ in 0..8 { rd.u8()?; } Ok(()) }
        1 => { let me = masks.len(); masks.push([0; 4]); let _fs = facets(&cx.st, rd, &*cx.lists_ok)?;
            loop { let t2 = rd.u8()?; match t2 {
                2 | 8 | 11 => { let idx = rd.u8()? as usize; if t2 == 11 { rd_uleb(rd)?; } collect(cx, rd, masks)?; masks[me][idx / 64] |= 1u64 << (idx % 64); }
                5 => { let idx = rd.u8()? as usize; masks[me][idx / 64] |= 1u64 << (idx % 64); }
                3 => { let flag = rd.u8()?; if flag == 2 { collect(cx, rd, masks)?; } return Ok(()); }
                _ => return Err("collect: tag".into()) } } }
        _ => Err("collect: tag0".into()) } }
pub fn dump_tok(s: &str) { DUMP.with(|d| if let Some(dm) = d.borrow_mut().as_mut() { dm.toks.push(s.to_string()); }); }
pub fn dump_child(cont: &F, nv: usize) { if dump_on() { let (p, q) = pack(cont, nv); dump_tok("1"); dump_tok(&p); dump_tok(&q); } }
pub fn dump_leaf(facts: &[(F, bool)], rows: &[F], nv: usize) { let _ = (facts, rows, nv); }
