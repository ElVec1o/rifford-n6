// ---- n6dom additions (seat N6L-A, 2026-12-11): sandwich dominance count (brief step 1) and subtree-collapse de-fragmentation (2.4) ----
// Read-only on certificate directories. Every "true" verdict of ge0 is confirmed by the checker's own prover (prove()).
#[derive(Clone)]
pub enum Lu { K0 { nval: usize, lows: Vec<F>, ups: Vec<F>, jz: bool }, K2 { los: Vec<Vec<F>>, ups: Vec<Vec<F>>, nlo: usize }, K3 }
pub struct DomState { pub pre: Vec<(usize, usize, usize)>, pub ctr: usize, pub coll_end: usize,
    // c[kind][t][field]: t = 0 original tree, 1 de-fragmented tree; fields: leaves, pair_leaves, full, sand_else_full, sand_else_split, split_both_ok
    pub c: [[[u64; 6]; 2]; 4], pub ws: [HashSet<u64>; 2], pub tests: u64, pub collapsed: u64, pub removed: u64, pub cand_tested: u64, pub lps: u64 }
thread_local! { pub static LASTLU: RefCell<Lu> = RefCell::new(Lu::K3); pub static DS: RefCell<Option<DomState>> = RefCell::new(None); }
pub static DOM_ON: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
pub static DEFRAG_ON: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
pub static SMAX: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(64);
pub static CMAX: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(8);
pub static GDOM: Mutex<Option<DomState>> = Mutex::new(None);
pub fn dom_on() -> bool { DOM_ON.load(std::sync::atomic::Ordering::Relaxed) }
pub fn defrag_on() -> bool { DEFRAG_ON.load(std::sync::atomic::Ordering::Relaxed) }
pub fn new_ds() -> DomState { DomState { pre: vec![], ctr: 0, coll_end: 0, c: [[[0; 6]; 2]; 4], ws: [HashSet::new(), HashSet::new()], tests: 0, collapsed: 0, removed: 0, cand_tested: 0, lps: 0 } }
pub fn dom_init() { if dom_on() { DS.with(|d| *d.borrow_mut() = Some(new_ds())); } }
pub fn dom_finish() { DS.with(|d| if let Some(s) = d.borrow_mut().take() { let mut g = GDOM.lock().unwrap(); if g.is_none() { *g = Some(new_ds()); } let g = g.as_mut().unwrap();
    for a in 0..4 { for t in 0..2 { for f in 0..6 { g.c[a][t][f] += s.c[a][t][f]; } } } for t in 0..2 { g.ws[t].extend(s.ws[t].iter()); }
    g.tests += s.tests; g.collapsed += s.collapsed; g.removed += s.removed; g.cand_tested += s.cand_tested; g.lps += s.lps; }); }
pub fn fhash(fs: &[F]) -> u64 { let mut hh: u64 = 0xcbf29ce484222325; for f in fs.iter() { for &c in f.iter() { hh ^= c as u64; hh = hh.wrapping_mul(0x100000001b3); hh ^= (c >> 64) as u64; hh = hh.wrapping_mul(0x100000001b3); } } hh }
fn sub(a: &F, b: &F) -> F { let mut c = zero(); for t in 0..=NVMAX { c[t] = a[t] - b[t]; } c }
/// g >= 0 on the cell (box implied). f64 LP first; a "yes" is confirmed by the checker's prover.
pub fn ge0(rows: &[F], g: &F, nv: usize) -> bool {
    if lin_zero(g) { return g[0] >= 0; }
    DS.with(|d| if let Some(s) = d.borrow_mut().as_mut() { s.lps += 1; });
    let mut st = Stats::default();
    match solve_lp(rows, g, nv) { Some(lp) => { if lp.phi < -1e-6 * (1.0 + (g[0] as f64).abs()) { return false; } prove(rows, g, nv, &mut st).is_ok() }
        None => prove(rows, g, nv, &mut st).is_ok() } }
/// tournament: index i with ends[i] dominating all (maxi: ends[i] >= ends[j]; else ends[i] <= ends[j]); Err(pair) = an incomparable pair
fn tourn(rows: &[F], ends: &[F], maxi: bool, nv: usize) -> Result<(usize, u64), (usize, usize)> {
    let mut cache: HashMap<(usize, usize), bool> = HashMap::new();
    let mut dom = |i: usize, j: usize, cache: &mut HashMap<(usize, usize), bool>| -> bool { if let Some(&b) = cache.get(&(i, j)) { return b; }
        let g = if maxi { sub(&ends[i], &ends[j]) } else { sub(&ends[j], &ends[i]) }; let b = ge0(rows, &g, nv); cache.insert((i, j), b); b };
    let mut cur = 0usize; let mut inc: Option<(usize, usize)> = None;
    for a in 1..ends.len() { if dom(cur, a, &mut cache) { continue; } if dom(a, cur, &mut cache) { cur = a; } else if inc.is_none() { inc = Some((cur, a)); } }
    let mut nf = 0u64;
    for a in 0..ends.len() { if a == cur { continue; } if !dom(cur, a, &mut cache) { return Err(inc.unwrap_or((cur, a))); } if !lin_zero(&sub(&ends[cur], &ends[a])) { nf += 1; } }
    Ok((cur, nf)) }
fn full_count(fs: &[F], cuts: &[usize]) -> u64 { fs.iter().enumerate().filter(|(i, f)| !cuts.contains(i) && !lin_zero(f)).count() as u64 }
/// Ok(facts under the sandwich rule) or Err(comparison form along which no end dominates)
fn eval_dom(rows: &[F], fs: &[F], cuts: &[usize], lu: &Lu, nv: usize) -> Result<u64, F> {
    let cnt = |i: usize| -> u64 { if cuts.contains(&i) || lin_zero(&fs[i]) { 0 } else { 1 } };
    match lu {
        Lu::K3 => Ok(full_count(fs, cuts)),
        Lu::K0 { nval, lows, ups, jz } => {
            let (a, na) = tourn(rows, lows, true, nv).map_err(|(x, y)| sub(&lows[x], &lows[y]))?;
            let (b, nb) = tourn(rows, ups, false, nv).map_err(|(x, y)| sub(&ups[x], &ups[y]))?;
            let mut s = na + nb; for i in 0..*nval { s += cnt(i); }
            if !(*jz && a == b) { let nu = ups.len(); let skip = if *jz { a + if b > a { 1 } else { 0 } } else { 0 }; s += cnt(nval + a * nu + b - skip); }
            Ok(s) }
        Lu::K2 { los, ups, nlo } => {
            let mut sa = vec![]; let mut sb = vec![]; let mut s = 0u64;
            for e in 0..los.len() { let (a, na) = tourn(rows, &los[e], true, nv).map_err(|(x, y)| sub(&los[e][x], &los[e][y]))?; sa.push(e * los[e].len() + a); s += na; }
            for e in 0..ups.len() { let (b, nb) = tourn(rows, &ups[e], false, nv).map_err(|(x, y)| sub(&ups[e][x], &ups[e][y]))?; sb.push(e * ups[e].len() + b); s += nb; }
            for &iu in &sb { for &il in &sa { s += cnt(iu * nlo + il); } }
            Ok(s) } } }
/// adds one leaf to tree t (0 original, 1 de-fragmented)
pub fn leaf_add(t: usize, rows: &[F], fs: &[F], cuts: &[usize], lu: &Lu, nv: usize) {
    let r = SAMP.load(std::sync::atomic::Ordering::Relaxed); if r > 1 { thread_local!(static LC: std::cell::Cell<u64> = std::cell::Cell::new(0)); if LC.with(|c| { c.set(c.get() + 1); c.get() % r as u64 != 0 }) { return; } }
    let kind = match lu { Lu::K0 { .. } => 0, Lu::K2 { .. } => 2, Lu::K3 => 3 };
    let full = full_count(fs, cuts);
    let (pair, sef, ses, both) = match eval_dom(rows, fs, cuts, lu, nv) {
        Ok(s) => (1, s, s, 0),
        Err(d) => { let mut sp = 0u64; let mut ok = 1u64;
            if std::env::var("DOMDBG").is_ok() { thread_local!(static NDB: std::cell::Cell<u32> = std::cell::Cell::new(0)); if NDB.with(|n| { n.set(n.get() + 1); n.get() <= 6 }) {
                let p1 = solve_lp(rows, &d, nv).map(|l| l.phi); let p2 = solve_lp(rows, &neg(&d), nv).map(|l| l.phi);
                let nlow = match lu { Lu::K0 { lows, .. } => lows.len(), _ => 0 };
                println!("DBG kind={} nlows={} rows={} d={:?} min(d)={:?} min(-d)={:?}", kind, nlow, rows.len(), &d[..=nv], p1, p2); } }
            if SPLITMODE.load(std::sync::atomic::Ordering::Relaxed) {
                for h in [d, neg(&d)] { let mut r2 = rows.to_vec(); r2.push(h); match eval_dom(&r2, fs, cuts, lu, nv) { Ok(s) => sp += s, Err(_) => { sp += full; ok = 0; } } } }
            else { let (g, msz) = gen_count(rows, fs, cuts, lu, nv); sp = g.min(full); ok = msz; }
            (0, full, sp, ok) } };
    DS.with(|d| { let mut db = d.borrow_mut(); let s = db.as_mut().unwrap(); let c = &mut s.c[kind][t]; c[0] += 1; c[1] += pair; c[2] += full; c[3] += sef; c[4] += ses; c[5] += both; s.ws[t].insert(fhash(fs)); }); }
pub fn cpre(cx: &Ctx, rd: &mut Rd, pre: &mut Vec<(usize, usize, usize)>) -> Result<bool, String> {
    let tag = rd.u8()?;
    match tag {
        4 => { for _ in 0..8 { rd.u8()?; } Ok(true) }
        1 => { let me = pre.len(); let ws = rd.p; pre.push((ws, 0, 0)); let _ = facets(&cx.st, rd, &*cx.lists_ok)?; pre[me].1 = rd.p; let mut item = false;
            loop { let t2 = rd.u8()?; match t2 {
                2 | 8 | 11 => { rd.u8()?; if t2 == 11 { rd_uleb(rd)?; } item |= cpre(cx, rd, pre)?; }
                5 => { rd.u8()?; }
                3 => { let flag = rd.u8()?; if flag == 2 { item |= cpre(cx, rd, pre)?; } break; }
                _ => return Err("cpre: tag".into()) } }
            pre[me].2 = if item { usize::MAX } else { pre.len() - me }; Ok(item) }
        _ => Err("cpre: tag0".into()) } }
/// at node entry: try to close the whole subtree with one witness of the subtree. Returns true if collapsed.
pub fn try_collapse(cx: &Ctx, buf: &[u8], rows: &[F], my: usize) -> Result<bool, String> {
    if !defrag_on() { return Ok(false); }
    let (sz, inside) = DS.with(|d| { let db = d.borrow(); let s = db.as_ref().unwrap(); (s.pre[my].2, my < s.coll_end) });
    if inside || sz < 2 || sz > SMAX.load(std::sync::atomic::Ordering::Relaxed) { return Ok(false); }
    let mut cand: HashMap<&[u8], u32> = HashMap::new();
    DS.with(|d| { let db = d.borrow(); let s = db.as_ref().unwrap(); for q in my..my + sz { let (a, b, _) = s.pre[q]; *cand.entry(&buf[a..b]).or_insert(0) += 1; } });
    let mut cv: Vec<(&[u8], u32)> = cand.into_iter().collect(); cv.sort_by(|x, y| y.1.cmp(&x.1).then(x.0.cmp(y.0)));
    cv.truncate(CMAX.load(std::sync::atomic::Ordering::Relaxed));
    DS.with(|d| d.borrow_mut().as_mut().unwrap().tests += 1);
    for (wb, _) in cv {
        DS.with(|d| d.borrow_mut().as_mut().unwrap().cand_tested += 1);
        let mut r = Rd { b: wb, p: 0 }; let fsw = facets(&cx.st, &mut r, &*cx.lists_ok)?; let lu = LASTLU.with(|l| l.borrow().clone());
        if fsw.iter().all(|f| ge0(rows, f, cx.st.nv)) {
            leaf_add(1, rows, &fsw, &[], &lu, cx.st.nv);
            DS.with(|d| { let mut db = d.borrow_mut(); let s = db.as_mut().unwrap(); s.coll_end = my + sz; s.collapsed += 1; s.removed += (sz - 1) as u64; });
            return Ok(true); } }
    Ok(false) }
pub fn dom_print(g: &DomState) {
    let names = ["kind0", "kind1", "kind2", "kind3"];
    for t in 0..2 { if t == 1 && !defrag_on() { continue; }
        let mut tot = [0u64; 6];
        for k in 0..4 { let c = g.c[k][t]; if c[0] == 0 { continue; } for f in 0..6 { tot[f] += c[f]; }
            println!("DOM tree={} {} leaves={} pair_leaves={} ({:.2}%) full={} sand_else_full={} sand_else_gen={} sum_MloxMup_on_fail={}", t, names[k], c[0], c[1], 100.0 * c[1] as f64 / c[0] as f64, c[2], c[3], c[4], c[5]); }
        println!("DOMTOT tree={} leaves={} pair_leaves={} full={} sand_else_full={} sand_else_gen={} distinct_witnesses={}", t, tot[0], tot[1], tot[2], tot[3], tot[4], g.ws[t].len()); }
    println!("DOMSTAT collapse_tests={} candidates_tested={} collapsed_nodes={} removed_nodes={} lps={}", g.tests, g.cand_tested, g.collapsed, g.removed, g.lps); }

pub static SPLITMODE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
/// undominated set M (ties broken by index) and the number of non-constant dominance facts for the others
fn maxset(rows: &[F], ends: &[F], maxi: bool, nv: usize) -> (Vec<usize>, u64) {
    let n = ends.len(); let mut d = vec![vec![false; n]; n];
    for i in 0..n { for j in 0..n { if i != j { let g = if maxi { sub(&ends[i], &ends[j]) } else { sub(&ends[j], &ends[i]) }; d[i][j] = ge0(rows, &g, nv); } } }
    let mut m = vec![]; let mut nf = 0u64;
    for i in 0..n { let dominated = (0..n).any(|j| j != i && d[j][i] && (!d[i][j] || j < i));
        if dominated { let j = (0..n).find(|&j| j != i && d[j][i] && (!d[i][j] || j < i)).unwrap(); if !lin_zero(&sub(&ends[j], &ends[i])) { nf += 1; } } else { m.push(i); } }
    (m, nf) }
/// generalised sandwich: dominated ends by one fact each, all pairs of undominated ends. Returns (facts, |M_lo|*|M_up| summed)
fn gen_count(rows: &[F], fs: &[F], cuts: &[usize], lu: &Lu, nv: usize) -> (u64, u64) {
    let cnt = |i: usize| -> u64 { if cuts.contains(&i) || lin_zero(&fs[i]) { 0 } else { 1 } };
    match lu {
        Lu::K3 => (full_count(fs, cuts), 0),
        Lu::K0 { nval, lows, ups, jz } => {
            let (ma, na) = maxset(rows, lows, true, nv); let (mb, nb) = maxset(rows, ups, false, nv);
            let mut s = na + nb; for i in 0..*nval { s += cnt(i); } let nu = ups.len();
            for &a in &ma { for &b in &mb { if *jz && a == b { continue; } let skip = if *jz { a + if b > a { 1 } else { 0 } } else { 0 }; s += cnt(nval + a * nu + b - skip); } }
            (s, (ma.len() * mb.len()) as u64) }
        Lu::K2 { los, ups, nlo } => {
            let mut sa = vec![]; let mut sb = vec![]; let mut s = 0u64;
            for e in 0..los.len() { let (m, na) = maxset(rows, &los[e], true, nv); for a in m { sa.push(e * los[e].len() + a); } s += na; }
            for e in 0..ups.len() { let (m, nb) = maxset(rows, &ups[e], false, nv); for b in m { sb.push(e * ups[e].len() + b); } s += nb; }
            for &iu in &sb { for &il in &sa { s += cnt(iu * nlo + il); } }
            (s, (sa.len() * sb.len()) as u64) } } }
pub static SAMP: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(1);
