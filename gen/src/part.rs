// ---- n6gen parts (seat N6L-E, 2026-12-11): split a statement into self-contained bundles ("parts") for CI ----
// Global cell list G (topological: a part refers only to parts with a larger index; G[0] = the statement's root cell).
// Each part = one bundle checked in Lean with gme = g+1; its cells[0] must equal G[g].
//   plan : n6gen DIR plan=OUT [pbudget=LEAVES]          -> OUT/plan.txt, OUT/G.bin
//   part : n6gen DIR part=OUT parts=g,g,... [slice=B]    -> OUT/p<g>.bin (needs OUT/plan.txt)
//   lean : n6gen lean=LEANROOT plans=NAME:PLANDIR,... lanes=FILE datapfx=PFX  (module text, see lean_main)
// Untrusted producer, like gen.rs: everything it writes is re-checked by the kernel.

#[derive(Clone)]
pub struct PPart { src: u64, off: usize, end: usize, pre: usize, leaves: u64, rows: Vec<F>, refs: Vec<(bool, u64)> } // refs: (is_item, item id | part index)

impl Gen {
    /// skip one node (advancing the preorder counter of kind-1 nodes)
    fn skip(&mut self, rd: &mut Rd) -> Result<(), String> {
        let tag = rd.u8()?;
        match tag {
            4 => { for _ in 0..8 { rd.u8()?; } Ok(()) }
            1 => { self.sctr += 1; let _ = facets(&self.st, rd, &|_, _| true)?;
                loop { let t2 = rd.u8()?; match t2 {
                    2 | 8 | 11 => { rd.u8()?; if t2 == 11 { rd_uleb(rd)?; } self.skip(rd)?; }
                    3 => { let fl = rd.u8()?; if fl == 2 { self.skip(rd)?; } return Ok(()); }
                    _ => return Err("skip: tag".into()) } } }
            _ => Err("skip: tag0".into()) }
    }
    fn pcut(acc: u64, cs: u64, pb: u64) -> bool { cs > 0 && acc + cs > pb && (cs * 8 >= pb || (acc >= pb && cs * 64 >= pb)) }
    /// plan walk of part `pi` (source `src`): leaves, item references, cut children (new parts)
    fn plan_node(&mut self, rd: &mut Rd, rows: &mut Vec<F>, parts: &mut Vec<PPart>, pi: usize, src: u64, pb: u64, items: &mut Vec<(u64, Vec<F>)>, seen: &mut HashSet<u64>) -> Result<(), String> {
        let tag = rd.u8()?;
        match tag {
            4 => { let mut id = 0u64; for i in 0..8 { id |= (rd.u8()? as u64) << (8 * i); }
                if seen.insert(id) { items.push((id, rows.clone())); } parts[pi].refs.push((true, id)); Ok(()) }
            1 => { self.sctr += 1; let fs = facets(&self.st, rd, &|_, _| true)?; let base = rows.len();
                loop { let t2 = rd.u8()?; match t2 {
                    2 | 8 | 11 => { let idx = rd.u8()? as usize; let h: F = if t2 == 2 { fs[idx] } else { let e: i128 = if t2 == 8 { 1 } else { rd_uleb(rd)? as i128 }; let mut h = zero(); for t in 0..=NVMAX { h[t] = 65536 * fs[idx][t]; } h[0] -= e; h };
                        rows.push(neg(&h)); self.plan_child(rd, rows, parts, pi, src, pb, items, seen)?; rows.pop(); rows.push(h); }
                    3 => { let fl = rd.u8()?; if fl == 0 { parts[pi].leaves += 1; } else if fl == 2 { self.plan_child(rd, rows, parts, pi, src, pb, items, seen)?; } else { return Err("CLOSE 1 not supported".into()); }
                        rows.truncate(base); return Ok(()); }
                    _ => return Err("plan: tag".into()) } } }
            _ => Err("plan: tag0".into()) }
    }
    fn plan_child(&mut self, rd: &mut Rd, rows: &mut Vec<F>, parts: &mut Vec<PPart>, pi: usize, src: u64, pb: u64, items: &mut Vec<(u64, Vec<F>)>, seen: &mut HashSet<u64>) -> Result<(), String> {
        let cs = if rd.b[rd.p] == 1 { self.sizes[self.sctr] } else { 0 };
        if Self::pcut(parts[pi].leaves, cs, pb) {
            let q = parts.len(); let off = rd.p; let pre = self.sctr; self.skip(rd)?;
            parts.push(PPart { src, off, end: rd.p, pre, leaves: 0, rows: rows.clone(), refs: vec![] }); parts[pi].refs.push((false, q as u64));
            // plan the cut part itself
            let save = self.sctr; self.sctr = pre; let mut r2 = Rd { b: rd.b, p: off }; let mut rows2 = rows.clone();
            self.plan_node(&mut r2, &mut rows2, parts, q, src, pb, items, seen)?; self.sctr = save; Ok(())
        } else { self.plan_node(rd, rows, parts, pi, src, pb, items, seen) }
    }
}

fn load_src(dir: &str, src: u64) -> Vec<u8> {
    if src == 0 { std::fs::read(format!("{}/seed.bin", dir)).unwrap() } else { std::fs::read(format!("{}/pieces/{:016x}.bin", dir, src)).unwrap() }
}

fn mk_gen(dir: &str, budget: u64) -> Gen {
    let st = parse_hdr(&format!("{}/hdr.txt", dir)).unwrap();
    let sp = spec(&st.id).expect("statement not in the table");
    { let mut a: Vec<_> = sp.root.iter().map(|r| r.to_vec()).collect(); let mut b: Vec<_> = st.root.iter().map(|r| r.to_vec()).collect(); a.sort(); b.sort();
      assert!(sp.n == st.n && sp.unit == st.unit && sp.wins == st.wins && a == b, "header differs from spec"); }
    let tab = lean_table();
    let lmap: Vec<usize> = st.lists.iter().map(|l| tab.iter().position(|t| *t == *l).unwrap_or(usize::MAX)).collect();
    let nv = st.nv; init_tls(nv);
    Gen { st: st.clone(), nv, lmap, budget, cutset: HashMap::new(), gidx: HashMap::new(), gcells: vec![], queue: vec![], slices: vec![], acc: vec![], cells: vec![], sizes: vec![], sctr: 0, sfacts: vec![], umap: HashMap::new(), ulist: vec![], facts: 0, leaves: 0, terms: 0, bigcerts: 0, ecerts: 0, lps: 0 }
}

fn plan_main(args: &[String]) {
    let dir = args[1].clone(); let out = args[2][5..].to_string();
    let get = |k: &str| -> Option<String> { let p = format!("{}=", k); args.iter().find(|a| a.starts_with(&p)).map(|a| a[p.len()..].to_string()) };
    let pb: u64 = get("pbudget").map(|x| x.parse().unwrap()).unwrap_or(60000);
    let mut g = mk_gen(&dir, 30);
    std::fs::create_dir_all(&out).unwrap();
    let mut parts: Vec<PPart> = Vec::new(); let mut items: Vec<(u64, Vec<F>)> = vec![(0, g.st.root.clone())]; let mut seen: HashSet<u64> = HashSet::new();
    let mut item_part: HashMap<u64, usize> = HashMap::new();
    let mut qi = 0;
    while qi < items.len() {
        let (src, root) = items[qi].clone(); qi += 1;
        let buf = load_src(&dir, src);
        g.sizes.clear(); g.sctr = 0; { let mut r0 = Rd { b: &buf, p: 0 }; g.size(&mut r0).unwrap(); if r0.p != buf.len() { panic!("trailing bytes in {:016x}", src); } }
        let pi = parts.len(); parts.push(PPart { src, off: 0, end: buf.len(), pre: 0, leaves: 0, rows: root.clone(), refs: vec![] }); item_part.insert(src, pi);
        g.sctr = 0; let mut rows = root.clone(); let mut rd = Rd { b: &buf, p: 0 };
        g.plan_node(&mut rd, &mut rows, &mut parts, pi, src, pb, &mut items, &mut seen).unwrap();
    }
    // topological order: reverse postorder of the reference DAG from part 0
    let np = parts.len();
    let succ: Vec<Vec<usize>> = parts.iter().map(|p| p.refs.iter().map(|&(it, x)| if it { item_part[&x] } else { x as usize }).collect()).collect();
    let mut state = vec![0u8; np]; let mut post: Vec<usize> = Vec::new();
    let mut stack: Vec<(usize, usize)> = vec![(0, 0)]; state[0] = 1;
    while let Some(&(v, i)) = stack.last() {
        if i < succ[v].len() { stack.last_mut().unwrap().1 += 1; let w = succ[v][i];
            if state[w] == 1 { panic!("reference cycle at part {}", w); } if state[w] == 0 { state[w] = 1; stack.push((w, 0)); } }
        else { state[v] = 2; post.push(v); stack.pop(); }
    }
    if post.len() != np { panic!("{} parts unreachable from the root", np - post.len()); }
    post.reverse(); let mut gi = vec![0usize; np]; for (k, &p) in post.iter().enumerate() { gi[p] = k; }
    for v in 0..np { for &w in &succ[v] { assert!(gi[w] > gi[v], "topological order violated"); } }
    // G (reversed rows, as the Lean tree conses them) and plan.txt
    let cells: Vec<Vec<F>> = post.iter().map(|&p| { let mut r = parts[p].rows.clone(); r.reverse(); r }).collect();
    let mut w = Wr::default(); w.u(0x4e36); w.u(g.nv as u64); Gen::write_cells(&mut w, &cells, g.nv); std::fs::write(format!("{}/G.bin", out), &w.b).unwrap();
    let mut t = format!("# n6gen plan dir={} id={} pbudget={} parts={}\n# P gidx src off end pre leaves\n", dir, g.st.id, pb, np);
    for &p in &post { let q = &parts[p]; t.push_str(&format!("P {} {:016x} {} {} {} {}\n", gi[p], q.src, q.off, q.end, q.pre, q.leaves)); }
    std::fs::write(format!("{}/plan.txt", out), t).unwrap();
    let tot: u64 = parts.iter().map(|p| p.leaves).sum(); let mx = parts.iter().map(|p| p.leaves).max().unwrap_or(0);
    println!("PLAN {} id={} parts={} items={} leaves={} max_part_leaves={} G_bytes={}", out, g.st.id, np, items.len() - 1, tot, mx, w.b.len());
}

pub struct PlanLine { g: usize, src: u64, off: usize, end: usize, pre: usize, leaves: u64 }
fn read_plan(path: &str) -> Vec<PlanLine> {
    std::fs::read_to_string(path).unwrap().lines().filter(|l| l.starts_with("P ")).map(|l| { let f: Vec<&str> = l.split_whitespace().collect();
        PlanLine { g: f[1].parse().unwrap(), src: u64::from_str_radix(f[2], 16).unwrap(), off: f[3].parse().unwrap(), end: f[4].parse().unwrap(), pre: f[5].parse().unwrap(), leaves: f[6].parse().unwrap() } }).collect()
}

fn part_main(args: &[String]) {
    let dir = args[1].clone(); let out = args[2][5..].to_string();
    let get = |k: &str| -> Option<String> { let p = format!("{}=", k); args.iter().find(|a| a.starts_with(&p)).map(|a| a[p.len()..].to_string()) };
    let budget: u64 = get("slice").map(|x| x.parse().unwrap()).unwrap_or(30);
    let plan = read_plan(&format!("{}/plan.txt", out));
    let mut g = mk_gen(&dir, budget);
    // item id -> G index (the part rooted at offset 0 of the item's piece)
    for p in &plan { if p.off == 0 { g.gidx.insert(p.src, p.g); } }
    let want: Vec<usize> = match get("parts").as_deref() { None | Some("all") => plan.iter().map(|p| p.g).collect(), Some(s) => s.split(',').filter(|x| !x.is_empty()).map(|x| x.parse().unwrap()).collect() };
    let gc = { let b = std::fs::read(format!("{}/G.bin", out)).unwrap(); b };
    let _ = gc;
    let mut cur_src = u64::MAX; let mut buf: Vec<u8> = vec![];
    let mut order: Vec<&PlanLine> = want.iter().map(|&k| plan.iter().find(|p| p.g == k).expect("part not in plan")).collect(); order.sort_by_key(|p| (p.src, p.off));
    for p in order {
        if p.src != cur_src { buf = load_src(&dir, p.src); cur_src = p.src;
            g.sizes.clear(); g.sctr = 0; let mut r0 = Rd { b: &buf, p: 0 }; g.size(&mut r0).unwrap(); }
        // cuts strictly inside this part: every other part of the same source whose offset lies in (off, end)
        g.cutset.clear(); for q in &plan { if q.src == p.src && q.off > p.off && q.end <= p.end { g.cutset.insert(q.off - p.off, q.g); } }
        // rows of the part root: from G.bin (reversed back)
        let root = part_root(&out, p.g, g.nv);
        let t0 = std::time::Instant::now(); let f0 = g.facts;
        let sub = buf[p.off..p.end].to_vec(); let pre = p.pre;
        if let Err(e) = g.bundle_part(&sub, &root, pre, &format!("{}/p{}.bin", out, p.g)) { println!("ERROR part {}: {}", p.g, e); std::process::exit(1); }
        println!("DONE part {} leaves={} facts={} secs={:.1}", p.g, p.leaves, g.facts - f0, t0.elapsed().as_secs_f64());
    }
    println!("TOTAL leaves={} facts={} terms={} bigcerts={} emptycerts={} lps={}", g.leaves, g.facts, g.terms, g.bigcerts, g.ecerts, g.lps);
}

/// rows of G[k] in push order (G stores them reversed)
fn part_root(out: &str, k: usize, nv: usize) -> Vec<F> {
    let b = std::fs::read(format!("{}/G.bin", out)).unwrap(); let mut rd = Rd { b: &b, p: 0 };
    let rl = |rd: &mut Rd| -> u64 { rd_uleb(rd).unwrap() };
    let _magic = rl(&mut rd); let nv2 = rl(&mut rd) as usize; assert_eq!(nv2, nv); let nc = rl(&mut rd) as usize; assert!(k < nc);
    for c in 0..nc { let nr = rl(&mut rd) as usize; let mut rows = Vec::with_capacity(nr);
        for _ in 0..nr { let mut f = zero(); for t in 0..=nv { let z = rl(&mut rd); f[t] = if z % 2 == 0 { (z / 2) as i128 } else { -((z / 2) as i128) - 1 }; } rows.push(f); }
        if c == k { rows.reverse(); return rows; } }
    unreachable!()
}

impl Gen {
    /// like `bundle`, for a part: `buf` is exactly the part's node, `pre` its preorder index in the source's size table
    fn bundle_part(&mut self, buf: &[u8], root: &[F], pre: usize, path: &str) -> Result<(), String> {
        // sizes of the source are already in self.sizes (full source); emission walks from `pre`
        self.sctr = pre; self.slices.clear(); self.acc.clear(); self.sfacts.clear(); self.cells.clear();
        let mut rows = root.to_vec(); let k0 = self.new_slice(&rows);
        let mut rd = Rd { b: buf, p: 0 };
        // the cut map is keyed by offsets relative to the part; node() checks children at rd.p
        self.node(&mut rd, &mut rows, k0)?;
        if rd.p != buf.len() { return Err("part: trailing bytes".into()); }
        let mut w = Wr::default(); w.u(0x4e36); w.u(self.nv as u64); Self::write_cells(&mut w, &self.cells, self.nv);
        w.u(self.slices.len() as u64); for s in &self.slices { w.u(s.b.len() as u64); w.u(s.toks); w.b.extend(&s.b); }
        std::fs::write(path, &w.b).map_err(|e| e.to_string())?;
        let mut t = String::new(); for (k, s) in self.slices.iter().enumerate() { t.push_str(&format!("{} {} {} {} {}\n", k, self.acc[k], self.sfacts[k], s.toks, self.cells[k].len())); } std::fs::write(format!("{}.txt", path), t).map_err(|e| e.to_string())?;
        println!("BUNDLE {} slices={} leaves={} tokens={} bytes={}", path, self.slices.len(), self.acc.iter().sum::<u64>(), self.slices.iter().map(|s| s.toks).sum::<u64>(), w.b.len());
        Ok(())
    }
}

// ---------------- Lean module text ----------------
// lean=LEANROOT stmt=NAME plan=PLANDIR sexpr="RiffordN6.Ck.stU" datapfx=RELPATH
// writes LEANROOT/LRSpectrumFull/RiffordN6C/E/<NAME>/{G, P<g> (one module per part), Asm}.lean
fn lean_main(args: &[String]) {
    let get = |k: &str| -> Option<String> { let p = format!("{}=", k); args.iter().find(|a| a.starts_with(&p)).map(|a| a[p.len()..].to_string()) };
    let root = get("lean").unwrap(); let name = get("stmt").unwrap(); let pdir = get("plan").unwrap(); let sexpr = get("sexpr").unwrap();
    let dpfx = get("datapfx").unwrap_or(pdir.clone());
    let plan = read_plan(&format!("{}/plan.txt", pdir)); let n = plan.len();
    let mut seen = vec![false; n]; for p in &plan { assert!(p.g < n && !seen[p.g], "plan indices"); seen[p.g] = true; }
    let md = format!("{}/LRSpectrumFull/RiffordN6C/E/{}", root, name); std::fs::create_dir_all(&md).unwrap();
    let ns = format!("RiffordN6.E.{}", name); let mb = format!("LRSpectrumFull.RiffordN6C.E.{}", name);
    std::fs::write(format!("{}/G.lean", md), format!(
"module\n\npublic import LRSpectrumFull.RiffordN6C.AsmDefs\nimport LRSpectrumFull.RiffordN6C.LoadE\n\n/-! Generated by n6gen (seat N6L-E). Statement `{name}`: the statement and its global cell list (G[0] = root cell). -/\n\n@[expose] public section\nnamespace {ns}\ndef S : RiffordN6.Ck.Stmt := {sexpr}\nend {ns}\nend\n\nn6e_cells {ns}.G \"{dpfx}/G.bin\" {n}\n")).unwrap();
    for p in &plan { let g = p.g;
        std::fs::write(format!("{}/P{}.lean", md, g), format!("module\n\npublic import {mb}.G\nimport LRSpectrumFull.RiffordN6C.LoadE\n\n/-! Generated by n6gen (seat N6L-E). Statement `{name}`, part {g} ({} leaves). Data private; exported: `p{g} : PartOK S G {g}`. -/\n\nn6e_part {ns}.p{g} \"{dpfx}/p{g}.bin\" {ns}.S {ns}.G {g}\n", p.leaves)).unwrap(); }
    let mut t = format!("module\n\npublic import {mb}.G\nimport LRSpectrumFull.RiffordN6C.LoadE\n");
    for g in 0..n { t.push_str(&format!("import {mb}.P{g}\n")); }
    t.push_str(&format!("\n/-! Generated by n6gen (seat N6L-E). Statement `{name}`: all {n} parts. -/\n\nn6e_parts {ns}.parts {ns}.S {ns}.G {ns}.p {n}\n"));
    std::fs::write(format!("{}/Asm.lean", md), t).unwrap();
    println!("LEAN {} parts={}", md, n);
}
