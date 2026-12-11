import Lean
import LRSpectrumFull.RiffordN6C.Ck

/-!
# Loader for generated bundles (seat N6L-C)

`n6_bundle pfx "file" S G [k₁, k₂, …]?` reads a bundle written by `n6gen` and adds, without the
elaborator: `pfx.cells : List (List Ck.Form)`, the slice data `pfx.d_k : List Nat` (chunked), and for
every slice `k` (or the listed ones) the theorem `pfx.ok_k : Ck.chkSlice S G pfx.cells k pfx.d_k = true`
with proof `Eq.refl true`, i.e. checked by kernel evaluation only. The loader is untrusted: what is
proved is the type of `pfx.ok_k`, whatever the data.
-/

open Lean Elab Command Meta

namespace RiffordN6.Load

partial def leb (b : ByteArray) (p : Nat) (acc : Nat := 0) (sh : Nat := 0) : Nat × Nat :=
  let c := b.get! p
  let acc := acc + ((c.toNat % 128) <<< sh)
  if c < 128 then (acc, p + 1) else leb b (p + 1) acc (sh + 7)

def natE (n : Nat) : Expr := mkRawNatLit n

def intE (z : Nat) : Expr :=
  if z % 2 == 0 then mkApp (mkConst ``Int.ofNat) (natE (z / 2))
  else mkApp (mkConst ``Int.negSucc) (natE (z / 2))

def listE (ty : Expr) (xs : Array Expr) (tail : Expr) : Expr :=
  xs.foldr (fun x t => mkApp3 (mkConst ``List.cons [0]) ty x t) tail

def addDef (n : Name) (ty v : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| Declaration.defnDecl
    { name := n, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe }

/-- A long list as a chain of definitions of `chunk` elements each. -/
def addList (n : Name) (ty : Expr) (xs : Array Expr) (chunk : Nat := 4096) : CommandElabM Unit := do
  let nch := (xs.size + chunk - 1) / chunk
  let lty := mkApp (mkConst ``List [0]) ty
  if nch ≤ 1 then
    addDef n lty (listE ty xs (mkApp (mkConst ``List.nil [0]) ty))
    return
  let mut tail := mkApp (mkConst ``List.nil [0]) ty
  for c in (List.range nch).reverse do
    let part := xs.extract (c * chunk) ((c + 1) * chunk)
    let nm := if c == 0 then n else n.str s!"c{c}"
    addDef nm lty (listE ty part tail)
    tail := mkConst nm

/-- Parse a cell section at `p`: returns the cells as expressions and the new position. -/
def parseCells (b : ByteArray) (p0 nv : Nat) : Array Expr × Nat := Id.run do
  let formTy := mkApp (mkConst ``List [0]) (mkConst ``Int)
  let mut p := p0
  let (nc, p3) := leb b p; p := p3
  let mut cells : Array Expr := #[]
  for _ in [0:nc] do
    let (nr, q) := leb b p; p := q
    let mut rows : Array Expr := #[]
    for _ in [0:nr] do
      let mut cs : Array Expr := #[]
      for _ in [0:nv+1] do
        let (z, q) := leb b p; p := q
        cs := cs.push (intE z)
      rows := rows.push (listE (mkConst ``Int) cs (mkApp (mkConst ``List.nil [0]) (mkConst ``Int)))
    cells := cells.push (listE formTy rows (mkApp (mkConst ``List.nil [0]) formTy))
  return (cells, p)

syntax (name := n6cells) "n6_cells " ident str : command

@[command_elab n6cells] def elabCells : CommandElab := fun stx => do
  let b ← IO.FS.readBinFile stx[2].isStrLit?.get!
  let (_, p1) := leb b 0
  let (nv, p2) := leb b p1
  let (cells, _) := parseCells b p2 nv
  let cellTy := mkApp (mkConst ``List [0]) (mkApp (mkConst ``List [0]) (mkConst ``Int))
  addList stx[1].getId cellTy cells 512

syntax (name := n6bundle) "n6_bundle " ident str ident ident num ("[" num,* "]")? : command

@[command_elab n6bundle] def elabBundle : CommandElab := fun stx => do
  let pfx := stx[1].getId
  let path := stx[2].isStrLit?.get!
  let S := mkConst (← liftCoreM <| realizeGlobalConstNoOverload stx[3])
  let G := mkConst (← liftCoreM <| realizeGlobalConstNoOverload stx[4])
  let gme := stx[5].isNatLit?.get!
  let sel : Option (Array Nat) := if stx[6].isNone then none else
    some (stx[6][1].getSepArgs.map (fun a => a.isNatLit?.get!))
  let b ← IO.FS.readBinFile path
  let mut p := 0
  let rd (p : Nat) := leb b p
  let (magic, p1) := rd p; p := p1
  if magic != 0x4e36 then throwError "bad magic"
  let (nv, p2) := rd p; p := p2
  let cellTy := mkApp (mkConst ``List [0]) (mkApp (mkConst ``List [0]) (mkConst ``Int))
  let (cells, p3) := parseCells b p nv; p := p3
  addList (pfx.str "cells") cellTy cells 512
  let (ns, q) := rd p; p := q
  let mut tot : Nat := 0
  for k in [0:ns] do
    let (len, q) := rd p; p := q
    let (ntok, q) := rd p; p := q
    let want := match sel with | none => true | some a => a.contains k
    if want then
      let stop := p + len
      let mut xs : Array Expr := #[]
      let mut r := p
      while r < stop do
        let (v, r') := rd r; r := r'
        xs := xs.push (natE v)
      let dn := pfx.str s!"d{k}"
      addList dn (mkConst ``Nat) xs
      let lhs := mkApp6 (mkConst ``RiffordN6.Ck.chkSlice) S G (natE gme) (mkConst (pfx.str "cells")) (natE k) (mkConst dn)
      let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) lhs (mkConst ``Bool.true)
      let pf := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
      let t0 ← IO.monoMsNow
      liftCoreM <| addDecl <| Declaration.thmDecl
        { name := pfx.str s!"ok{k}", levelParams := [], type := ty, value := pf }
      let t1 ← IO.monoMsNow
      tot := tot + (t1 - t0)
      logInfo m!"slice {k}: tokens {ntok} bytes {len} kernel {t1 - t0} ms"
    p := p + len
  logInfo m!"bundle {pfx}: {ns} slices, kernel total {tot} ms"
  -- all slices present: the conjunction `pfx.all : AllOk S G gme cells 0 pfx.ds` and `pfx.len`
  if sel.isNone then
    let lnty := mkApp (mkConst ``List [0]) (mkConst ``Nat)
    let dsE : Array Expr := (Array.range ns).map (fun k => mkConst (pfx.str s!"d{k}"))
    let nilE := mkApp (mkConst ``List.nil [0]) lnty
    addDef (pfx.str "ds") (mkApp (mkConst ``List [0]) lnty) (listE lnty dsE nilE)
    let allOk (k : Nat) (tl : Expr) : Expr :=
      mkApp6 (mkConst ``RiffordN6.Ck.AllOk) S G (natE gme) (mkConst (pfx.str "cells")) (natE k) tl
    -- tails, from the back
    let mut tails : Array Expr := #[nilE]
    for k in (List.range ns).reverse do
      tails := tails.push (mkApp3 (mkConst ``List.cons [0]) lnty dsE[k]! tails.back!)
    tails := tails.reverse   -- tails[k] = [d_k, …]
    let mut pf : Expr := mkConst ``True.intro
    for k in (List.range ns).reverse do
      let a := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool)
        (mkApp6 (mkConst ``RiffordN6.Ck.chkSlice) S G (natE gme) (mkConst (pfx.str "cells")) (natE k) dsE[k]!)
        (mkConst ``Bool.true)
      pf := mkApp4 (mkConst ``And.intro) a (allOk (k+1) tails[k+1]!) (mkConst (pfx.str s!"ok{k}")) pf
    liftCoreM <| addDecl <| Declaration.thmDecl
      { name := pfx.str "all", levelParams := [], type := allOk 0 (mkConst (pfx.str "ds")), value := pf }
    let lenTy := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat)
      (mkApp2 (mkConst ``List.length [0]) lnty (mkConst (pfx.str "ds")))
      (mkApp2 (mkConst ``List.length [0]) (mkApp (mkConst ``List [0]) (mkApp (mkConst ``List [0]) (mkConst ``Int))) (mkConst (pfx.str "cells")))
    liftCoreM <| addDecl <| Declaration.thmDecl
      { name := pfx.str "len", levelParams := [], type := lenTy,
        value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkApp2 (mkConst ``List.length [0]) lnty (mkConst (pfx.str "ds"))) }

end RiffordN6.Load
