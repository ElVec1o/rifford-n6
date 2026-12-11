import Lean
import LRSpectrumFull.RiffordN6C.Load

/-!
# Negative-control loader (seat N6L-F)

`n6_neg pfx "file" S G gme k` reads slice `k` of a bundle (format of `Load.lean`) and adds
`pfx.bad : Ck.chkSlice S G gme pfx.cells k pfx.d = false` with proof `Eq.refl false`: the kernel must
evaluate the checker on the (corrupted) data to `false`, otherwise the declaration is rejected.
-/

open Lean Elab Command Meta RiffordN6.Load

namespace RiffordN6.CtlLoad

syntax (name := n6neg) "n6_neg " ident str ident ident num num : command
/-- `n6_pos`: same, but proves `= true` (baseline on unmutated data). -/
syntax (name := n6pos) "n6_pos " ident str ident ident num num : command

def elabNP (expect : Bool) : CommandElab := fun stx => do
  let pfx := stx[1].getId
  let path := stx[2].isStrLit?.get!
  let S := mkConst (← liftCoreM <| realizeGlobalConstNoOverload stx[3])
  let G := mkConst (← liftCoreM <| realizeGlobalConstNoOverload stx[4])
  let gme := stx[5].isNatLit?.get!
  let want := stx[6].isNatLit?.get!
  let b ← IO.FS.readBinFile path
  let mut p := 0
  let (magic, p1) := leb b p; p := p1
  if magic != 0x4e36 then throwError "bad magic"
  let (nv, p2) := leb b p; p := p2
  let cellTy := mkApp (mkConst ``List [0]) (mkApp (mkConst ``List [0]) (mkConst ``Int))
  let (cells, p3) := parseCells b p nv; p := p3
  addList (pfx.str "cells") cellTy cells 512
  let (ns, q) := leb b p; p := q
  for k in [0:ns] do
    let (len, q) := leb b p; p := q
    let (_, q) := leb b p; p := q
    if k == want then
      let stop := p + len
      let mut xs : Array Expr := #[]
      let mut r := p
      while r < stop do
        let (v, r') := leb b r; r := r'
        xs := xs.push (natE v)
      let dn := pfx.str "d"
      addList dn (mkConst ``Nat) xs
      let lhs := mkApp6 (mkConst ``RiffordN6.Ck.chkSlice) S G (natE gme) (mkConst (pfx.str "cells")) (natE k) (mkConst dn)
      let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) lhs (mkConst (if expect then ``Bool.true else ``Bool.false))
      let pf := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst (if expect then ``Bool.true else ``Bool.false))
      let t0 ← IO.monoMsNow
      liftCoreM <| addDecl <| Declaration.thmDecl
        { name := pfx.str (if expect then "ok" else "bad"), levelParams := [], type := ty, value := pf }
      let t1 ← IO.monoMsNow
      logInfo m!"{if expect then "POS" else "NEG"} {pfx}: slice {k} chkSlice = {expect}, tokens {xs.size}, kernel {t1 - t0} ms"
    p := p + len

@[command_elab n6neg] def elabNeg : CommandElab := elabNP false
@[command_elab n6pos] def elabPos : CommandElab := elabNP true

/-- `n6_all pfx "file" S G gme`: pilot form, every slice `k` gets `pfx.ok{k} : chkSlice … = true` by
`Eq.refl true` (current `Ck.chkSlice` signature, independent of `Load.olean`); logs per-slice kernel ms. -/
syntax (name := n6all) "n6_all " ident str ident ident num : command

@[command_elab n6all] def elabAll : CommandElab := fun stx => do
  let pfx := stx[1].getId
  let path := stx[2].isStrLit?.get!
  let S := mkConst (← liftCoreM <| realizeGlobalConstNoOverload stx[3])
  let G := mkConst (← liftCoreM <| realizeGlobalConstNoOverload stx[4])
  let gme := stx[5].isNatLit?.get!
  let b ← IO.FS.readBinFile path
  let mut p := 0
  let (magic, p1) := leb b p; p := p1
  if magic != 0x4e36 then throwError "bad magic"
  let (nv, p2) := leb b p; p := p2
  let cellTy := mkApp (mkConst ``List [0]) (mkApp (mkConst ``List [0]) (mkConst ``Int))
  let (cells, p3) := parseCells b p nv; p := p3
  addList (pfx.str "cells") cellTy cells 512
  let (ns, q) := leb b p; p := q
  let mut tot : Nat := 0
  let mut mx : Nat := 0
  let mut ntk : Nat := 0
  for k in [0:ns] do
    let (len, q) := leb b p; p := q
    let (_, q) := leb b p; p := q
    let stop := p + len
    let mut xs : Array Expr := #[]
    let mut r := p
    while r < stop do
      let (v, r') := leb b r; r := r'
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
    tot := tot + (t1 - t0); mx := max mx (t1 - t0); ntk := ntk + xs.size
    p := stop
  logInfo m!"ALL {pfx}: {ns} slices, tokens {ntk}, kernel total {tot} ms, max slice {mx} ms"

end RiffordN6.CtlLoad
