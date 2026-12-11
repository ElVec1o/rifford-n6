module

public import LRSpectrumFull.RiffordN6C.AsmDefs
public meta import Lean.Elab.Command

/-!
# Loader for generated parts (seat N6L-E), module-system version of `Load.lean`

* `n6e_cells G "file" N` adds the public, exposed global cell list `G` (from `n6gen plan`) and
  `G.len : G.length = N`.
* `n6e_part p "file" S G g` reads part `g` (from `n6gen part`), adds its cells and slice data as
  **private** definitions, one private theorem `chkSlice … = true` per slice (proof `Eq.refl true`:
  kernel evaluation only), and the public theorem `p : PartOK S G g`. Only the statement of `p`
  is exported; the data stays in the private olean.
* `n6e_parts P S G p N` adds `P : PartsFrom S G N 0` from the public theorems `p0 … p(N-1)`.

The loader is untrusted: what is proved is the type of the added theorems, checked by the kernel.
-/

public meta section

open Lean Elab Command Meta

namespace RiffordN6.LoadE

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

def nilE (ty : Expr) : Expr := mkApp (mkConst ``List.nil [0]) ty
def listT (ty : Expr) : Expr := mkApp (mkConst ``List [0]) ty
def formT : Expr := listT (mkConst ``Int)
def cellT : Expr := listT formT
def cellsT : Expr := listT cellT

def addDef (n : Name) (ty v : Expr) (expose : Bool) : CoreM Unit :=
  addDecl (forceExpose := expose) <| Declaration.defnDecl
    { name := n, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe }

def addThm (n : Name) (ty v : Expr) : CoreM Unit :=
  addDecl <| Declaration.thmDecl { name := n, levelParams := [], type := ty, value := v }

/-- A long list as a chain of definitions of `chunk` elements each (names `n`, `n.c1`, …). -/
def addList (n : Name) (ty : Expr) (xs : Array Expr) (expose : Bool) (chunk : Nat := 4096) : CoreM Unit := do
  let nch := (xs.size + chunk - 1) / chunk
  if nch ≤ 1 then
    addDef n (listT ty) (listE ty xs (nilE ty)) expose
    return
  let mut tail := nilE ty
  for c in (List.range nch).reverse do
    let part := xs.extract (c * chunk) ((c + 1) * chunk)
    let nm := if c == 0 then n else n.str s!"c{c}"
    addDef nm (listT ty) (listE ty part tail) expose
    tail := mkConst nm

/-- Parse a cell section at `p`. -/
def parseCells (b : ByteArray) (p0 nv : Nat) : Array Expr × Nat := Id.run do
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
      rows := rows.push (listE (mkConst ``Int) cs (nilE (mkConst ``Int)))
    cells := cells.push (listE formT rows (nilE formT))
  return (cells, p)

def eqE (ty a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) ty a b
def reflE (ty a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) ty a

syntax (name := n6ecells) "n6e_cells " ident str num : command

@[command_elab n6ecells] def elabCells : CommandElab := fun stx => do
  let n := stx[1].getId
  let b ← IO.FS.readBinFile stx[2].isStrLit?.get!
  let want := stx[3].isNatLit?.get!
  let (magic, p1) := leb b 0
  if magic != 0x4e36 then throwError "bad magic"
  let (nv, p2) := leb b p1
  let (cells, _) := parseCells b p2 nv
  if cells.size != want then throwError "G has {cells.size} cells, expected {want}"
  liftCoreM <| addList n cellT cells true 512
  let lenTy := eqE (mkConst ``Nat) (mkApp2 (mkConst ``List.length [0]) cellT (mkConst n)) (natE want)
  liftCoreM <| addThm (n.str "len") lenTy (reflE (mkConst ``Nat) (natE want))

syntax (name := n6epart) "n6e_part " ident str ident ident num : command

@[command_elab n6epart] def elabPart : CommandElab := fun stx => do
  let pub := stx[1].getId
  let path := stx[2].isStrLit?.get!
  let S := mkConst (← liftCoreM <| realizeGlobalConstNoOverload stx[3])
  let G := mkConst (← liftCoreM <| realizeGlobalConstNoOverload stx[4])
  let g := stx[5].isNatLit?.get!
  let env ← getEnv
  let priv (s : String) : Name := mkPrivateName env (pub.str s)
  -- the statement `PartOK S G g`, unfolded once: `∃ cells, ∃ ds, A ∧ B ∧ C`
  let info ← getConstInfo ``RiffordN6.Ck.PartOK
  let stmt := mkApp3 (mkConst ``RiffordN6.Ck.PartOK) S G (natE g)
  let body := (info.instantiateValueLevelParams! []).beta #[S, G, natE g]
  let b ← IO.FS.readBinFile path
  let mut p := 0
  let (magic, p1) := leb b p; p := p1
  if magic != 0x4e36 then throwError "bad magic"
  let (nv, p2) := leb b p; p := p2
  let (cells, p3) := parseCells b p nv; p := p3
  let cellsN := priv "cells"
  liftCoreM <| addList cellsN cellT cells false 512
  let cellsE := mkConst cellsN
  let qd := body.appArg!.beta #[cellsE]          -- `∃ ds, A ∧ B ∧ C`
  let (ns, q) := leb b p; p := q
  let lnT := listT (mkConst ``Nat)
  let mut dsE : Array Expr := #[]
  let mut tot : Nat := 0
  for k in [0:ns] do
    let (len, q) := leb b p; p := q
    let (_ntok, q) := leb b p; p := q
    let stop := p + len
    let mut xs : Array Expr := #[]
    let mut r := p
    while r < stop do
      let (v, r') := leb b r; r := r'
      xs := xs.push (natE v)
    let dn := priv s!"d{k}"
    liftCoreM <| addList dn (mkConst ``Nat) xs false
    dsE := dsE.push (mkConst dn)
    p := stop
  let dsN := priv "ds"
  liftCoreM <| addDef dsN (listT lnT) (listE lnT dsE (nilE lnT)) false
  let abc := qd.appArg!.beta #[mkConst dsN]      -- `A ∧ B ∧ C`
  let A := abc.appFn!.appArg!
  let bc := abc.appArg!
  let B := bc.appFn!.appArg!
  let C := bc.appArg!
  -- A = AllOk S G gme cells 0 ds; take `gme` from it so every type below is syntactically A's
  let gme := A.getAppArgs[2]!
  let chk (k : Nat) : Expr :=
    eqE (mkConst ``Bool) (mkApp6 (mkConst ``RiffordN6.Ck.chkSlice) S G gme cellsE (natE k) dsE[k]!) (mkConst ``Bool.true)
  for k in [0:ns] do
    let t0 ← IO.monoMsNow
    liftCoreM <| addThm (priv s!"ok{k}") (chk k) (reflE (mkConst ``Bool) (mkConst ``Bool.true))
    let t1 ← IO.monoMsNow
    tot := tot + (t1 - t0)
  logInfo m!"part {pub}: {ns} slices, kernel total {tot} ms"
  -- AllOk S G gme cells k [d_k, …] proofs from the back
  let allOk (k : Nat) (tl : Expr) : Expr :=
    mkApp6 (mkConst ``RiffordN6.Ck.AllOk) S G gme cellsE (natE k) tl
  let mut tails : Array Expr := #[nilE lnT]
  for k in (List.range ns).reverse do
    tails := tails.push (mkApp3 (mkConst ``List.cons [0]) lnT dsE[k]! tails.back!)
  tails := tails.reverse
  let mut pf : Expr := mkConst ``True.intro
  for k in (List.range ns).reverse do
    pf := mkApp4 (mkConst ``And.intro) (chk k) (allOk (k+1) tails[k+1]!) (mkConst (priv s!"ok{k}")) pf
  let allN := priv "all"
  liftCoreM <| addThm allN (allOk 0 (mkConst dsN)) pf
  let lenN := priv "len"
  liftCoreM <| addThm lenN B (reflE (mkConst ``Nat) (natE ns))
  let c0N := priv "c0"
  -- `nthO cells 0 = nthO G g` by `Eq.refl (nthO G g)` (kernel evaluation of both sides)
  liftCoreM <| addThm c0N C (reflE C.getAppArgs[0]! C.appArg!)
  let andBC := mkApp4 (mkConst ``And.intro) B C (mkConst lenN) (mkConst c0N)
  let andABC := mkApp4 (mkConst ``And.intro) A (mkApp2 (mkConst ``And) B C) (mkConst allN) andBC
  let exDs := mkApp4 (mkConst ``Exists.intro [1]) (listT lnT) qd.appArg! (mkConst dsN) andABC
  let exCells := mkApp4 (mkConst ``Exists.intro [1]) cellsT body.appArg! cellsE exDs
  liftCoreM <| addThm pub stmt exCells

syntax (name := n6eparts) "n6e_parts " ident ident ident ident num : command

@[command_elab n6eparts] def elabParts : CommandElab := fun stx => do
  let nm := stx[1].getId
  let S := mkConst (← liftCoreM <| realizeGlobalConstNoOverload stx[2])
  let G := mkConst (← liftCoreM <| realizeGlobalConstNoOverload stx[3])
  let pfx := stx[4].getId
  let n := stx[5].isNatLit?.get!
  let base := match pfx with | .str p s => (p, s) | _ => (Name.anonymous, "p")
  let partOK (g : Nat) : Expr := mkApp3 (mkConst ``RiffordN6.Ck.PartOK) S G (natE g)
  let from_ (k g : Nat) : Expr := mkApp4 (mkConst ``RiffordN6.Ck.PartsFrom) S G (natE k) (natE g)
  let mut pf : Expr := mkConst ``True.intro
  for g in (List.range n).reverse do
    let pg := mkConst (base.1.str s!"{base.2}{g}")
    pf := mkApp4 (mkConst ``And.intro) (partOK g) (from_ (n - g - 1) (g + 1)) pg pf
  liftCoreM <| addThm nm (from_ n 0) pf

end RiffordN6.LoadE
