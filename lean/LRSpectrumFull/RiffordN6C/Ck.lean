module

/-!
# `N₆` certificate checker (seat N6L-C), kernel evaluation, no imports

**Forms.** An affine form at scale 8 has integer coefficients `f t` at positions `t` (`t = 0` constant,
`t = i - 1` for `ρ_i`, phase mode `t = n - 1 + i - 1` for `y_i`; FORMAT.md section 1). The checker
stores a form *packed*: `⟨p, q, c⟩` with `p = Σ p_t 2^{256 t}`, `q = Σ q_t 2^{256 t}`, `f t = p_t - q_t`,
all digits `≤ c` (`Pf`). Sums, differences and natural multiples are Nat operations on `p`, `q`, `c`.

**Facts.** A certificate of "`g ≥ 0` on the cell `rows`" is `tag d n (i μ)ⁿ` (naturals): with
`e = d·g' - Σ μ rows[i]` (`g' = g` for tag `0`, `g' = -1` for tag `1`, an empty cell), `d ≥ 1`, the
digit bound of `e` below `2^256`, no digit at positions `≥ L`, and the box rule
`e₀ + Σ_{t ≥ 1} min(e_t, 0) ≥ 0`.

**Tree** (binary, pointwise sound): `0 h T₁ T₂` split by the form `h` (child `-h ≥ 0`, continuation
`h ≥ 0`); `1 W` leaf (witness record + sandwich data); `2 C` empty cell; `3 k` hole: the cell equals
local cell `k > me`; `4 k` hole: the cell equals global cell `k`. Soundness: `CkSound.lean`.
-/

@[expose] public section
noncomputable section

namespace RiffordN6.Ck

/-! ## Packed forms -/

structure Pf where
  p : Nat
  q : Nat
  c : Nat

/-- Field width `2^256`. -/
def W : Nat := 115792089237316195423570985008687907853269984665640564039457584007913129639936

def unitP (pos : Nat) : Int → Pf
  | .ofNat a => ⟨Nat.shiftLeft a (Nat.mul 256 pos), 0, a⟩
  | .negSucc a => ⟨0, Nat.shiftLeft (Nat.succ a) (Nat.mul 256 pos), Nat.succ a⟩

def zeroP : Pf := ⟨0, 0, 0⟩
def addP (x y : Pf) : Pf := ⟨Nat.add x.p y.p, Nat.add x.q y.q, Nat.add x.c y.c⟩
def negP (x : Pf) : Pf := ⟨x.q, x.p, x.c⟩
def subP (x y : Pf) : Pf := ⟨Nat.add x.p y.q, Nat.add x.q y.p, Nat.add x.c y.c⟩
def smulP (a : Nat) (x : Pf) : Pf := ⟨Nat.mul a x.p, Nat.mul a x.q, Nat.mul a x.c⟩
/-- `x - a·y` -/
def submP (x : Pf) (a : Nat) (y : Pf) : Pf :=
  ⟨Nat.add x.p (Nat.mul a y.q), Nat.add x.q (Nat.mul a y.p), Nat.add x.c (Nat.mul a y.c)⟩

def digit (x t : Nat) : Nat := Nat.mod (Nat.shiftRight x (Nat.mul 256 t)) W

/-- `Σ_{t = s}^{s+k-1} (q_t ∸ p_t)` -/
def negDig (e : Pf) (k : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ ih s => Nat.add (Nat.sub (digit e.q s) (digit e.p s)) (ih (Nat.succ s))) k

/-- The box rule on `e`, positions `< L`. -/
def boxOK (L : Nat) (e : Pf) : Bool :=
  Nat.blt e.c W && Nat.beq (Nat.shiftRight e.p (Nat.mul 256 L)) 0 &&
    Nat.beq (Nat.shiftRight e.q (Nat.mul 256 L)) 0 &&
    Nat.ble (Nat.add (digit e.q 0) (negDig e (Nat.sub L 1) 1)) (digit e.p 0)

def zz (z : Nat) : Int := cond (Nat.beq (Nat.mod z 2) 0) (Int.ofNat (Nat.div z 2)) (Int.negSucc (Nat.div z 2))

/-- Pack an integer coefficient list (positions `t, t+1, …`). -/
def packFrom (l : List Int) : Nat → Pf :=
  List.rec (motive := fun _ => Nat → Pf) (fun _ => zeroP)
    (fun a _ ih t => addP (unitP t a) (ih (Nat.succ t))) l

def packRow (l : List Int) : Pf := packFrom l 0

def nth (l : List Pf) : Nat → Pf :=
  List.rec (motive := fun _ => Nat → Pf) (fun _ => zeroP)
    (fun f _ ih n => Nat.casesOn (motive := fun _ => Pf) n f (fun n' => ih n')) l

def nthC : List (List (List Int)) → Nat → List (List Int)
  | [], _ => []
  | f :: _, 0 => f
  | _ :: l, n+1 => nthC l n

def nthN : List Nat → Nat → Nat
  | [], _ => 1
  | f :: _, 0 => f
  | _ :: l, n+1 => nthN l n

def eqP (x y : Pf) : Bool := Nat.beq x.p y.p && Nat.beq x.q y.q && Nat.beq x.c y.c

def eqRows : List Pf → List Pf → Bool
  | [], [] => true
  | a :: f, b :: g => eqP a b && eqRows f g
  | _, _ => false

/-! ## Facts -/

/-- Subtract `Σ μ rows[i]` from `acc`, reading `n` pairs `(i, μ)`. -/
def combo (rows : List Pf) (n : Nat) : Pf → List Nat → Option (Pf × List Nat) :=
  Nat.rec (motive := fun _ => Pf → List Nat → Option (Pf × List Nat)) (fun acc s => some (acc, s))
    (fun _ ih acc s => List.casesOn (motive := fun _ => Option (Pf × List Nat)) s none
      (fun i s1 => List.casesOn (motive := fun _ => Option (Pf × List Nat)) s1 none
        (fun m s2 => ih (submP acc m (nth rows i)) s2))) n

def minusOne : Pf := ⟨0, 1, 1⟩

def target (g : Pf) : Nat → Pf
  | 0 => g
  | _ => minusOne

/-- One certificate of `g ≥ 0` on the cell `rows` (positions `< L`). -/
def fact (L : Nat) (rows : List Pf) (g : Pf) : List Nat → Option (List Nat)
  | t :: d :: n :: s =>
    match combo rows n (smulP d (target g t)) s with
    | none => none
    | some (e, s') => cond (Nat.ble 1 d && boxOK L e) (some s') none
  | _ => none

/-- Thread the stream through `p a` for every `a ∈ l`. -/
def allS {α : Type} (p : α → List Nat → Option (List Nat)) (l : List α) : List Nat → Option (List Nat) :=
  List.rec (motive := fun _ => List Nat → Option (List Nat)) (fun s => some s)
    (fun a _ ih s => Option.casesOn (motive := fun _ => Option (List Nat)) (p a s) none (fun s' => ih s')) l

/-! ## Statements -/

structure Stmt where
  unit : Bool
  n : Nat
  /-- `(dilation, 8A, 8B)` -/
  wins : List (Nat × Int × Int)

/-- Number of positions: `nv + 1`. -/
def Stmt.L (S : Stmt) : Nat := cond S.unit S.n (Nat.sub (Nat.mul 2 S.n) 1)

def getW : List (Nat × Int × Int) → Nat → Option (Nat × Int × Int)
  | [], _ => none
  | w :: _, 0 => some w
  | _ :: l, n+1 => getW l n

/-- The certified list table (`Main.listTable`, `certified2.tab`): `(f, entries)`. -/
def table : List (Nat × List (Nat × Int)) :=
  [(4, [(1,0),(2,0)]), (4, [(1,0),(3,0)]), (4, [(2,0),(3,0)]), (4, [(1,0),(2,0),(3,0)]),
   (5, [(1,0),(2,0),(3,0),(5,0)]), (5, [(1,0),(2,0),(4,0),(5,0)]), (5, [(2,0),(3,0),(4,0),(5,0)]),
   (5, [(1,0),(2,0),(3,0),(4,0),(5,0)]),
   (5, [(1,-1),(2,-1),(3,-1),(5,-1)]), (5, [(1,-1),(2,-1),(4,-1),(5,-1)]),
   (5, [(2,-1),(3,-1),(4,-1),(5,-1)]),
   (4, [(1,-1),(2,-1)]), (4, [(1,-1),(3,-1)]), (4, [(2,-1),(3,-1)]), (4, [(1,-1),(2,-1),(3,-1)]),
   (4, [(1,0),(1,1)]), (4, [(1,0),(1,2)]), (4, [(1,0),(1,3)]), (4, [(1,0),(1,4)]), (4, [(1,0),(1,6)]),
   (4, [(1,0),(2,-5)]), (4, [(1,0),(2,-4)]), (4, [(1,0),(2,-3)]), (4, [(1,0),(2,-2)]),
   (4, [(1,0),(2,-1)]), (4, [(1,0),(2,1)]), (4, [(1,0),(2,2)]), (4, [(1,0),(2,3)]),
   (4, [(1,0),(2,4)]), (4, [(1,0),(2,5)]), (4, [(1,0),(2,6)]),
   (4, [(1,0),(3,-5)]), (4, [(1,0),(3,-4)]), (4, [(1,0),(3,-3)]), (4, [(1,0),(3,-2)]),
   (4, [(1,0),(3,-1)]), (4, [(1,0),(3,1)]), (4, [(1,0),(3,2)]), (4, [(1,0),(3,3)]),
   (4, [(1,0),(3,4)]), (4, [(1,0),(3,5)]),
   (4, [(2,0),(3,-2)]), (4, [(2,0),(3,-1)]), (4, [(2,0),(3,1)]),
   (4, [(2,0),(2,1)]), (4, [(2,0),(2,2)]), (4, [(2,0),(2,3)]),
   (4, [(3,0),(3,1)]), (4, [(3,0),(3,2)]), (4, [(3,0),(3,3)])]

def getL : List (Nat × List (Nat × Int)) → Nat → Option (Nat × List (Nat × Int))
  | [], _ => none
  | w :: _, 0 => some w
  | _ :: l, n+1 => getL l n

/-- `c ρ_i - 8 j y_i` (unit mode: `c ρ_i`). -/
def runP (S : Stmt) (j i : Nat) (c : Int) : Pf :=
  cond S.unit (unitP (Nat.sub i 1) c)
    (addP (unitP (Nat.sub i 1) c) (unitP (Nat.add (Nat.sub S.n 1) (Nat.sub i 1)) (Int.neg (Int.ofNat (Nat.mul 8 j)))))

def readInts : Nat → List Nat → Option (List Int × List Nat)
  | 0, s => some ([], s)
  | k+1, z :: s =>
    match readInts k s with
    | none => none
    | some (l, s') => some (zz z :: l, s')
  | _+1, [] => none

/-- `8 m + c` -/
def g8 (m : Int) (c : Int) : Int := Int.add (Int.mul 8 m) c

/-- Gap ends `(8 m + c) ρ_i - 8 j y_i` of the tracked runners `i, i+1, …`. -/
def endsP (S : Stmt) (j : Nat) (c : Int) : Nat → List Int → List Pf
  | _, [] => []
  | i, m :: ms => runP S j i (g8 m c) :: endsP S j c (i+1) ms

def rng (a : Nat) : Nat → List Nat
  | 0 => []
  | c+1 => a :: rng (a+1) c

/-- Lemma M jump: `J = Σ 2 n_g ρ_g`, digits of `bid` base 4 in `{1,2,3}`. -/
def jumpM : Nat → List Nat → Option (Pf × List (Nat × Nat))
  | bid, [] => cond (Nat.beq bid 0) (some (zeroP, [])) none
  | bid, g :: gs =>
    cond (Nat.beq (Nat.mod bid 4) 0) none
      (match jumpM (Nat.div bid 4) gs with
       | none => none
       | some (J, l) => some (addP (unitP (Nat.sub g 1) (Int.ofNat (Nat.mul 2 (Nat.mod bid 4)))) J, (g, Nat.mod bid 4) :: l))

def valM (J : Pf) : List (Nat × Nat) → List Pf
  | [] => []
  | (g, d) :: l => subP (unitP (Nat.sub g 1) (Int.ofNat (Nat.mul 8 d))) J :: valM J l

/-- Nested cascade: `L(g :: gs) = 2 L(gs) + 2 ρ_g`, validity `6 ρ_g - L(gs)`. -/
def cascP : List Nat → Pf × List Pf
  | [] => (zeroP, [])
  | g :: gs =>
    match cascP gs with
    | (L, vs) => (addP (smulP 2 L) (unitP (Nat.sub g 1) 2), subP (unitP (Nat.sub g 1) 6) L :: vs)

def jumpData (bid : Nat) (G : List Nat) : Option (Pf × List Pf) :=
  cond (Nat.beq bid 0) (some (cascP G))
    (match jumpM bid G with
     | none => none
     | some (J, l) => some (J, valM J l))

/-! ## Sandwich -/

/-- Ends whose flag is `0`. -/
def keep : List Pf → List Nat → List Pf
  | e :: es, 0 :: fs => e :: keep es fs
  | _ :: es, _ :: fs => keep es fs
  | _, _ => []

def lenEq : List Pf → List Nat → Bool
  | [], [] => true
  | _ :: a, _ :: b => lenEq a b
  | _, _ => false

/-- Dominance certificates: flag `p+1` means the end is dominated by end `p` (whose flag is `0`):
`maxi`: `ends[p] - e ≥ 0` (lower ends), else `e - ends[p] ≥ 0` (upper ends). -/
def domB (L : Nat) (rows : List Pf) (maxi : Bool) (all : List Pf) (flags : List Nat) :
    List Pf → List Nat → List Nat → Option (List Nat)
  | [], [], s => some s
  | _ :: es, 0 :: fs, s => domB L rows maxi all flags es fs s
  | e :: es, (p+1) :: fs, s =>
    cond (Nat.beq (nthN flags p) 0)
      (match fact L rows (cond maxi (subP (nth all p) e) (subP e (nth all p))) s with
       | none => none
       | some s' => domB L rows maxi all flags es fs s')
      none
  | _, _, _ => none

def readNat : Nat → List Nat → Option (List Nat × List Nat)
  | 0, s => some ([], s)
  | k+1, a :: s =>
    match readNat k s with
    | none => none
    | some (l, s') => some (a :: l, s')
  | _+1, [] => none

/-- Read the flags of a block of ends and check its dominance certificates; returns the kept ends. -/
def block (L : Nat) (rows : List Pf) (maxi : Bool) (ends : List Pf) (s : List Nat) :
    Option (List Pf × List Nat) :=
  match readNat ends.length s with
  | none => none
  | some (fl, s1) =>
    match domB L rows maxi ends fl ends fl s1 with
    | none => none
    | some s2 => cond (lenEq ends fl) (some (keep ends fl, s2)) none

/-! ## Witnesses -/

/-- Kind 0 (Lemma P): `bid k w m₂..m_{k+1}`, lower block, upper block, validity certificates,
pair certificates (kept lower × kept upper). -/
def leaf0 (S : Stmt) (rows : List Pf) : List Nat → Option (List Nat)
  | bid :: k :: w :: s =>
    cond (Nat.ble k (Nat.sub S.n 1))
    (match getW S.wins w, readInts k s, jumpData bid (rng (k+2) (Nat.sub (Nat.sub S.n 1) k)) with
     | some (j, A, B), some (ms, s1), some (J, vs) =>
       match block S.L rows true (unitP 0 A :: endsP S j 1 2 ms) s1 with
       | none => none
       | some (los, s2) =>
         match block S.L rows false (unitP 0 B :: endsP S j 7 2 ms) s2 with
         | none => none
         | some (ups, s3) =>
           match allS (fact S.L rows) vs s3 with
           | none => none
           | some s4 => allS (fun lo => allS (fun up => fact S.L rows (subP (subP up lo) J)) ups) los s4
     | _, _, _ => none)
    none
  | _ => none

/-- `8 κ + c` as an integer. -/
def k8 (κ : Int) (c : Int) : Int := Int.add (Int.mul 8 κ) c

/-- One entry of a kind-2 record: window, gap indices, both blocks. Returns `(j, kept lows,
kept ups)`. -/
def ent2 (S : Stmt) (rows : List Pf) (k c : Nat) (e : Nat × Int) :
    List Nat → Option ((Nat × List Pf × List Pf) × List Nat)
  | w :: s =>
    match getW S.wins w, readInts k s with
    | some (jw, A, B), some (ms, s1) =>
      cond (S.unit || Nat.beq jw e.1)
        (match block S.L rows true ((unitP 0 A :: endsP S e.1 1 2 ms).map
              (fun f => subP f (unitP (Nat.sub c 1) (k8 e.2 1)))) s1 with
         | none => none
         | some (los, s2) =>
           match block S.L rows false ((unitP 0 B :: endsP S e.1 7 2 ms).map
              (fun f => subP f (unitP (Nat.sub c 1) (k8 e.2 7)))) s2 with
           | none => none
           | some (ups, s3) => some ((e.1, los, ups), s3))
        none
    | _, _ => none
  | _ => none

def ents2 (S : Stmt) (rows : List Pf) (k c : Nat) :
    List (Nat × Int) → List Nat → Option (List (Nat × List Pf × List Pf) × List Nat)
  | [], s => some ([], s)
  | e :: es, s =>
    match ent2 S rows k c e s with
    | none => none
    | some (r, s1) =>
      match ents2 S rows k c es s1 with
      | none => none
      | some (rs, s2) => some (r :: rs, s2)

/-- `(j, form)` pairs of all kept ends of one side. -/
def tagJ : List (Nat × List Pf × List Pf) → Bool → List (Nat × Pf)
  | [], _ => []
  | (j, los, ups) :: r, lo => (cond lo los ups).map (fun f => (j, f)) ++ tagJ r lo

/-- The kind-2 pair facet `jl·up - ju·lo - 8 ju jl ρ_c`. -/
def pair2 (c : Nat) (u lo : Nat × Pf) : Pf :=
  subP (subP (smulP lo.1 u.2) (smulP u.1 lo.2)) (unitP (Nat.sub c 1) (Int.ofNat (Nat.mul 8 (Nat.mul u.1 lo.1))))

/-- Kind 2 (Lemma ICW): `lid`, then per entry `w m… lowblock upblock`, then the pair
certificates (kept upper (outer) × kept lower). -/
def leaf2 (S : Stmt) (rows : List Pf) : List Nat → Option (List Nat)
  | lid :: s =>
    match getL table lid with
    | none => none
    | some (f, l) =>
      cond (Nat.ble (f + 1) S.n)
        (match ents2 S rows (Nat.sub (Nat.sub S.n 1) f) (Nat.sub (Nat.add S.n 1) f) l s with
         | none => none
         | some (rs, s1) =>
           allS (fun u => allS (fun lo => fact S.L rows (pair2 (Nat.sub (Nat.add S.n 1) f) u lo))
              (tagJ rs true)) (tagJ rs false) s1)
        none
  | _ => none

/-- Facets of one kind-3 entry: per tracked runner `lo - L_i`, `U_i - hi`, then `lo - A`, `B - hi`. -/
def facets3 (S : Stmt) (j : Nat) (lo hi : Pf) (A B : Int) : Nat → List Int → List Pf
  | _, [] => [subP lo (unitP 0 A), subP (unitP 0 B) hi]
  | i, m :: ms => subP lo (runP S j i (g8 m 1)) :: subP (runP S j i (g8 m 7)) hi ::
      facets3 S j lo hi A B (i+1) ms

/-- `M_e = j N + κ` -/
def me3 (j : Nat) (N κ : Int) : Int := Int.add (Int.mul (Int.ofNat j) N) κ

/-- One kind-3 entry: `w m…` then the certificates of its facets. -/
def ent3 (S : Stmt) (rows : List Pf) (k c : Nat) (N : Int) (e : Nat × Int) : List Nat → Option (List Nat)
  | w :: s =>
    match getW S.wins w, readInts k s with
    | some (jw, A, B), some (ms, s1) =>
      cond (S.unit || Nat.beq jw e.1)
        (allS (fact S.L rows) (facets3 S e.1 (runP S e.1 c (g8 (me3 e.1 N e.2) 1))
          (runP S e.1 c (g8 (me3 e.1 N e.2) 7)) A B 2 ms) s1)
        none
    | _, _ => none
  | _ => none

/-- Kind 3 (Lemma CW): `lid N`, then per entry `w m… certificates`. -/
def leaf3 (S : Stmt) (rows : List Pf) : List Nat → Option (List Nat)
  | lid :: nz :: s =>
    match getL table lid with
    | none => none
    | some (f, l) =>
      cond (Nat.ble (f + 1) S.n)
        (allS (ent3 S rows (Nat.sub (Nat.sub S.n 1) f) (Nat.sub (Nat.add S.n 1) f) (zz nz)) l s) none
  | _ => none

def leaf (S : Stmt) (rows : List Pf) : List Nat → Option (List Nat)
  | 0 :: s => leaf0 S rows s
  | 2 :: s => leaf2 S rows s
  | 3 :: s => leaf3 S rows s
  | _ => none

/-! ## Tree -/

def packCell (c : List (List Int)) : List Pf := c.map packRow

/-- `some l[k]`, or `none` out of range. -/
def nthO : List (List (List Int)) → Nat → Option (List (List Int))
  | [], _ => none
  | f :: _, 0 => some f
  | _ :: l, n+1 => nthO l n

/-- The hole test: `rows` is exactly the packed cell `k` (which must exist). -/
def holeEq (rows : List Pf) : Option (List (List Int)) → Bool
  | none => false
  | some c => eqRows rows (packCell c)

/-- `gme`: global holes must point at global cells `k ≥ gme` (well-founded assembly). -/
def tree (S : Stmt) (gcells : List (List (List Int))) (gme : Nat) (cells : List (List (List Int))) (me : Nat) :
    Nat → List Pf → List Nat → Option (List Nat)
  | 0, _, _ => none
  | fuel+1, rows, 0 :: s =>
    match readInts S.L s with
    | none => none
    | some (h, s1) =>
      match tree S gcells gme cells me fuel (negP (packRow h) :: rows) s1 with
      | none => none
      | some s2 => tree S gcells gme cells me fuel (packRow h :: rows) s2
  | _+1, rows, 1 :: nu :: s =>
    match readNat nu s with
    | none => none
    | some (ix, s1) => leaf S (ix.map (nth rows)) s1
  | _+1, rows, 2 :: s => fact S.L rows minusOne s
  | _+1, rows, 3 :: k :: s => cond (Nat.blt me k && holeEq rows (nthO cells k)) (some s) none
  | _+1, rows, 4 :: k :: s => cond (Nat.ble gme k && holeEq rows (nthO gcells k)) (some s) none
  | _+1, _, _ => none

/-- Slice `me` of a bundle: its tree covers local cell `me`. -/
def chkSlice (S : Stmt) (gcells : List (List (List Int))) (gme : Nat) (cells : List (List (List Int))) (me : Nat)
    (d : List Nat) : Bool :=
  match tree S gcells gme cells me 1048576 (packCell (nthC cells me)) d with
  | some [] => true
  | _ => false

/-- All slices `me, me+1, …` of a bundle (one per list element). -/
def AllOk (S : Stmt) (gcells : List (List (List Int))) (gme : Nat) (cells : List (List (List Int)))
    (me : Nat) (ds : List (List Nat)) : Prop :=
  List.rec (motive := fun _ => Nat → Prop) (fun _ => True)
    (fun d _ ih k => chkSlice S gcells gme cells k d = true ∧ ih (Nat.succ k)) ds me

/-! ## The statements -/

/-- Windows `[κ + 1/8, κ + 7/8]` of dilation `j`, scaled by 8. -/
def wl : List (Nat × Int) → List (Nat × Int × Int)
  | [] => []
  | (j, k) :: l => (j, k8 k 1, k8 k 7) :: wl l

def W3 : List (Nat × Int) :=
  [(1,0), (2,0), (3,0), (4,0), (5,-1), (1,1), (2,1), (3,1), (4,1), (2,-1), (3,-1), (4,-1)]
def W2 : List (Nat × Int) :=
  [(1,0), (2,0), (3,0), (4,-1), (7,0), (8,0), (1,1), (2,1), (3,1), (6,1), (7,1), (5,3), (5,4),
   (2,-1), (3,-1), (7,-1), (8,-1)]

def stU : Stmt := ⟨true, 7, [(0, 1, 7), (0, 9, 15)]⟩
def stP1 : Stmt := ⟨false, 6, wl W3⟩
def stP2a : Stmt := ⟨false, 6, wl W2⟩
def stList (f : Nat) (l : List (Nat × Int)) : Stmt := ⟨false, f, wl l⟩
def stL1a : Stmt := stList 4 [(1,0), (2,0)]

def noCells : List (List (List Int)) := []

end RiffordN6.Ck
end
end
