module

public import LRSpectrumFull.RiffordN6C.SoundE
public import LRSpectrumFull.RiffordN6.Main

@[expose] public section


/-!
# Soundness of the `N₆` checker, part F: from covered root cells to the search statements

`baseRows S` are the root rows of FORMAT.md / n6check `base_root` (box, sorted `ρ`, `y_i ≤ ρ_i`), as
integer lists of length `nv + 1`. A covered cell whose rows are root rows (or the statement's extra
row) gives `U_stmt`, `P1_stmt`, `P2a_stmt`, `StSearch`: `U_of_cov`, `P1_of_cov`, `P2a_of_cov`,
`list_of_cov`.
-/

namespace RiffordN6.Ck

open Finset CoveringAtInfinity Set

/-! ## Root rows -/

def sg (a : Nat) (c : Int) : Nat → Int := fun t => if t = a then c else 0

def mkRow (nv : Nat) (f : Nat → Int) : List Int := (List.range (nv + 1)).map f

def baseRows (S : Stmt) : List (List Int) :=
  ((List.range (S.L - 1)).flatMap (fun v =>
    [mkRow (S.L - 1) (sg (1 + v) 8), mkRow (S.L - 1) (fun t => sg 0 8 t + sg (1 + v) (-8) t)])) ++
  ((List.range (S.n - 2)).map (fun i => mkRow (S.L - 1) (fun t => sg (1 + i) 8 t + sg (2 + i) (-8) t))) ++
  (if S.unit then [] else
    (List.range (S.n - 1)).map (fun i => mkRow (S.L - 1) (fun t => sg (1 + i) 8 t + sg (S.n + i) (-8) t)))

/-- `47 ρ₂ ≥ 7` (scale 8). -/
def extraU : List Int := mkRow 6 (fun t => sg 0 (-56) t + sg 1 376 t)
/-- `89 ρ₂ ≥ 9` (scale 8). -/
def extraP : List Int := mkRow 10 (fun t => sg 0 (-72) t + sg 1 712 t)

lemma rep_congr {f : Pf} {v u : Nat → ℤ} (h : Rep f v) (e : ∀ t, v t = u t) : Rep f u :=
  fun hc => ⟨(h hc).1, fun t => ((h hc).2 t).trans (e t)⟩

lemma rep_packFrom : ∀ (l : List Int) (s : Nat),
    Rep (packFrom l s) (fun t => if s ≤ t then l.getD (t - s) 0 else 0) := by
  intro l
  induction l with
  | nil => intro s; exact rep_congr rep_zero (fun t => by simp)
  | cons a l ih =>
    intro s
    refine rep_congr (rep_add (rep_unit s a) (ih (s+1))) (fun t => ?_)
    rcases lt_trichotomy t s with h | rfl | h
    · simp [show ¬ t = s by omega, show ¬ s ≤ t by omega, show ¬ s + 1 ≤ t by omega]
    · simp
    · rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), zero_add]
      obtain ⟨d, rfl⟩ : ∃ d, t = s + 1 + d := ⟨t - s - 1, by omega⟩
      rw [show s + 1 + d - s = d + 1 by omega, show s + 1 + d - (s + 1) = d by omega]
      simp

lemma ev_mkRow {L : Nat} (hL : 1 ≤ L) (f : Nat → Int) (x : Nat → ℝ)
    (hc : (packRow (mkRow (L - 1) f)).c < W) :
    ev L (cf (packRow (mkRow (L - 1) f))) x = ev L f x := by
  have E := (rep_packFrom (mkRow (L - 1) f) 0).cf_eq hc
  rw [show packRow (mkRow (L - 1) f) = packFrom (mkRow (L - 1) f) 0 from rfl, E]
  unfold ev
  refine Finset.sum_congr rfl (fun t ht => ?_)
  have ht' : t < L := Finset.mem_range.1 ht
  simp [mkRow, List.getD_eq_getElem?_getD, show t < L - 1 + 1 by omega]

lemma ev_sg {L a : Nat} (c : Int) (x : Nat → ℝ) (h : a < L) : ev L (sg a c) x = c * x a :=
  ev_single L a c x h

lemma ev_sg2 {L a b : Nat} (c d : Int) (x : Nat → ℝ) (ha : a < L) (hb : b < L) :
    ev L (fun t => sg a c t + sg b d t) x = c * x a + d * x b := by
  rw [ev_add, ev_sg c x ha, ev_sg d x hb]

/-! ## The point of a configuration -/

noncomputable def ext {m : Nat} (w : Fin m → ℝ) (d : ℝ) (i : Nat) : ℝ := if h : i < m then w ⟨i, h⟩ else d

/-- `x₀ = 1`, `ρ_{i} = 1/w_{i-2}` at `i-1`, `y_i = X_{i-2}/w_{i-2}` at `n-1+i-1`. -/
noncomputable def pt (S : Stmt) (w X : Fin (S.n - 1) → ℝ) (t : Nat) : ℝ :=
  if t = 0 then 1 else if t < S.n then 1 / ext w 1 (t - 1)
  else if t < 2 * S.n - 1 then ext X 0 (t - S.n) / ext w 1 (t - S.n) else 0

section point
variable {S : Stmt} {w X : Fin (S.n - 1) → ℝ}

lemma pt_rho (hn : 2 ≤ S.n) (i : Fin (S.n - 1)) : rho (pt S w X) (i.1 + 2) = 1 / w i := by
  simp only [rho, pt, ext]
  rw [if_neg (by omega), if_pos (by omega), dif_pos (by omega)]
  congr 2

lemma pt_yv (hn : 2 ≤ S.n) (hu : S.unit = false) (i : Fin (S.n - 1)) :
    yv S (pt S w X) (i.1 + 2) = X i / w i := by
  simp only [yv, hu, Bool.false_eq_true, if_false, pt, ext]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
  congr 1 <;> congr 1 <;> exact Fin.ext (by simp only [Fin.val_mk]; omega)

lemma ext_ge {m : Nat} {v : Fin m → ℝ} {d : ℝ} (hv : ∀ i, d ≤ v i) (i : Nat) : d ≤ ext v d i := by
  unfold ext; split_ifs <;> simp [hv]

lemma ext_le {m : Nat} {v : Fin m → ℝ} {d : ℝ} (hv : ∀ i, v i ≤ d) (i : Nat) : ext v d i ≤ d := by
  unfold ext; split_ifs <;> simp [hv]

lemma dom_pt (hn : 2 ≤ S.n) (hw : Monotone w) (h1 : ∀ i, 1 ≤ w i) (hX : ∀ i, 0 ≤ X i ∧ X i ≤ 1) :
    Dom S (pt S w X) := by
  have we := ext_ge (v := w) (d := 1) h1
  have X0 := ext_ge (v := X) (d := 0) (fun i => (hX i).1)
  have X1 : ∀ i, ext X 0 i ≤ 1 := fun i => by unfold ext; split_ifs <;> simp [(hX _).2]
  refine ⟨hn, ⟨by simp [pt], fun t ht ht' => ?_⟩, fun i hi hi' => ?_, fun i hi hi' => ?_⟩
  · have hw1 := we (t - 1); have hw2 := we (t - S.n)
    have hx1 := X0 (t - S.n); have hx2 := X1 (t - S.n)
    simp only [pt]
    rw [if_neg (by omega)]
    split_ifs
    · exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact hw1⟩
    · exact ⟨div_nonneg hx1 (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
    · simp
  · have := pt_rho (w := w) (X := X) hn ⟨i - 2, by omega⟩
    simp only [show i - 2 + 2 = i by omega] at this
    rw [this]; have := h1 ⟨i - 2, by omega⟩; positivity
  · have e1 := pt_rho (w := w) (X := X) hn ⟨i - 2, by omega⟩
    have e2 := pt_rho (w := w) (X := X) hn ⟨i - 1, by omega⟩
    simp only [show i - 2 + 2 = i by omega, show i - 1 + 2 = i + 1 by omega] at e1 e2
    rw [e1, e2]
    have m := hw (show (⟨i - 2, by omega⟩ : Fin (S.n - 1)) ≤ ⟨i - 1, by omega⟩ from Fin.mk_le_mk.2 (by omega))
    have := h1 ⟨i - 2, by omega⟩
    exact one_div_le_one_div_of_le (by linarith) m

lemma base_ok (hn : 2 ≤ S.n) (hw : Monotone w) (h1 : ∀ i, 1 ≤ w i) (hX : ∀ i, 0 ≤ X i ∧ X i ≤ 1) :
    ∀ r ∈ baseRows S, RowSat S.L (pt S w X) (packRow r) := by
  have hD := dom_pt hn hw h1 hX
  have hL := L_ge hn
  have hL1 := L_pos hn
  intro r hr hc
  have hbox := hD.2.1
  simp only [baseRows, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with (⟨v, hv, rfl | rfl⟩ | ⟨i, hi, rfl⟩) | hr
  · rw [ev_mkRow hL1 _ _ hc, ev_sg _ _ (by omega)]
    have := (hbox.2 (1 + v) (by omega) (by omega)).1; push_cast; linarith
  · rw [ev_mkRow hL1 _ _ hc, ev_sg2 _ _ _ (by omega) (by omega), hbox.1]
    have := (hbox.2 (1 + v) (by omega) (by omega)).2; push_cast; linarith
  · rw [ev_mkRow hL1 _ _ hc, ev_sg2 _ _ _ (by omega) (by omega)]
    have := hD.2.2.2 (i + 2) (by omega) (by omega)
    simp only [rho, show i + 2 - 1 = 1 + i by omega, show i + 2 + 1 - 1 = 2 + i by omega] at this
    push_cast; linarith
  · cases hu : S.unit
    · rw [hu] at hr
      simp only [Bool.false_eq_true, if_false, List.mem_map, List.mem_range] at hr
      obtain ⟨i, hi, rfl⟩ := hr
      have hL' : S.L = 2 * S.n - 1 := by rw [L_eq, hu]; simp
      rw [ev_mkRow hL1 _ _ hc, ev_sg2 _ _ _ (by omega) (by omega)]
      have e1 := pt_rho (w := w) (X := X) hn ⟨i, by omega⟩
      have e2 := pt_yv (w := w) (X := X) hn hu ⟨i, by omega⟩
      simp only [rho, yv, hu, Bool.false_eq_true, if_false,
        show i + 2 - 1 = 1 + i by omega, show S.n - 1 + (1 + i) = S.n + i by omega] at e1 e2
      rw [e1, e2]
      have := h1 ⟨i, by omega⟩; have := hX ⟨i, by omega⟩
      push_cast
      rw [div_eq_mul_one_div (X _)]
      nlinarith [show (0:ℝ) < 1 / w ⟨i, by omega⟩ by positivity]
    · rw [hu] at hr; simp at hr

/-- **From a covered root cell to the configuration.** -/
theorem good_of_cov {c : List (List Int)} {ex : List (List Int)} (hn : 2 ≤ S.n)
    (hc : ∀ r ∈ c, r ∈ baseRows S ++ ex) (hcov : Cov S c) (hw : Monotone w) (h1 : ∀ i, 1 ≤ w i)
    (hX : ∀ i, 0 ≤ X i ∧ X i ≤ 1) (hex : ∀ r ∈ ex, RowSat S.L (pt S w X) (packRow r)) :
    ∃ win ∈ S.wins, ∃ s : ℝ, ((win.2.1 : ℤ) : ℝ) / 8 ≤ s ∧ s ≤ ((win.2.2 : ℤ) : ℝ) / 8 ∧
      ∀ i : Fin (S.n - 1), 1/8 ≤ nd ((win.1 : ℝ) * (if S.unit then 0 else X i) + s * w i) := by
  have hD := dom_pt hn hw h1 hX
  obtain ⟨win, hwin, s, hs1, hs2, hg⟩ := hcov _ hD (fun r hr => by
    simp only [packCell, List.mem_map] at hr
    obtain ⟨l, hl, rfl⟩ := hr
    refine ⟨wf_packRow l, ?_⟩
    rcases List.mem_append.1 (hc l hl) with h | h
    · exact base_ok hn hw h1 hX l h
    · exact hex l h)
  refine ⟨win, hwin, s, hs1, hs2, fun i => ?_⟩
  have := hg (i.1 + 2) (by omega) (by omega)
  rw [pt_rho hn] at this
  have hwi := h1 i
  cases hu : S.unit
  · rw [pt_yv hn hu] at this
    simp only [Bool.false_eq_true, if_false]
    convert this using 2
    field_simp
    try ring
  · simp only [yv, hu, if_true, mul_zero, add_zero] at this
    simp only [if_true, mul_zero, zero_add]
    convert this using 2
    field_simp
    try ring

end point

/-! ## The statements -/

lemma wl_mem : ∀ (W : List (Nat × Int)) (win : Nat × Int × Int), win ∈ wl W →
    ∃ e ∈ W, win = (e.1, k8 e.2 1, k8 e.2 7) := by
  intro W
  induction W with
  | nil => intro win h; simp [wl] at h
  | cons e W ih =>
    intro win h
    obtain ⟨j, κ⟩ := e
    simp only [wl, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨(j, κ), List.mem_cons_self .., rfl⟩
    · obtain ⟨e', he', rfl⟩ := ih win h
      exact ⟨e', List.mem_cons_of_mem _ he', rfl⟩

/-- Phase statements `St(f; W)` in the searched form, from a covered cell of `⟨false, n, wl W⟩`. -/
theorem phase_of_cov {n : Nat} (hn : 2 ≤ n) {W : List (Nat × Int)} {c ex : List (List Int)}
    (hc : ∀ r ∈ c, r ∈ baseRows ⟨false, n, wl W⟩ ++ ex) (hcov : Cov ⟨false, n, wl W⟩ c)
    (w X : Fin (n - 1) → ℝ) (hw : Monotone w) (h1 : ∀ i, 1 ≤ w i) (hX : ∀ i, X i ∈ Icc (0:ℝ) 1)
    (hex : ∀ r ∈ ex, RowSat (Stmt.L ⟨false, n, wl W⟩) (pt ⟨false, n, wl W⟩ w X) (packRow r)) :
    ∃ e ∈ W, ∃ τ : ℝ, (e.2:ℝ) + 1/8 ≤ τ ∧ τ ≤ (e.2:ℝ) + 7/8 ∧
      ∀ i, 1/8 ≤ nd ((e.1:ℝ) * X i + τ * w i) := by
  obtain ⟨win, hwin, s, hs1, hs2, hg⟩ := good_of_cov (S := ⟨false, n, wl W⟩) (w := w) (X := X) hn hc hcov hw h1
    (fun i => hX i) hex
  obtain ⟨e, he, rfl⟩ := wl_mem W win hwin
  refine ⟨e, he, s, ?_, ?_, fun i => by simpa using hg i⟩
  · simp only [k8_cast] at hs1; push_cast at hs1; linarith
  · simp only [k8_cast] at hs2; push_cast at hs2; linarith

lemma W3_eq : RiffordN6.W3 = Ck.W3 := rfl
lemma W2_eq : RiffordN6.W2 = Ck.W2 := rfl

lemma extraP_ok {W : List (Nat × Int)} (w X : Fin 5 → ℝ) (h0 : w 0 ≤ 89/9) (hw1 : 1 ≤ w 0) :
    RowSat (Stmt.L ⟨false, 6, wl W⟩) (pt ⟨false, 6, wl W⟩ w X) (packRow extraP) := by
  intro hc
  have hL : Stmt.L ⟨false, 6, wl W⟩ = 11 := rfl
  have hc' : (packRow (mkRow (11 - 1) (fun t => sg 0 (-72) t + sg 1 712 t))).c < Ck.W := hc
  change 0 ≤ ev 11 (cf (packRow (mkRow (11 - 1) (fun t => sg 0 (-72) t + sg 1 712 t)))) (pt ⟨false, 6, wl W⟩ w X)
  rw [ev_mkRow (by norm_num) _ _ hc', ev_sg2 _ _ _ (by norm_num) (by norm_num)]
  have e1 : pt ⟨false, 6, wl W⟩ w X 1 = 1 / w 0 := by
    simp only [pt, ext]; norm_num; try rfl
  have e0 : pt ⟨false, 6, wl W⟩ w X 0 = 1 := by simp [pt]
  rw [e0, e1]
  push_cast
  have : 9 / 89 ≤ 1 / w 0 := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  simp only [one_div] at this ⊢
  linarith

theorem P_of_cov {W : List (Nat × Int)} {c : List (List Int)}
    (hc : ∀ r ∈ c, r ∈ baseRows ⟨false, 6, wl W⟩ ++ [extraP]) (hcov : Cov ⟨false, 6, wl W⟩ c) :
    PhaseStmt W := by
  intro w hw h1 h89 X hX
  exact phase_of_cov (n := 6) (by norm_num) hc hcov w X hw (fun i => le_trans h1 (hw (Fin.zero_le _))) hX
    (fun r hr => by simp at hr; subst hr; exact extraP_ok w X h89 h1)

theorem P1_of_cov {c : List (List Int)} (hc : ∀ r ∈ c, r ∈ baseRows stP1 ++ [extraP]) (hcov : Cov stP1 c) :
    P1_stmt := P_of_cov hc hcov

theorem P2a_of_cov {c : List (List Int)} (hc : ∀ r ∈ c, r ∈ baseRows stP2a ++ [extraP]) (hcov : Cov stP2a c) :
    P2a_stmt := P_of_cov hc hcov

theorem list_of_cov {f : Nat} (hf : 2 ≤ f) {l : List (Nat × Int)} {c : List (List Int)}
    (hc : ∀ r ∈ c, r ∈ baseRows (stList f l)) (hcov : Cov (stList f l) c) : StSearch (f - 1) l := by
  intro w hw h1 X hX
  exact phase_of_cov (n := f) hf (ex := []) (by simpa using hc) hcov w X hw h1 hX (by simp)

theorem U_of_cov {c : List (List Int)} (hc : ∀ r ∈ c, r ∈ baseRows stU ++ [extraU]) (hcov : Cov stU c) :
    U_stmt := by
  intro z hz h1 h47
  have hz1 : ∀ i, 1 ≤ z i := fun i => le_trans h1 (hz (Fin.zero_le _))
  obtain ⟨win, hwin, s, hs1, hs2, hg⟩ := good_of_cov (S := stU) (w := z) (X := fun _ => 0) (by decide) hc hcov
    hz hz1 (fun _ => ⟨le_rfl, zero_le_one⟩) (fun r hr => by
      simp at hr; subst hr
      intro hc
      have hL : stU.L = 7 := rfl
      have hc' : (packRow (mkRow (7 - 1) (fun t => sg 0 (-56) t + sg 1 376 t))).c < W := hc
      change 0 ≤ ev 7 (cf (packRow (mkRow (7 - 1) (fun t => sg 0 (-56) t + sg 1 376 t)))) (pt stU z fun _ => 0)
      rw [ev_mkRow (by norm_num) _ _ hc', ev_sg2 _ _ _ (by norm_num) (by norm_num)]
      have e1 : pt stU z (fun _ => 0) 1 = 1 / z 0 := by
        simp only [pt, ext]; norm_num; try rfl
      have e0 : pt stU z (fun _ => 0) 0 = 1 := by simp [pt]
      rw [e0, e1]
      push_cast
      have : 7 / 47 ≤ 1 / z 0 := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      simp only [one_div] at this ⊢
      linarith)
  simp only [stU, List.mem_cons, List.not_mem_nil, or_false] at hwin
  rcases hwin with rfl | rfl
  · refine ⟨0, by norm_num, s, by norm_num at hs1 ⊢; linarith, by norm_num at hs2 ⊢; linarith, fun i => ?_⟩
    simpa [stU] using hg i
  · refine ⟨1, by norm_num, s, by norm_num at hs1 ⊢; linarith, by norm_num at hs2 ⊢; linarith, fun i => ?_⟩
    simpa [stU] using hg i

/-! ## The list table -/

lemma listTable_eq : listTable = table := rfl

lemma tabOK_of (h : ∀ L ∈ table, StSearch (L.1 - 1) L.2) (S : Stmt) : TabOK S :=
  fun L hL _ => st_of_search (h L hL)

/-- No list fits inside a statement with at most four runners. -/
lemma tabOK_small (S : Stmt) (hn : S.n ≤ 4) : TabOK S := by
  intro L hL h
  have := (table_spec L hL)
  have h4 : ∀ L ∈ table, 4 ≤ L.1 := by decide
  have := h4 L hL; omega

/-- Lists of size `≤ 4` suffice inside statements with five runners. -/
lemma tabOK_five (h : ∀ L ∈ table, L.1 = 4 → StSearch (L.1 - 1) L.2) (S : Stmt) (hn : S.n ≤ 5) : TabOK S := by
  intro L hL h'
  have h4 : ∀ L ∈ table, 4 ≤ L.1 := by decide
  have := h4 L hL
  exact st_of_search (h L hL (by omega))

theorem lists_of (h : ∀ L ∈ table, StSearch (L.1 - 1) L.2) : Lists_stmt := by
  rw [Lists_stmt, listTable_eq]; exact h

end RiffordN6.Ck

#print axioms RiffordN6.Ck.bundle_sound
#print axioms RiffordN6.Ck.U_of_cov
#print axioms RiffordN6.Ck.P1_of_cov
#print axioms RiffordN6.Ck.P2a_of_cov
#print axioms RiffordN6.Ck.list_of_cov
#print axioms RiffordN6.Ck.lists_of
#print axioms RiffordN6.Ck.tabOK_five
