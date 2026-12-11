module

public import LRSpectrumFull.RiffordN6C.SoundD

@[expose] public section


/-!
# Soundness of the `N₆` checker, part E: kind 3, the split tree, slices and bundles

`Cov S c`: every point of the domain satisfying the rows of the integer cell `c` is good.
* `tree_sound`, `chkSlice_sound`: an accepted slice covers its cell, given the cells its holes name;
* `bundle_sound`: all slices of a bundle accepted (`AllOk … 0 ds`, one per local cell) ⇒ every local
  cell is covered, given the global cells `k ≥ gme`.
-/

namespace RiffordN6.Ck

open Finset CoveringAtInfinity Set

/-! ## Kind 3 -/

lemma facets3_mem (S : Stmt) (j : Nat) (lo hi : Pf) (A B : Int) : ∀ (ms : List Int) (i : Nat),
    subP lo (unitP 0 A) ∈ facets3 S j lo hi A B i ms ∧ subP (unitP 0 B) hi ∈ facets3 S j lo hi A B i ms ∧
    ∀ t (ht : t < ms.length), subP lo (runP S j (i + t) (g8 ms[t] 1)) ∈ facets3 S j lo hi A B i ms ∧
      subP (runP S j (i + t) (g8 ms[t] 7)) hi ∈ facets3 S j lo hi A B i ms := by
  intro ms
  induction ms with
  | nil => intro i; simp [facets3]
  | cons m ms ih =>
    intro i
    obtain ⟨h1, h2, h3⟩ := ih (i+1)
    simp only [facets3, List.mem_cons]
    refine ⟨Or.inr (Or.inr h1), Or.inr (Or.inr h2), fun t ht => ?_⟩
    cases t with
    | zero => simp
    | succ t =>
      have := h3 t (by simpa using ht)
      simp only [List.getElem_cons_succ, show i + 1 + t = i + (t + 1) by omega] at this
      exact ⟨Or.inr (Or.inr this.1), Or.inr (Or.inr this.2)⟩

lemma ent3_spec {S : Stmt} {rows : List Pf} {k c : Nat} {N : Int} {e : Nat × Int} {s s' : List Nat}
    (h : ent3 S rows k c N e s = some s') :
    ∃ jw A B ms, (jw, A, B) ∈ S.wins ∧ (S.unit = true ∨ jw = e.1) ∧ ms.length = k ∧
      ∀ g ∈ facets3 S e.1 (runP S e.1 c (g8 (me3 e.1 N e.2) 1)) (runP S e.1 c (g8 (me3 e.1 N e.2) 7)) A B 2 ms,
        ∃ s1 s2, fact S.L rows g s1 = some s2 := by
  match s, h with
  | w :: s, h =>
    simp only [ent3] at h
    cases hw : getW S.wins w with
    | none => simp [hw] at h
    | some v =>
    obtain ⟨jw, A, B⟩ := v
    cases hms : readInts k s with
    | none => simp [hw, hms] at h
    | some q =>
    obtain ⟨ms, s1⟩ := q
    simp only [hw, hms, Bool.cond_eq_ite] at h
    split_ifs at h with hb
    simp only [Bool.or_eq_true, Nat.beq_eq] at hb
    exact ⟨jw, A, B, ms, getW_mem _ _ _ hw, hb, readInts_len _ _ _ _ hms,
      fun g hg => allS_mem _ _ _ h g hg⟩
  | [], h => simp [ent3] at h

lemma me3_cast (j : Nat) (N κ : Int) : ((me3 j N κ : ℤ) : ℝ) = (((j:ℤ) * N + κ : ℤ) : ℝ) := rfl

theorem leaf3_sound {S : Stmt} {x : Nat → ℝ} (hx : Dom S x) (hT : TabOK S) {rows : List Pf}
    (hr : RowsOK S.L x rows) {s s' : List Nat} (h : leaf3 S rows s = some s') : Good S x := by
  obtain ⟨hn, hbox, hpos, hsort⟩ := hx
  have hx' : Dom S x := ⟨hn, hbox, hpos, hsort⟩
  have hL1 := L_pos hn
  have hLn := L_ge hn
  match s, h with
  | lid :: nz :: s, h =>
    simp only [leaf3] at h
    cases hl : getL table lid with
    | none => simp [hl] at h
    | some q =>
    obtain ⟨f, l⟩ := q
    have hmem := getL_mem _ _ _ hl
    obtain ⟨hf2, hj⟩ := table_spec _ hmem
    simp only at hf2 hj
    simp only [hl] at h
    by_cases hfn' : f + 1 ≤ S.n
    swap
    · simp [Bool.cond_eq_ite, Nat.ble_eq, hfn'] at h
    simp only [Bool.cond_eq_ite, Nat.ble_eq, hfn', if_true] at h
    have hSt := hT _ hmem hfn'
    simp only at hSt
    set k := S.n - 1 - f with hk
    set c := S.n + 1 - f with hc
    set N := zz nz
    have h' : allS (ent3 S rows k c N) l s = some s' := h
    have hdata : ∀ e ∈ l, ∃ d : Nat × Int × Int × List Int,
        (d.1, d.2.1, d.2.2.1) ∈ S.wins ∧ (S.unit = true ∨ d.1 = e.1) ∧ d.2.2.2.length = k ∧
        ∀ g ∈ facets3 S e.1 (runP S e.1 c (g8 (me3 e.1 N e.2) 1)) (runP S e.1 c (g8 (me3 e.1 N e.2) 7))
          d.2.1 d.2.2.1 2 d.2.2.2, ∃ s1 s2, fact S.L rows g s1 = some s2 := by
      intro e hel
      obtain ⟨s1, s2, h1⟩ := allS_mem _ _ _ h' e hel
      obtain ⟨jw, A, B, ms, hw, hu, hlen, hf⟩ := ent3_spec h1
      exact ⟨(jw, A, B, ms), hw, hu, hlen, hf⟩
    choose! F hF using hdata
    have hc1 : c - 1 < S.L := by omega
    have hρc : 0 < rho x c := hpos c (by omega) (by omega)
    have hρT : ∀ t : Fin k, 0 < rho x (t.1 + 2) := fun t => hpos _ (by omega) (by omega)
    set wc : ℝ := 1 / rho x c
    set Xc : ℝ := yv S x c / rho x c
    set wT : Fin k → ℝ := fun t => 1 / rho x (t.1 + 2)
    set XT : Fin k → ℝ := fun t => yv S x (t.1 + 2) / rho x (t.1 + 2)
    set Af : Nat × Int → ℝ := fun e => ((F e).2.1 : ℝ) / 8
    set Bf : Nat × Int → ℝ := fun e => ((F e).2.2.1 : ℝ) / 8
    set mT : Nat × Int → Fin k → ℤ := fun e t => (F e).2.2.2.getD t.1 0
    -- the facet values
    have val : ∀ e ∈ l, ∀ g (r : ℝ), g ∈ facets3 S e.1 (runP S e.1 c (g8 (me3 e.1 N e.2) 1))
        (runP S e.1 c (g8 (me3 e.1 N e.2) 7)) (F e).2.1 (F e).2.2.1 2 (F e).2.2.2 →
        EV S.L x g r → 0 ≤ r := fun e hel g r hg hE =>
      (fact_ev hL1 hbox hr hE ((hF e hel).2.2.2 g hg)).2
    have Elo : ∀ e : Nat × Int, EV S.L x (runP S e.1 c (g8 (me3 e.1 N e.2) 1))
        ((g8 (me3 e.1 N e.2) 1 : ℝ) * rho x c - 8 * e.1 * yv S x c) :=
      fun e => EV_runP hn (by omega) (by omega) _ _
    have Ehi : ∀ e : Nat × Int, EV S.L x (runP S e.1 c (g8 (me3 e.1 N e.2) 7))
        ((g8 (me3 e.1 N e.2) 7 : ℝ) * rho x c - 8 * e.1 * yv S x c) :=
      fun e => EV_runP hn (by omega) (by omega) _ _
    have hcwLo : ∀ e : Nat × Int, cwLo wc Xc N e = ((g8 (me3 e.1 N e.2) 1 : ℝ) * rho x c - 8 * e.1 * yv S x c) / 8 := by
      intro e
      simp only [cwLo, wc, Xc, g8_cast, me3_cast]
      have := hρc; field_simp; ring
    have hcwHi : ∀ e : Nat × Int, cwHi wc Xc N e = ((g8 (me3 e.1 N e.2) 7 : ℝ) * rho x c - 8 * e.1 * yv S x c) / 8 := by
      intro e
      simp only [cwHi, wc, Xc, g8_cast, me3_cast]
      have := hρc; field_simp; ring
    have hmT : ∀ e ∈ l, ∀ t : Fin k, ∃ ht : t.1 < (F e).2.2.2.length, mT e t = (F e).2.2.2[t.1] := by
      intro e hel t
      have hlen := (hF e hel).2.2.1
      exact ⟨by omega, by simp [mT, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t.1 < (F e).2.2.2.length by omega)]⟩
    obtain ⟨e, hel, sT, hA, hB, hbase, hclu, htr⟩ := lemma_CW (m := f - 1) (ι := Fin k) l hSt wc Xc
      (fun i => 1 / rho x (c + 1 + i.1)) (fun i => yv S x (c + 1 + i.1) / rho x (c + 1 + i.1))
      (by simp only [wc]; positivity)
      (fun i => one_div_le_one_div_of_le (hpos _ (by omega) (by omega)) (rho_anti hx' (by omega) (by omega) (by omega)))
      wT XT (fun t => by simp only [wT]; have := hρT t; positivity) Af Bf mT N
      (fun e hel => by
        have := val e hel _ _ ((facets3_mem S e.1 _ _ _ _ _ 2).1)
          (EV_sub (Elo e) (EV_unit (L := S.L) (x := x) (pos := 0) (F e).2.1 (by omega)))
        rw [hcwLo]; simp only [Af]; rw [hbox.1] at this; linarith)
      (fun e hel => by
        have := val e hel _ _ ((facets3_mem S e.1 _ _ _ _ _ 2).2.1)
          (EV_sub (EV_unit (L := S.L) (x := x) (pos := 0) (F e).2.2.1 (by omega)) (Ehi e))
        rw [hcwHi]; simp only [Bf]; rw [hbox.1] at this; linarith)
      (fun e hel t => by
        obtain ⟨ht, hm⟩ := hmT e hel t
        have := val e hel _ _ (((facets3_mem S e.1 _ _ _ _ _ 2).2.2 t.1 ht).1)
          (EV_sub (Elo e) (EV_runP (x := x) hn (i := 2 + t.1) (by omega) (by omega) e.1 _))
        rw [hcwLo]; simp only [gapLo, wT, XT, hm]
        have h2 := hρT t; simp only [rho] at h2 this ⊢
        rw [show 2 + t.1 = t.1 + 2 by omega] at this
        have eq : (((F e).2.2.2[t.1] : ℝ) + 1/8 - e.1 * (yv S x (t.1+2) / x (t.1 + 2 - 1))) / (1 / x (t.1 + 2 - 1))
            = (((8 * ((F e).2.2.2[t.1] : ℝ) + 1) * x (t.1 + 2 - 1)) - 8 * e.1 * yv S x (t.1+2)) / 8 := by
          field_simp; try ring
        rw [eq]; simp only [g8_cast] at this ⊢; push_cast at this ⊢; linarith)
      (fun e hel t => by
        obtain ⟨ht, hm⟩ := hmT e hel t
        have := val e hel _ _ (((facets3_mem S e.1 _ _ _ _ _ 2).2.2 t.1 ht).2)
          (EV_sub (EV_runP (x := x) hn (i := 2 + t.1) (by omega) (by omega) e.1 _) (Ehi e))
        rw [hcwHi]; simp only [gapHi, wT, XT, hm]
        have h2 := hρT t; simp only [rho] at h2 this ⊢
        rw [show 2 + t.1 = t.1 + 2 by omega] at this
        have eq : (((F e).2.2.2[t.1] : ℝ) + 7/8 - e.1 * (yv S x (t.1+2) / x (t.1 + 2 - 1))) / (1 / x (t.1 + 2 - 1))
            = (((8 * ((F e).2.2.2[t.1] : ℝ) + 7) * x (t.1 + 2 - 1)) - 8 * e.1 * yv S x (t.1+2)) / 8 := by
          field_simp; try ring
        rw [eq]; simp only [g8_cast] at this ⊢; push_cast at this ⊢; linarith)
    obtain ⟨hw, hu, -⟩ := hF e hel
    refine ⟨((F e).1, (F e).2.1, (F e).2.2.1), hw, sT, by simpa [Af] using hA, by simpa [Bf] using hB,
      fun i hi hi' => ?_⟩
    simp only
    rw [← dil_eq hu]
    have hρi := hpos i hi hi'
    rw [← pos_eq hρi]
    by_cases h1 : i ≤ k + 1
    · have := htr ⟨i - 2, by omega⟩
      simp only [XT, wT] at this
      rwa [show i - 2 + 2 = i by omega] at this
    by_cases h2 : i = c
    · subst h2; exact hbase
    · have := hclu ⟨i - c - 1, by omega⟩
      simp only at this
      rwa [show c + 1 + (i - c - 1) = i by omega] at this
  | [], h => simp [leaf3] at h
  | [_], h => simp [leaf3] at h

theorem leaf_sound {S : Stmt} {x : Nat → ℝ} (hx : Dom S x) (hT : TabOK S) {rows : List Pf}
    (hr : RowsOK S.L x rows) {s s' : List Nat} (h : leaf S rows s = some s') : Good S x := by
  match s, h with
  | 0 :: s, h => exact leaf0_sound hx hr h
  | 2 :: s, h => exact leaf2_sound hx hT hr h
  | 3 :: s, h => exact leaf3_sound hx hT hr h
  | [], h => simp [leaf] at h
  | 1 :: s, h => simp [leaf] at h
  | (n+4) :: s, h => simp [leaf] at h

/-! ## The tree -/

/-- The integer cell `c` is covered. -/
def Cov (S : Stmt) (c : List (List Int)) : Prop :=
  ∀ x, Dom S x → RowsOK S.L x (packCell c) → Good S x

lemma eqP_eq {a b : Pf} (h : eqP a b = true) : a = b := by
  cases a; cases b
  simp only [eqP, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h; subst h1 h2 h3; rfl

lemma eqRows_eq : ∀ {a b : List Pf}, eqRows a b = true → a = b
  | [], [], _ => rfl
  | x :: a, y :: b, h => by
    simp only [eqRows, Bool.and_eq_true] at h
    rw [eqP_eq h.1, eqRows_eq h.2]
  | [], _ :: _, h => by simp [eqRows] at h
  | _ :: _, [], h => by simp [eqRows] at h

lemma holeEq_spec {rows : List Pf} {o : Option (List (List Int))} (h : holeEq rows o = true) :
    ∃ c, o = some c ∧ rows = packCell c := by
  cases o with
  | none => simp [holeEq] at h
  | some c => exact ⟨c, rfl, eqRows_eq h⟩

theorem tree_sound {S : Stmt} (hT : TabOK S) {G : List (List (List Int))} {gme : Nat}
    {cells : List (List (List Int))} {me : Nat}
    (hloc : ∀ k c, me < k → nthO cells k = some c → Cov S c)
    (hglob : ∀ k c, gme ≤ k → nthO G k = some c → Cov S c) :
    ∀ (fuel : Nat) (rows : List Pf) (s s' : List Nat), tree S G gme cells me fuel rows s = some s' →
      ∀ x, Dom S x → RowsOK S.L x rows → Good S x := by
  intro fuel
  induction fuel with
  | zero => intro rows s s' h; simp [tree] at h
  | succ fuel ih =>
    intro rows s s' h x hx hr
    have hL1 := L_pos hx.1
    match s, h with
    | 0 :: s, h =>
      simp only [tree] at h
      split at h
      · simp at h
      rename_i hrow s1 hread
      split at h
      · simp at h
      rename_i s2 hchild
      have wrow := wf_packRow hrow
      by_cases hc : (packRow hrow).c < W
      · by_cases hs : 0 ≤ ev S.L (cf (packRow hrow)) x
        · refine ih _ _ _ h x hx (fun r hr' => ?_)
          rcases List.mem_cons.1 hr' with rfl | hr'
          · exact ⟨wrow, fun _ => hs⟩
          · exact hr r hr'
        · refine ih _ _ _ hchild x hx (fun r hr' => ?_)
          rcases List.mem_cons.1 hr' with rfl | hr'
          · refine ⟨wf_neg wrow, fun _ => ?_⟩
            rw [cf_neg, ev_neg]; linarith
          · exact hr r hr'
      · refine ih _ _ _ h x hx (fun r hr' => ?_)
        rcases List.mem_cons.1 hr' with rfl | hr'
        · exact ⟨wrow, fun h' => absurd h' hc⟩
        · exact hr r hr'
    | 1 :: nu :: s, h =>
      simp only [tree] at h
      split at h
      · simp at h
      rename_i ix s1 hread
      refine leaf_sound hx hT (fun r hr' => ?_) h
      simp only [List.mem_map] at hr'
      obtain ⟨i, -, rfl⟩ := hr'
      exact nth_ok hr i
    | 2 :: s, h =>
      simp only [tree] at h
      exact (fact_minusOne hL1 hx.2.1 hr h).elim
    | 3 :: k :: s, h =>
      simp only [tree, Bool.cond_eq_ite, Bool.and_eq_true, Nat.blt_eq] at h
      split_ifs at h with hk
      obtain ⟨c, hc, rfl⟩ := holeEq_spec hk.2
      exact hloc k c hk.1 hc x hx hr
    | 4 :: k :: s, h =>
      simp only [tree, Bool.cond_eq_ite, Bool.and_eq_true, Nat.ble_eq] at h
      split_ifs at h with hk
      obtain ⟨c, hc, rfl⟩ := holeEq_spec hk.2
      exact hglob k c hk.1 hc x hx hr
    | [], h => simp [tree] at h
    | [1], h => simp [tree] at h
    | [3], h => simp [tree] at h
    | [4], h => simp [tree] at h
    | (n+5) :: s, h => simp [tree] at h

/-! ## Slices and bundles -/

lemma nthO_nthC : ∀ (cells : List (List (List Int))) (k : Nat) (c : List (List Int)),
    nthO cells k = some c → nthC cells k = c ∧ k < cells.length := by
  intro cells
  induction cells with
  | nil => intro k c h; simp [nthO] at h
  | cons a cells ih =>
    intro k c h
    cases k with
    | zero => simp [nthO] at h; subst h; exact ⟨rfl, by simp⟩
    | succ k =>
      obtain ⟨h1, h2⟩ := ih k c h
      exact ⟨h1, by simp; omega⟩

theorem chkSlice_sound {S : Stmt} (hT : TabOK S) {G : List (List (List Int))} {gme : Nat}
    {cells : List (List (List Int))} {me : Nat} {d : List Nat}
    (h : chkSlice S G gme cells me d = true)
    (hloc : ∀ k c, me < k → nthO cells k = some c → Cov S c)
    (hglob : ∀ k c, gme ≤ k → nthO G k = some c → Cov S c) : Cov S (nthC cells me) := by
  intro x hx hr
  simp only [chkSlice] at h
  split at h
  · rename_i s' ht
    exact tree_sound hT hloc hglob _ _ _ _ ht x hx hr
  · simp at h

lemma allOk_get {S : Stmt} {G : List (List (List Int))} {gme : Nat} {cells : List (List (List Int))} :
    ∀ (ds : List (List Nat)) (me : Nat), AllOk S G gme cells me ds →
      ∀ i (hi : i < ds.length), chkSlice S G gme cells (me + i) ds[i] = true := by
  intro ds
  induction ds with
  | nil => intro me _ i hi; simp at hi
  | cons d ds ih =>
    intro me h i hi
    have h' : chkSlice S G gme cells me d = true ∧ AllOk S G gme cells (me+1) ds := h
    cases i with
    | zero => simpa using h'.1
    | succ i =>
      have := ih (me+1) h'.2 i (by simpa using hi)
      simpa [show me + 1 + i = me + (i + 1) by omega] using this

/-- **Bundle soundness.** -/
theorem bundle_sound {S : Stmt} (hT : TabOK S) {G : List (List (List Int))} {gme : Nat}
    {cells : List (List (List Int))} {ds : List (List Nat)}
    (hall : AllOk S G gme cells 0 ds) (hlen : ds.length = cells.length)
    (hglob : ∀ k c, gme ≤ k → nthO G k = some c → Cov S c) :
    ∀ k c, nthO cells k = some c → Cov S c := by
  have key : ∀ n k c, cells.length - k ≤ n → nthO cells k = some c → Cov S c := by
    intro n
    induction n with
    | zero =>
      intro k c hk hc
      have := (nthO_nthC cells k c hc).2; omega
    | succ n ih =>
      intro k c hk hc
      obtain ⟨h1, h2⟩ := nthO_nthC cells k c hc
      have hs := allOk_get ds 0 hall k (by omega)
      rw [zero_add] at hs
      rw [← h1]
      exact chkSlice_sound hT hs (fun k' c' hk' hc' => ih k' c' (by omega) hc') hglob
  exact fun k c hc => key _ k c le_rfl hc

end RiffordN6.Ck
