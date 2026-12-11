module

public import LRSpectrumFull.RiffordN5.Multi

@[expose] public section


/-!
# `N₆`: list statements, Lemma CW and Lemma ICW (level `1/8`)

`St m l` is the list statement `St(m+1; l)` of FORMAT.md / FABLE_N6F: `m` runners besides the
base runner (speed `1`, phase `0`), all speeds `≥ 1`, all phases; an entry `(j, κ)` of `l` is the
dilation `j` with the time window `[κ + 1/8, κ + 7/8]`.

Lemma CW (FABLE_SHRINK 2.1, integer form) and Lemma ICW (FABLE_N6F 1.1, interval form) are
proved here for an arbitrary finite family of tracked runners, an arbitrary list and arbitrary
outer windows `[A e, B e]`; the facets are those of FORMAT.md (kind 3 and kind 2), written with
`ρ = 1/w` and `y = X ρ`, i.e. `(m + 1/8) ρ - j y = (m + 1/8 - j X) / w`.
-/

open CoveringAtInfinity Set

namespace RiffordN6

open RiffordN5 (nd_add_int le_nd_of_Icc)

/-- A list entry `(j, κ)`. -/
abbrev Entry := ℕ × ℤ

/-- `St(m+1; l)` at level `1/8`. -/
def St (m : ℕ) (l : List Entry) : Prop :=
  ∀ w : Fin m → ℝ, (∀ i, 1 ≤ w i) → ∀ X : Fin m → ℝ,
    ∃ e ∈ l, ∃ τ : ℝ, (e.2:ℝ) + 1/8 ≤ τ ∧ τ ≤ (e.2:ℝ) + 7/8 ∧
      ∀ i, 1/8 ≤ nd ((e.1:ℝ) * X i + τ * w i)

lemma St.nonempty {m : ℕ} {l : List Entry} (h : St m l) : l ≠ [] := by
  obtain ⟨e, he, _⟩ := h (fun _ => 1) (fun _ => le_rfl) (fun _ => 0)
  intro hl; rw [hl] at he; exact List.not_mem_nil he

/-! ## Lemma CW -/

/-- Core of Lemma CW: the cluster base `(wc, Xc)` sits at `j N + τ`, the cluster runners
`(w i, X i)` (speeds `≥ wc`) are handled by `St`. -/
theorem cw_core {m : ℕ} (l : List Entry) (hSt : St m l) (wc Xc : ℝ) (w X : Fin m → ℝ)
    (hwc : 0 < wc) (hle : ∀ i, wc ≤ w i) (N : ℤ) :
    ∃ e ∈ l, ∃ τ : ℝ, (e.2:ℝ) + 1/8 ≤ τ ∧ τ ≤ (e.2:ℝ) + 7/8 ∧
      1/8 ≤ nd ((e.1:ℝ) * Xc + ((e.1:ℝ) * N - e.1 * Xc + τ) / wc * wc) ∧
      ∀ i, 1/8 ≤ nd ((e.1:ℝ) * X i + ((e.1:ℝ) * N - e.1 * Xc + τ) / wc * w i) := by
  obtain ⟨e, he, τ, h1, h2, hg⟩ := hSt (fun i => w i / wc)
    (fun i => (one_le_div hwc).2 (hle i)) (fun i => X i + (N - Xc) * (w i / wc))
  refine ⟨e, he, τ, h1, h2, ?_, fun i => ?_⟩
  · have eq : (e.1:ℝ) * Xc + ((e.1:ℝ) * N - e.1 * Xc + τ) / wc * wc
        = τ + (((e.1:ℤ) * N : ℤ) : ℝ) := by
      rw [div_mul_cancel₀ _ hwc.ne']; push_cast; ring
    rw [eq, nd_add_int]
    exact le_nd_of_Icc e.2 (by linarith) (by linarith) (by norm_num)
  · have eq : (e.1:ℝ) * X i + ((e.1:ℝ) * N - e.1 * Xc + τ) / wc * w i
        = (e.1:ℝ) * (X i + (N - Xc) * (w i / wc)) + τ * (w i / wc) := by
      field_simp; ring
    rw [eq]; exact hg i

/-- The two ends `lo_e`, `hi_e` of Lemma CW: `(M_e + 1/8) ρ_c - j_e y_c` and
`(M_e + 7/8) ρ_c - j_e y_c`, `M_e = j_e N + κ_e`. -/
noncomputable def cwLo (wc Xc : ℝ) (N : ℤ) (e : Entry) : ℝ :=
  ((((e.1:ℤ) * N + e.2 : ℤ) : ℝ) + 1/8 - e.1 * Xc) / wc
noncomputable def cwHi (wc Xc : ℝ) (N : ℤ) (e : Entry) : ℝ :=
  ((((e.1:ℤ) * N + e.2 : ℤ) : ℝ) + 7/8 - e.1 * Xc) / wc

/-- Gap ends of a tracked runner `(w, X)` with gap index `m` at dilation `j`:
`(m + 1/8) ρ - j y` and `(m + 7/8) ρ - j y`. -/
noncomputable def gapLo (j : ℕ) (m : ℤ) (w X : ℝ) : ℝ := ((m:ℝ) + 1/8 - j * X) / w
noncomputable def gapHi (j : ℕ) (m : ℤ) (w X : ℝ) : ℝ := ((m:ℝ) + 7/8 - j * X) / w

lemma good_of_gap {j : ℕ} {m : ℤ} {w X s : ℝ} (hw : 0 < w)
    (h1 : gapLo j m w X ≤ s) (h2 : s ≤ gapHi j m w X) : 1/8 ≤ nd ((j:ℝ) * X + s * w) := by
  unfold gapLo at h1; unfold gapHi at h2
  rw [div_le_iff₀ hw] at h1
  rw [le_div_iff₀ hw] at h2
  exact le_nd_of_Icc m (by linarith) (by linarith) (by norm_num)

/-- **Lemma CW** (kind 3). If every facet of the record is `≥ 0`, some entry `e` and some time
`s` in its outer window `[A e, B e]` are good for the base `c`, the cluster runners and every
tracked runner. -/
theorem lemma_CW {m : ℕ} {ι : Type*} (l : List Entry) (hSt : St m l)
    (wc Xc : ℝ) (w X : Fin m → ℝ) (hwc : 0 < wc) (hle : ∀ i, wc ≤ w i)
    (wT XT : ι → ℝ) (hwT : ∀ i, 0 < wT i) (A B : Entry → ℝ) (mT : Entry → ι → ℤ) (N : ℤ)
    (hA : ∀ e ∈ l, A e ≤ cwLo wc Xc N e) (hB : ∀ e ∈ l, cwHi wc Xc N e ≤ B e)
    (hL : ∀ e ∈ l, ∀ i, gapLo e.1 (mT e i) (wT i) (XT i) ≤ cwLo wc Xc N e)
    (hU : ∀ e ∈ l, ∀ i, cwHi wc Xc N e ≤ gapHi e.1 (mT e i) (wT i) (XT i)) :
    ∃ e ∈ l, ∃ s, A e ≤ s ∧ s ≤ B e ∧ 1/8 ≤ nd ((e.1:ℝ) * Xc + s * wc) ∧
      (∀ i, 1/8 ≤ nd ((e.1:ℝ) * X i + s * w i)) ∧
      ∀ i, 1/8 ≤ nd ((e.1:ℝ) * XT i + s * wT i) := by
  obtain ⟨e, he, τ, h1, h2, hc, hF⟩ := cw_core l hSt wc Xc w X hwc hle N
  set s := ((e.1:ℝ) * N - e.1 * Xc + τ) / wc with hs
  have slo : cwLo wc Xc N e ≤ s := by
    unfold cwLo
    exact div_le_div_of_nonneg_right (by push_cast; linarith) hwc.le
  have shi : s ≤ cwHi wc Xc N e := by
    unfold cwHi
    exact div_le_div_of_nonneg_right (by push_cast; linarith) hwc.le
  refine ⟨e, he, s, le_trans (hA e he) slo, le_trans shi (hB e he), hc, hF, fun i => ?_⟩
  exact good_of_gap (hwT i) (le_trans (hL e he i) slo) (le_trans shi (hU e he i))

/-! ## Lemma ICW -/

/-- Interval form of Lemma ICW: the conditions hold for every `t` in an interval of length
`ρ_c = 1/wc`; the time of entry `e` is `s = j t + τ ρ_c`. -/
theorem lemma_ICW_interval {m : ℕ} {ι : Type*} (l : List Entry) (hSt : St m l)
    (wc Xc : ℝ) (w X : Fin m → ℝ) (hwc : 0 < wc) (hle : ∀ i, wc ≤ w i)
    (wT XT : ι → ℝ) (hwT : ∀ i, 0 < wT i) (A B : Entry → ℝ) (mT : Entry → ι → ℤ) (t0 : ℝ)
    (h : ∀ t ∈ Icc t0 (t0 + 1 / wc), ∀ e ∈ l,
      A e ≤ e.1 * t + ((e.2:ℝ) + 1/8) / wc ∧ e.1 * t + ((e.2:ℝ) + 7/8) / wc ≤ B e ∧
      ∀ i, gapLo e.1 (mT e i) (wT i) (XT i) ≤ e.1 * t + ((e.2:ℝ) + 1/8) / wc ∧
        e.1 * t + ((e.2:ℝ) + 7/8) / wc ≤ gapHi e.1 (mT e i) (wT i) (XT i)) :
    ∃ e ∈ l, ∃ s, A e ≤ s ∧ s ≤ B e ∧ 1/8 ≤ nd ((e.1:ℝ) * Xc + s * wc) ∧
      (∀ i, 1/8 ≤ nd ((e.1:ℝ) * X i + s * w i)) ∧
      ∀ i, 1/8 ≤ nd ((e.1:ℝ) * XT i + s * wT i) := by
  set N : ℤ := ⌈t0 * wc + Xc⌉ with hN
  have hN1 : t0 * wc + Xc ≤ N := Int.le_ceil _
  have hN2 : (N:ℝ) < t0 * wc + Xc + 1 := Int.ceil_lt_add_one _
  set t := ((N:ℝ) - Xc) / wc with ht
  have ht1 : t0 ≤ t := by rw [ht, le_div_iff₀ hwc]; linarith
  have ht2 : t ≤ t0 + 1 / wc := by
    rw [ht, div_le_iff₀ hwc, add_mul, div_mul_cancel₀ _ hwc.ne']; linarith
  have elo : ∀ e : Entry, cwLo wc Xc N e = e.1 * t + ((e.2:ℝ) + 1/8) / wc := by
    intro e; unfold cwLo; rw [ht]; push_cast; field_simp; ring
  have ehi : ∀ e : Entry, cwHi wc Xc N e = e.1 * t + ((e.2:ℝ) + 7/8) / wc := by
    intro e; unfold cwHi; rw [ht]; push_cast; field_simp; ring
  have H := h t ⟨ht1, ht2⟩
  refine lemma_CW l hSt wc Xc w X hwc hle wT XT hwT A B mT N
    (fun e he => ?_) (fun e he => ?_) (fun e he i => ?_) (fun e he i => ?_)
  · rw [elo]; exact (H e he).1
  · rw [ehi]; exact (H e he).2.1
  · rw [elo]; exact ((H e he).2.2 i).1
  · rw [ehi]; exact ((H e he).2.2 i).2

/-- A common point of finitely many lower bounds `x k` and upper bounds `y k'` with room `ρ`. -/
lemma exists_room {κ κ' : Type*} (s : Finset κ) (hs : s.Nonempty) (s' : Finset κ')
    (x : κ → ℝ) (y : κ' → ℝ) (ρ : ℝ) (h : ∀ k ∈ s, ∀ k' ∈ s', x k + ρ ≤ y k') :
    ∃ t0, (∀ k ∈ s, x k ≤ t0) ∧ ∀ k' ∈ s', t0 + ρ ≤ y k' := by
  refine ⟨s.sup' hs x, fun k hk => Finset.le_sup' x hk, fun k' hk' => ?_⟩
  have : s.sup' hs x ≤ y k' - ρ := Finset.sup'_le hs x (fun k hk => by linarith [h k hk k' hk'])
  linarith

/-- The `j`-scaled ends of kind 2 (FORMAT.md): slot `none` is the outer window, slot `some i`
the tracked runner `i`. -/
noncomputable def icwLo {ι : Type*} (wc : ℝ) (wT XT : ι → ℝ) (A : Entry → ℝ) (mT : Entry → ι → ℤ)
    (e : Entry) : Option ι → ℝ
  | none => A e - ((e.2:ℝ) + 1/8) / wc
  | some i => gapLo e.1 (mT e i) (wT i) (XT i) - ((e.2:ℝ) + 1/8) / wc
noncomputable def icwUp {ι : Type*} (wc : ℝ) (wT XT : ι → ℝ) (B : Entry → ℝ) (mT : Entry → ι → ℤ)
    (e : Entry) : Option ι → ℝ
  | none => B e - ((e.2:ℝ) + 7/8) / wc
  | some i => gapHi e.1 (mT e i) (wT i) (XT i) - ((e.2:ℝ) + 7/8) / wc

/-- **Lemma ICW** (kind 2), facet form of FORMAT.md:
`j_lo * up - j_up * lo - j_up * j_lo * ρ_c ≥ 0` for every pair of ends. -/
theorem lemma_ICW {m : ℕ} {ι : Type*} [Fintype ι] (l : List Entry) (hSt : St m l)
    (hj : ∀ e ∈ l, 1 ≤ e.1)
    (wc Xc : ℝ) (w X : Fin m → ℝ) (hwc : 0 < wc) (hle : ∀ i, wc ≤ w i)
    (wT XT : ι → ℝ) (hwT : ∀ i, 0 < wT i) (A B : Entry → ℝ) (mT : Entry → ι → ℤ)
    (hfac : ∀ e ∈ l, ∀ e' ∈ l, ∀ a b : Option ι,
      0 ≤ (e'.1:ℝ) * icwUp wc wT XT B mT e b - e.1 * icwLo wc wT XT A mT e' a
        - (e.1:ℝ) * e'.1 * (1 / wc)) :
    ∃ e ∈ l, ∃ s, A e ≤ s ∧ s ≤ B e ∧ 1/8 ≤ nd ((e.1:ℝ) * Xc + s * wc) ∧
      (∀ i, 1/8 ≤ nd ((e.1:ℝ) * X i + s * w i)) ∧
      ∀ i, 1/8 ≤ nd ((e.1:ℝ) * XT i + s * wT i) := by
  classical
  have hne : (l.toFinset ×ˢ (Finset.univ : Finset (Option ι))).Nonempty := by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil l hSt.nonempty
    exact ⟨(e, none), Finset.mem_product.2 ⟨List.mem_toFinset.2 he, Finset.mem_univ _⟩⟩
  obtain ⟨t0, hlo, hup⟩ := exists_room _ hne (l.toFinset ×ˢ (Finset.univ : Finset (Option ι)))
    (fun p => icwLo wc wT XT A mT p.1 p.2 / p.1.1) (fun p => icwUp wc wT XT B mT p.1 p.2 / p.1.1)
    (1 / wc) (by
      rintro ⟨e', a⟩ hk ⟨e, b⟩ hk'
      have he' := List.mem_toFinset.1 (Finset.mem_product.1 hk).1
      have he := List.mem_toFinset.1 (Finset.mem_product.1 hk').1
      have j1 : (0:ℝ) < e.1 := by exact_mod_cast hj e he
      have j2 : (0:ℝ) < e'.1 := by exact_mod_cast hj e' he'
      have hf := hfac e he e' he' a b
      simp only
      rw [div_add' _ _ _ j2.ne', div_le_div_iff₀ j2 j1]
      nlinarith [hf])
  refine lemma_ICW_interval l hSt wc Xc w X hwc hle wT XT hwT A B mT t0 (fun t ht e he => ?_)
  have j1 : (0:ℝ) < e.1 := by exact_mod_cast hj e he
  have mem : ∀ a : Option ι, (e, a) ∈ l.toFinset ×ˢ (Finset.univ : Finset (Option ι)) :=
    fun a => Finset.mem_product.2 ⟨List.mem_toFinset.2 he, Finset.mem_univ _⟩
  have lo : ∀ a, icwLo wc wT XT A mT e a ≤ e.1 * t := by
    intro a
    have := hlo _ (mem a); simp only at this
    rw [div_le_iff₀ j1] at this; nlinarith [ht.1]
  have up : ∀ b, e.1 * t ≤ icwUp wc wT XT B mT e b := by
    intro b
    have := hup _ (mem b); simp only at this
    rw [le_div_iff₀ j1] at this; nlinarith [ht.2]
  refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · have := lo none; simp only [icwLo] at this; linarith
  · have := up none; simp only [icwUp] at this; linarith
  · have := lo (some i); simp only [icwLo] at this; linarith
  · have := up (some i); simp only [icwUp] at this; linarith

end RiffordN6
