module

public import LRSpectrumFull.RiffordN5.Multi

@[expose] public section


/-!
# `N₆`: Lemma P (witness polytope, kind 0) with the two jump forms

A runner `(ρ, φ)` is good at time `t` when `δ ≤ nd (t/ρ + φ)`; in the frame of FORMAT.md a runner
of speed `w = 1/ρ` and phase `X` at dilation `j` has `φ = j X`. A tracked runner with gap index
`m` is good on `[(m + δ - φ) ρ, (m + 1 - δ - φ) ρ] = [(m+δ) ρ - j y, (m+1-δ) ρ - j y]`.

* `lemma_P`: generic jump `J` (any property "every closed interval of length `≥ J` has a time good
  for the skipped runners");
* `jump_M`: Lemma M (`bid > 0`), `J = Σ n_g 2δ ρ_g`, validity `J ≤ n_g ρ_g`
  (`RiffordN5.multi_jump`, level-free);
* `jump_cascade`: the nested cascade (`bid = 0`), `RiffordN5.cascade_jump` (level-free).
-/

open CoveringAtInfinity Set

namespace RiffordN6

open RiffordN5 (le_nd_of_Icc multi_jump casc cascValid cascade_jump)

/-- Lower ends of kind 0: slot `none` is the window start `a`, slot `some i` the tracked runner. -/
noncomputable def lowP {ι : Type*} (δ a : ℝ) (ρ φ : ι → ℝ) (m : ι → ℤ) : Option ι → ℝ
  | none => a
  | some i => ((m i:ℝ) + δ - φ i) * ρ i
/-- Upper ends of kind 0. -/
noncomputable def upP {ι : Type*} (δ b : ℝ) (ρ φ : ι → ℝ) (m : ι → ℤ) : Option ι → ℝ
  | none => b
  | some i => ((m i:ℝ) + 1 - δ - φ i) * ρ i

/-- The diagonal facets of a tracked runner hold by themselves when `δ ≤ 1/2`. -/
lemma diag_P {ι : Type*} {δ a b : ℝ} (hδ : δ ≤ 1/2) {ρ φ : ι → ℝ} {m : ι → ℤ} (hρ : ∀ i, 0 < ρ i)
    (i : ι) : 0 ≤ upP δ b ρ φ m (some i) - lowP δ a ρ φ m (some i) := by
  simp only [upP, lowP]
  have := hρ i
  nlinarith

/-- **Lemma P** with a generic jump. -/
theorem lemma_P {ιT ιG : Type*} [Fintype ιT] {δ : ℝ} (hδ : 0 < δ) (a b : ℝ)
    (ρT φT : ιT → ℝ) (mT : ιT → ℤ) (hρT : ∀ i, 0 < ρT i) (ρG φG : ιG → ℝ) (J : ℝ) (hJ : 0 ≤ J)
    (hjump : ∀ c d, c ≤ d → J ≤ d - c → ∃ t ∈ Icc c d, ∀ g, δ ≤ nd (t / ρG g + φG g))
    (hfac : ∀ x y : Option ιT, J ≤ upP δ b ρT φT mT y - lowP δ a ρT φT mT x) :
    ∃ t ∈ Icc a b, (∀ i, δ ≤ nd (t / ρT i + φT i)) ∧ ∀ g, δ ≤ nd (t / ρG g + φG g) := by
  classical
  have hne : (Finset.univ : Finset (Option ιT)).Nonempty := ⟨none, Finset.mem_univ _⟩
  set c := Finset.univ.sup' hne (lowP δ a ρT φT mT) with hc
  set d := Finset.univ.inf' hne (upP δ b ρT φT mT) with hd
  have hcd : c + J ≤ d := by
    have : c ≤ d - J := Finset.sup'_le hne _ (fun x _ =>
      by
        have : lowP δ a ρT φT mT x ≤ d - J + 0 := by
          have h2 : d - J ≥ lowP δ a ρT φT mT x := by
            have : lowP δ a ρT φT mT x + J ≤ d :=
              Finset.le_inf' hne _ (fun y _ => by linarith [hfac x y])
            linarith
          linarith
        linarith)
    linarith
  obtain ⟨t, ht, hg⟩ := hjump c d (by linarith) (by linarith)
  have lo : ∀ x, lowP δ a ρT φT mT x ≤ t :=
    fun x => le_trans (Finset.le_sup' _ (Finset.mem_univ x)) ht.1
  have up : ∀ y, t ≤ upP δ b ρT φT mT y :=
    fun y => le_trans ht.2 (Finset.inf'_le _ (Finset.mem_univ y))
  refine ⟨t, ⟨lo none, up none⟩, fun i => ?_, hg⟩
  have h1 := lo (some i); have h2 := up (some i)
  simp only [lowP, upP] at h1 h2
  have hρ := hρT i
  have k1 : (mT i:ℝ) + δ - φT i ≤ t / ρT i := by rw [le_div_iff₀ hρ]; linarith
  have k2 : t / ρT i ≤ (mT i:ℝ) + 1 - δ - φT i := by rw [div_le_iff₀ hρ]; linarith
  have e1 : (mT i:ℝ) + δ ≤ t / ρT i + φT i := by linarith
  have e2 : t / ρT i + φT i ≤ (mT i:ℝ) + 1 - δ := by linarith
  exact le_nd_of_Icc (mT i) e1 e2 hδ

/-- Jump form `bid > 0` (Lemma M with `C = 0`). -/
theorem jump_M {ιG : Type*} [Fintype ιG] {δ : ℝ} (hδ : 0 < δ) (ρG φG : ιG → ℝ) (n : ιG → ℕ)
    (hρ : ∀ g, 0 < ρG g) (hn : ∀ g, 1 ≤ n g) (hval : ∀ g, ∑ g', (n g' : ℝ) * (2 * δ * ρG g') ≤ n g * ρG g) :
    ∀ c d, c ≤ d → ∑ g', (n g' : ℝ) * (2 * δ * ρG g') ≤ d - c →
      ∃ t ∈ Icc c d, ∀ g, δ ≤ nd (t / ρG g + φG g) := by
  intro c d hcd hlen
  obtain ⟨t, h1, h2, h3⟩ := multi_jump (C := 0) hδ ρG φG n hρ hn le_rfl _
    (by simp) hlen hval
  exact ⟨t, ⟨h1, by linarith⟩, fun g => h3 t ⟨le_rfl, by linarith⟩ g⟩

/-- Jump form `bid = 0` (nested cascade); the list is `G` in ascending order. -/
theorem jump_cascade {δ : ℝ} (hδ : 0 < δ) (rs : List (ℝ × ℝ)) (hρ : ∀ r ∈ rs, 0 < r.1)
    (hv : cascValid δ rs) :
    ∀ c d, c ≤ d → casc δ rs ≤ d - c → ∃ t ∈ Icc c d, ∀ r ∈ rs, δ ≤ nd (t / r.1 + r.2) :=
  fun c d hcd hlen => cascade_jump hδ rs hρ hv c d hcd hlen

/-- The phase frame: position `j X + s w` is `s/ρ + φ` with `ρ = 1/w`, `φ = j X`. -/
lemma pos_frame (j : ℕ) (X w s : ℝ) (hw : 0 < w) : (j:ℝ) * X + s * w = s / (1 / w) + j * X := by
  field_simp; ring

end RiffordN6

#print axioms RiffordN6.lemma_P
#print axioms RiffordN6.jump_M
#print axioms RiffordN6.jump_cascade
