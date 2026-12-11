module

public import LRSpectrumFull.CoveringAtInfinity
public import Mathlib

@[expose] public section


/-!
# Soundness of the rules used by the chain search (level 1/7)

Rules P0 to P3 of `CHECK_N5_INDEPENDENT.md`. A runner with speed `1/ρ` and offset `φ` is bad at
time `s` when `nd (s/ρ + φ) < δ`, and good when `δ ≤ nd (s/ρ + φ)`.
-/

open CoveringAtInfinity Set MeasureTheory

namespace RiffordN5

/-! ## Facts on `nd` -/

lemma nd_add_int (x : ℝ) (n : ℤ) : nd (x + n) = nd x := by
  unfold nd; rw [round_add_intCast]; push_cast; ring_nf

lemma le_nd_of_Icc {δ y : ℝ} (m : ℤ) (h1 : (m:ℝ) + δ ≤ y) (h2 : y ≤ (m:ℝ) + 1 - δ)
    (hδ : 0 < δ) : δ ≤ nd y := by
  have hf : ⌊y⌋ = m := by
    rw [Int.floor_eq_iff]; constructor <;> linarith
  have hfr : Int.fract y = y - m := by rw [Int.fract, hf]
  unfold nd
  rw [abs_sub_round_eq_min, hfr]
  exact le_min (by linarith) (by linarith)

lemma continuous_nd : Continuous nd := by
  have h : nd = fun x : ℝ => ‖(x : UnitAddCircle)‖ := by
    funext x; rw [UnitAddCircle.norm_eq]; rfl
  rw [h]
  exact continuous_norm.comp (AddCircle.continuous_mk' 1)

/-! ## P1: jumps -/

/-- P1(b), one runner: a long interval contains a good subinterval of length `C`. -/
theorem good_subinterval {δ ρ φ C a b : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (hC : C ≤ (1 - 2 * δ) * ρ) (hab : 2 * δ * ρ + 2 * C ≤ b - a) (hC0 : 0 ≤ C) :
    ∃ c, a ≤ c ∧ c + C ≤ b ∧ ∀ t ∈ Icc c (c + C), δ ≤ nd (t / ρ + φ) := by
  set x := a / ρ + φ with hx
  set m := ⌊x - δ⌋ with hm
  have h1 : (m:ℝ) ≤ x - δ := Int.floor_le _
  have h2 : x - δ < m + 1 := Int.lt_floor_add_one _
  -- time at which the position equals `y`
  have pos : ∀ t, t / ρ + φ = x + (t - a) / ρ := by
    intro t; rw [hx]; ring
  by_cases hcase : x + C / ρ ≤ (m:ℝ) + 1 - δ
  · refine ⟨a, le_rfl, by nlinarith, fun t ht => ?_⟩
    have l1 : 0 ≤ (t - a) / ρ := div_nonneg (by linarith [ht.1]) hρ.le
    have l2 : (t - a) / ρ ≤ C / ρ := by
      gcongr; linarith [ht.2]
    rw [pos t]
    exact le_nd_of_Icc m (by linarith) (by linarith) hδ
  · refine ⟨a + ρ * ((m:ℝ) + 1 + δ - x), ?_, ?_, fun t ht => ?_⟩
    · have : 0 ≤ ρ * ((m:ℝ) + 1 + δ - x) := mul_nonneg hρ.le (by linarith)
      linarith
    · have hC' : (m:ℝ) + 1 - δ - x < C / ρ := by linarith [not_le.1 hcase]
      have := mul_lt_mul_of_pos_left hC' hρ
      rw [mul_div_cancel₀ _ hρ.ne'] at this
      nlinarith
    · have e : t / ρ + φ = (m:ℝ) + 1 + δ + (t - (a + ρ * ((m:ℝ) + 1 + δ - x))) / ρ := by
        rw [pos t]; field_simp; ring
      have l1 : 0 ≤ (t - (a + ρ * ((m:ℝ) + 1 + δ - x))) / ρ :=
        div_nonneg (by linarith [ht.1]) hρ.le
      have l2 : (t - (a + ρ * ((m:ℝ) + 1 + δ - x))) / ρ ≤ 1 - 2 * δ := by
        rw [div_le_iff₀ hρ]; linarith [ht.2]
      rw [e]
      exact le_nd_of_Icc (m + 1) (by push_cast; linarith) (by push_cast; linarith) hδ

/-- The cascade length: `C [] = 0`, `C (r :: rs) = 2 δ ρ_r + 2 C rs`. Runners are `(ρ, φ)`. -/
def casc (δ : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | r :: rs => 2 * δ * r.1 + 2 * casc δ rs

/-- Validity of the cascade: `C_{i+1} ≤ (1 - 2δ) ρ_i`. -/
def cascValid (δ : ℝ) : List (ℝ × ℝ) → Prop
  | [] => True
  | r :: rs => casc δ rs ≤ (1 - 2 * δ) * r.1 ∧ cascValid δ rs

lemma casc_nonneg {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ rs : List (ℝ × ℝ), (∀ r ∈ rs, 0 < r.1) → 0 ≤ casc δ rs
  | [], _ => le_rfl
  | r :: rs, h => by
    have h1 : 0 < r.1 := h r List.mem_cons_self
    have h2 := casc_nonneg hδ rs (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have : 0 ≤ 2 * δ * r.1 := mul_nonneg (by linarith) h1.le
    simp only [casc]; linarith

/-- P1(a),(b): every closed interval of length `≥ casc` has a time good for all the runners. -/
theorem cascade_jump {δ : ℝ} (hδ : 0 < δ) (rs : List (ℝ × ℝ)) (hρ : ∀ r ∈ rs, 0 < r.1)
    (hv : cascValid δ rs) (a b : ℝ) (hab : a ≤ b) (hlen : casc δ rs ≤ b - a) :
    ∃ t ∈ Icc a b, ∀ r ∈ rs, δ ≤ nd (t / r.1 + r.2) := by
  induction rs generalizing a b with
  | nil => exact ⟨a, ⟨le_rfl, hab⟩, by simp⟩
  | cons r rs ih =>
    have hrs : ∀ q ∈ rs, 0 < q.1 := fun q hq => hρ q (List.mem_cons_of_mem _ hq)
    have hC0 := casc_nonneg hδ.le rs hrs
    obtain ⟨c, hac, hcb, hgood⟩ := good_subinterval (φ := r.2) (a := a) (b := b) hδ
      (hρ r List.mem_cons_self) hv.1 hlen hC0
    obtain ⟨t, ht, hall⟩ := ih hrs hv.2 c (c + casc δ rs) (by linarith) (by linarith)
    refine ⟨t, ⟨le_trans hac ht.1, le_trans ht.2 hcb⟩, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | h
    · exact hgood t ht
    · exact hall q h

/-! ### P1(c): three runners at level 1/7, by measure -/

/-- Bad times of a runner. -/
def badSet (δ ρ φ : ℝ) : Set ℝ := {t | nd (t / ρ + φ) < δ}

lemma badSet_subset_ball (δ ρ φ : ℝ) (hρ : 0 < ρ) :
    badSet δ ρ φ ⊆ (fun t : ℝ => (t : AddCircle ρ)) ⁻¹'
      Metric.closedBall (-((φ * ρ : ℝ) : AddCircle ρ)) (δ * ρ) := by
  intro t ht
  rw [mem_preimage, Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, ← AddCircle.coe_add,
    AddCircle.norm_eq]
  have e : t + φ * ρ - round (ρ⁻¹ * (t + φ * ρ)) * ρ
      = ρ * (t / ρ + φ - round (t / ρ + φ)) := by
    have : ρ⁻¹ * (t + φ * ρ) = t / ρ + φ := by field_simp
    rw [this]; field_simp
  rw [e, abs_mul, abs_of_pos hρ, mul_comm δ]
  exact mul_le_mul_of_nonneg_left (le_of_lt ht) hρ.le

lemma vol_period {δ ρ φ : ℝ} (hρ : 0 < ρ) (a : ℝ) :
    volume (badSet δ ρ φ ∩ Ioc a (a + ρ)) ≤ ENNReal.ofReal (2 * δ * ρ) := by
  haveI : Fact (0 < ρ) := ⟨hρ⟩
  have mp := AddCircle.measurePreserving_mk ρ a
  have h1 : volume (badSet δ ρ φ ∩ Ioc a (a + ρ)) ≤
      (volume.restrict (Ioc a (a + ρ))) ((fun t : ℝ => (t : AddCircle ρ)) ⁻¹'
        Metric.closedBall (-((φ * ρ : ℝ) : AddCircle ρ)) (δ * ρ)) := by
    rw [Measure.restrict_apply' measurableSet_Ioc]
    exact measure_mono (inter_subset_inter_left _ (badSet_subset_ball δ ρ φ hρ))
  refine le_trans h1 ?_
  rw [mp.measure_preimage measurableSet_closedBall.nullMeasurableSet, AddCircle.volume_closedBall]
  exact ENNReal.ofReal_le_ofReal (le_trans (min_le_right _ _) (le_of_eq (by ring)))

lemma vol_periods {δ ρ φ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 < ρ) (a : ℝ) (n : ℕ) :
    volume (badSet δ ρ φ ∩ Ioc a (a + n * ρ)) ≤ ENNReal.ofReal (n * (2 * δ * ρ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Ioc a (a + (n+1 : ℕ) * ρ)
        = Ioc a (a + n * ρ) ∪ Ioc (a + n * ρ) (a + n * ρ + ρ) := by
      rw [Ioc_union_Ioc_eq_Ioc]
      · congr 1; push_cast; ring
      · have : 0 ≤ (n:ℝ) * ρ := mul_nonneg (Nat.cast_nonneg _) hρ.le
        linarith
      · linarith
    rw [hsplit, inter_union_distrib_left]
    refine le_trans (measure_union_le _ _) (le_trans (add_le_add ih (vol_period hρ _)) ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by push_cast; ring))

/-- The bad measure of one runner in `[a, b]` is less than `2δ(b-a) + 2δρ`. -/
lemma vol_bad_lt {δ ρ φ a b : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hab : a ≤ b) :
    ∃ M : ℝ, 0 ≤ M ∧ M < 2 * δ * (b - a) + 2 * δ * ρ ∧
      volume (badSet δ ρ φ ∩ Icc a b) ≤ ENNReal.ofReal M := by
  set n := ⌊(b - a) / ρ⌋₊ with hn
  set r := (b - a) - n * ρ with hr
  have h0 : 0 ≤ (b - a) / ρ := div_nonneg (by linarith) hρ.le
  have hr0 : 0 ≤ r := by
    have := Nat.floor_le h0
    rw [← hn, le_div_iff₀ hρ] at this
    rw [hr]; linarith
  have hr1 : r < ρ := by
    have := Nat.lt_floor_add_one ((b - a) / ρ)
    rw [← hn, div_lt_iff₀ hρ] at this
    rw [hr]; linarith
  refine ⟨n * (2 * δ * ρ) + min r (2 * δ * ρ), ?_, ?_, ?_⟩
  · have : 0 ≤ min r (2 * δ * ρ) := le_min hr0 (by positivity)
    positivity
  · have e : b - a = n * ρ + r := by rw [hr]; ring
    rw [e]
    have h2 : min r (2 * δ * ρ) ≤ 2 * δ * ρ := min_le_right _ _
    rcases eq_or_lt_of_le hr0 with h | h
    · have : min r (2 * δ * ρ) ≤ 0 := h ▸ min_le_left _ _
      have : 0 < 2 * δ * ρ := by positivity
      nlinarith
    · have : 0 < 2 * δ * r := by positivity
      nlinarith
  · have hsub : badSet δ ρ φ ∩ Icc a b ⊆ ({a} : Set ℝ) ∪
        ((badSet δ ρ φ ∩ Ioc a (a + n * ρ)) ∪ (badSet δ ρ φ ∩ Ioc (a + n * ρ) b)) := by
      rintro t ⟨hbad, h1, h2⟩
      rcases eq_or_lt_of_le h1 with h | h
      · exact Or.inl h.symm
      · by_cases h3 : t ≤ a + n * ρ
        · exact Or.inr (Or.inl ⟨hbad, h, h3⟩)
        · exact Or.inr (Or.inr ⟨hbad, not_le.1 h3, h2⟩)
    have last : volume (badSet δ ρ φ ∩ Ioc (a + n * ρ) b)
        ≤ ENNReal.ofReal (min r (2 * δ * ρ)) := by
      rw [ENNReal.ofReal_min]
      refine le_min ?_ ?_
      · refine le_trans (measure_mono inter_subset_right) ?_
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_le_ofReal (le_of_eq (by rw [hr]; ring))
      · refine le_trans (measure_mono (inter_subset_inter_right _ (Ioc_subset_Ioc_right ?_)))
          (vol_period hρ (a + n * ρ))
        have : b = a + n * ρ + r := by rw [hr]; ring
        linarith
    refine le_trans (measure_mono hsub) (le_trans (measure_union_le _ _) ?_)
    rw [Real.volume_singleton, zero_add]
    refine le_trans (measure_union_le _ _)
      (le_trans (add_le_add (vol_periods hδ.le hρ a n) last) ?_)
    rw [← ENNReal.ofReal_add (by positivity) (le_min hr0 (by positivity))]

/-- P1(c): at level `1/7`, an interval of length `≥ 2(ρ₁+ρ₂+ρ₃)` has a time good for all three. -/
theorem three_jump {ρ₁ ρ₂ ρ₃ φ₁ φ₂ φ₃ a b : ℝ} (h1 : 0 < ρ₁) (h2 : 0 < ρ₂) (h3 : 0 < ρ₃)
    (hlen : 2 * (ρ₁ + ρ₂ + ρ₃) ≤ b - a) :
    ∃ t ∈ Icc a b, 1 / 7 ≤ nd (t / ρ₁ + φ₁) ∧ 1 / 7 ≤ nd (t / ρ₂ + φ₂) ∧
      1 / 7 ≤ nd (t / ρ₃ + φ₃) := by
  have hab : a ≤ b := by linarith
  by_contra hcon
  have hcov : Icc a b ⊆ (badSet (1/7) ρ₁ φ₁ ∩ Icc a b) ∪
      ((badSet (1/7) ρ₂ φ₂ ∩ Icc a b) ∪ (badSet (1/7) ρ₃ φ₃ ∩ Icc a b)) := by
    intro t ht
    by_cases c1 : nd (t / ρ₁ + φ₁) < 1/7
    · exact Or.inl ⟨c1, ht⟩
    by_cases c2 : nd (t / ρ₂ + φ₂) < 1/7
    · exact Or.inr (Or.inl ⟨c2, ht⟩)
    by_cases c3 : nd (t / ρ₃ + φ₃) < 1/7
    · exact Or.inr (Or.inr ⟨c3, ht⟩)
    exact absurd ⟨t, ht, not_lt.1 c1, not_lt.1 c2, not_lt.1 c3⟩ hcon
  obtain ⟨M1, p1, l1, v1⟩ := vol_bad_lt (δ := 1/7) (φ := φ₁) (by norm_num) h1 hab
  obtain ⟨M2, p2, l2, v2⟩ := vol_bad_lt (δ := 1/7) (φ := φ₂) (by norm_num) h2 hab
  obtain ⟨M3, p3, l3, v3⟩ := vol_bad_lt (δ := 1/7) (φ := φ₃) (by norm_num) h3 hab
  have := le_trans (measure_mono (μ := volume) hcov)
    (le_trans (measure_union_le _ _)
      (add_le_add v1 (le_trans (measure_union_le _ _) (add_le_add v2 v3))))
  rw [Real.volume_Icc, ← ENNReal.ofReal_add p2 p3,
    ← ENNReal.ofReal_add p1 (add_nonneg p2 p3),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg p1 (add_nonneg p2 p3))] at this
  linarith

/-! ## P2: the chain -/

/-- A branch of the search in one window `[_, E1]` with jump `J`: arcs `(A i, B i)`, current
point `e`, `prev` the previous `e + J`. -/
inductive Chain {ι : Type*} (A B : ι → ℝ) (J E1 : ℝ) : ℝ → Option ℝ → Prop
  | done {e prev} : E1 < e + J → Chain A B J E1 e prev
  | step {e prev} (k : ι) : e + J ≤ E1 → A k < e + J → e < B k →
      (∀ p, prev = some p → p ≤ A k) → Chain A B J E1 (B k) (some (e + J)) →
      Chain A B J E1 e prev

/-- P2: if on the window every time that is good for the untracked runners lies in a tracked arc,
then some branch of the search passes the window. -/
theorem chain_exists {ι : Type*} (A B : ι → ℝ) (J E0 E1 : ℝ) 
    (Good : ℝ → Prop) (hjump : ∀ e, E0 ≤ e → e + J ≤ E1 → ∃ t ∈ Icc e (e + J), Good t)
    (hbad : ∀ t ∈ Icc E0 E1, Good t → ∃ k, A k < t ∧ t < B k)
    (hfin : {k : ι | A k < E1 ∧ E0 < B k}.Finite) :
    Chain A B J E1 E0 none := by
  have main : ∀ (n : ℕ) (e : ℝ) (prev : Option ℝ), E0 ≤ e →
      {k : ι | A k < E1 ∧ e < B k}.ncard = n →
      (∀ p, prev = some p → ∀ k, A k < p → B k ≤ e) → Chain A B J E1 e prev := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro e prev he hn hinv
      by_cases hend : E1 < e + J
      · exact Chain.done hend
      have hle : e + J ≤ E1 := not_lt.1 hend
      obtain ⟨t, ht, hg⟩ := hjump e he hle
      obtain ⟨k0, hk0, hk0'⟩ := hbad t ⟨le_trans he ht.1, le_trans ht.2 hle⟩ hg
      -- candidates
      set S := {k : ι | A k < e + J ∧ e < B k} with hS
      have hSfin : S.Finite := hfin.subset (fun k hk =>
        ⟨lt_of_lt_of_le hk.1 hle, lt_of_le_of_lt he hk.2⟩)
      have hSne : S.Nonempty :=
        ⟨k0, lt_of_lt_of_le hk0 ht.2, lt_of_le_of_lt ht.1 hk0'⟩
      obtain ⟨k, hk, hmax⟩ := Set.exists_max_image S B hSfin hSne
      have hprev : ∀ p, prev = some p → p ≤ A k := by
        intro p hp
        by_contra h
        exact absurd (hinv p hp k (not_le.1 h)) (not_le.2 hk.2)
      refine Chain.step k hle hk.1 hk.2 hprev ?_
      have hfine : {k : ι | A k < E1 ∧ e < B k}.Finite :=
        hfin.subset (fun i hi => ⟨hi.1, lt_of_le_of_lt he hi.2⟩)
      have hsub : {i : ι | A i < E1 ∧ B k < B i} ⊂ {i : ι | A i < E1 ∧ e < B i} := by
        refine ⟨fun i hi => ⟨hi.1, lt_trans hk.2 hi.2⟩, fun h => ?_⟩
        have : k ∈ {i : ι | A i < E1 ∧ e < B i} := ⟨lt_of_lt_of_le hk.1 hle, hk.2⟩
        exact lt_irrefl _ (h this).2
      have hlt := Set.ncard_lt_ncard hsub hfine
      rw [hn] at hlt
      refine ih _ hlt (B k) (some (e + J)) (le_of_lt (lt_of_le_of_lt he hk.2)) rfl ?_
      intro p hp i hi
      obtain rfl := Option.some.inj hp
      by_cases h : e < B i
      · exact hmax i ⟨hi, h⟩
      · exact le_trans (not_lt.1 h) hk.2.le
  exact main _ E0 none le_rfl rfl (by simp)

/-- The arcs of finitely many tracked runners meeting a bounded window are finitely many, so
`chain_exists` applies to the arcs `((m-δ)ρ_i - φ_i ρ_i, (m+δ)ρ_i - φ_i ρ_i)`. -/
theorem arcs_finite {ι : Type*} [Finite ι] (ρ φ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (δ E0 E1 : ℝ) :
    {k : ι × ℤ | ((k.2:ℝ) - δ) * ρ k.1 - φ k.1 * ρ k.1 < E1 ∧
      E0 < ((k.2:ℝ) + δ) * ρ k.1 - φ k.1 * ρ k.1}.Finite := by
  have hfin : (⋃ i : ι, (fun m : ℤ => (i, m)) ''
      Set.Icc ⌊E0 / ρ i + φ i - δ⌋ ⌈E1 / ρ i + φ i + δ⌉).Finite :=
    Set.finite_iUnion fun i => (Set.finite_Icc _ _).image _
  refine hfin.subset ?_
  rintro ⟨i, m⟩ ⟨h1, h2⟩
  have hr := hρ i
  refine Set.mem_iUnion.2 ⟨i, m, ⟨?_, ?_⟩, rfl⟩
  · apply Int.floor_le_iff.2
    have : E0 / ρ i < m + δ - φ i := by
      rw [div_lt_iff₀ hr]; nlinarith
    linarith
  · apply Int.le_ceil_iff.2
    have : (m:ℝ) - δ - φ i < E1 / ρ i := by
      rw [lt_div_iff₀ hr]; nlinarith
    linarith

/-- The arcs describe the bad set. -/
theorem bad_iff_arc {δ ρ φ t : ℝ} (hρ : 0 < ρ) :
    nd (t / ρ + φ) < δ ↔ ∃ m : ℤ, ((m:ℝ) - δ) * ρ - φ * ρ < t ∧ t < ((m:ℝ) + δ) * ρ - φ * ρ := by
  have e : t / ρ * ρ = t := div_mul_cancel₀ _ hρ.ne'
  constructor
  · intro h
    refine ⟨round (t / ρ + φ), ?_⟩
    unfold nd at h
    rw [abs_lt] at h
    have a := mul_lt_mul_of_pos_right h.1 hρ
    have b := mul_lt_mul_of_pos_right h.2 hρ
    constructor <;> nlinarith
  · rintro ⟨m, h1, h2⟩
    have h3 : |t / ρ + φ - m| < δ := by
      rw [abs_lt]
      have a : (m:ℝ) - δ - φ < t / ρ := by rw [lt_div_iff₀ hρ]; nlinarith
      have b : t / ρ < (m:ℝ) + δ - φ := by rw [div_lt_iff₀ hρ]; nlinarith
      constructor <;> linarith
    exact lt_of_le_of_lt (round_le _ _) h3

/-- Only arcs with `m ≥ 0` can have a positive right end when the offset is nonnegative. -/
theorem arc_index_nonneg {δ ρ φ e : ℝ} {m : ℤ} (hρ : 0 < ρ) (hφ : 0 ≤ φ) (he : 0 ≤ e)
    (hδ : δ < 1) (h : e < ((m:ℝ) + δ) * ρ - φ * ρ) : 0 ≤ m := by
  have h1 : 0 < ((m:ℝ) + δ - φ) * ρ := by nlinarith
  have h2 : 0 < (m:ℝ) + δ - φ := pos_of_mul_pos_left h1 hρ.le
  have h3 : (-1:ℝ) < m := by linarith
  have h4 : (-1:ℤ) < m := by exact_mod_cast h3
  omega

/-! ## Vertex tests -/

/-- A linear form that is `≤ 0` on the vertices is `≤ 0` on the cell (pruning test). -/
theorem le_zero_on_hull {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E →ₗ[ℝ] ℝ) (V : Set E)
    (h : ∀ v ∈ V, f v ≤ 0) : ∀ x ∈ convexHull ℝ V, f x ≤ 0 := by
  have : convexHull ℝ V ⊆ {x | f x ≤ 0} :=
    convexHull_min h (convex_halfSpace_le f.isLinear 0)
  exact fun x hx => this hx

/-! ## P3: choice of constraints -/

/-- Bad on every window implies bad on any chosen subfamily. -/
theorem bad_on_subfamily {α : Type*} (Bad : α → Prop) (W V : Set α) (h : V ⊆ W)
    (hb : ∀ w ∈ W, Bad w) : ∀ w ∈ V, Bad w := fun w hw => hb w (h hw)

/-- A cell may be split along any linear form into two closed halves. -/
theorem split_cover {α : Type*} (f : α → ℝ) (S : Set α) :
    S ⊆ (S ∩ {x | 0 ≤ f x}) ∪ (S ∩ {x | f x ≤ 0}) := fun x hx =>
  (le_total 0 (f x)).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)

/-! ## P0: only full-dimensional cells matter -/

/-- The set of bad configurations `(ρ, y)` is open. Windows are `(j, lo, hi)`. -/
theorem isOpen_badConfig {n : ℕ} (δ : ℝ) (W : List (ℝ × ℝ × ℝ)) :
    IsOpen {c : (Fin n → ℝ) × (Fin n → ℝ) | (∀ i, 0 < c.1 i) ∧
      ∀ w ∈ W, ∀ s ∈ Icc w.2.1 w.2.2, ∃ i, nd ((s + w.1 * c.2 i) / c.1 i) < δ} := by
  rw [isOpen_iff_mem_nhds]
  rintro c ⟨hpos, hbad⟩
  have hp : ∀ᶠ d : (Fin n → ℝ) × (Fin n → ℝ) in nhds c, ∀ i, 0 < d.1 i := by
    rw [Filter.eventually_all]
    intro i
    exact (((continuous_apply i).comp continuous_fst).tendsto c).eventually
      (lt_mem_nhds (hpos i))
  have hw : ∀ᶠ d : (Fin n → ℝ) × (Fin n → ℝ) in nhds c, ∀ w ∈ {w | w ∈ W},
      ∀ s ∈ Icc w.2.1 w.2.2, ∃ i, nd ((s + w.1 * d.2 i) / d.1 i) < δ := by
    rw [Filter.eventually_all_finite (List.finite_toSet W)]
    intro w hw
    refine isCompact_Icc.eventually_forall_of_forall_eventually (fun s hs => ?_)
    obtain ⟨i, hi⟩ := hbad w hw s hs
    have hcont : ContinuousAt (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ =>
        nd ((z.2 + w.1 * z.1.2 i) / z.1.1 i)) (c, s) := by
      refine continuous_nd.continuousAt.comp (ContinuousAt.div ?_ ?_ (hpos i).ne')
      · exact (by fun_prop : Continuous fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ =>
          z.2 + w.1 * z.1.2 i).continuousAt
      · exact (by fun_prop : Continuous fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ =>
          z.1.1 i).continuousAt
    exact (hcont.eventually (gt_mem_nhds hi)).mono (fun z hz => ⟨i, hz⟩)
  exact Filter.mem_of_superset (hp.and hw) (fun d hd => ⟨hd.1, fun w hw' => hd.2 w hw'⟩)

/-- A hyperplane of a real normed space has empty interior. -/
lemma dense_compl_hyperplane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →L[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ) : Dense {x | f x ≠ c} := by
  have : {x | f x ≠ c} = (f ⁻¹' {c})ᶜ := rfl
  rw [this, ← interior_eq_empty_iff_dense_compl]
  have ho : IsOpenMap f := by
    refine f.isOpenMap_of_ne_zero hf
  rw [← ho.preimage_interior_eq_interior_preimage f.continuous]
  simp

/-- P0: if the bad set `U` is open and meets a root `R` that lies in the closure of its interior,
then it has a point in the interior of `R` off countably many given hyperplanes. -/
theorem exists_generic_bad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ι : Type*} [Countable ι] (f : ι → E →L[ℝ] ℝ) (c : ι → ℝ) (hf : ∀ k, f k ≠ 0)
    (U R : Set E) (hU : IsOpen U) (x : E) (hxU : x ∈ U) (hx : x ∈ closure (interior R)) :
    ∃ y ∈ U, y ∈ interior R ∧ ∀ k, f k y ≠ c k := by
  have hd : Dense (⋂ k, {y | f k y ≠ c k}) :=
    dense_iInter_of_isOpen
      (fun k => isOpen_ne_fun (f k).continuous continuous_const)
      (fun k => dense_compl_hyperplane (f k) (hf k) (c k))
  have hne : (U ∩ interior R).Nonempty := mem_closure_iff.1 hx U hU hxU
  obtain ⟨y, hy3, hy1, hy2⟩ := hd.exists_mem_open (hU.inter isOpen_interior) hne
  exact ⟨y, hy1, hy2, fun k => Set.mem_iInter.1 hy3 k⟩

end RiffordN5
