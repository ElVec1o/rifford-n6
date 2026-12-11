module

public import LRSpectrumFull.RiffordN5.Rules

@[expose] public section


/-!
# Lemma M (multiplicity jump)

A group of runners `(ρ i, φ i)` with multiplicities `n i ≥ 1`, and `C ≥ 0`. Put
`J = Σ 2δ n_i ρ_i + (1 + Σ n_i) C`. If `J ≤ n_i ρ_i` for every `i`, every closed interval of length
`≥ J` contains a closed subinterval of length `C` on which all runners of the group are good.
-/

open CoveringAtInfinity Set MeasureTheory

namespace RiffordN5

/-- Greedy form: with strict room, some subinterval of length `C` of `[a, b]` is good. -/
lemma multi_greedy {ι : Type*} [Fintype ι] {δ C a b : ℝ} (hδ : 0 < δ) (ρ φ : ι → ℝ) (n : ι → ℕ)
    (hρ : ∀ i, 0 < ρ i) (hC : 0 ≤ C) (hab : a + C ≤ b)
    (hlen : ∑ i, (n i : ℝ) * (2 * δ * ρ i) + C * ∑ i, (n i : ℝ) + C ≤ b - a)
    (hstrict : 0 < C ∨ ∑ i, (n i : ℝ) * (2 * δ * ρ i) < b - a)
    (hup : ∀ i, b - a ≤ (n i : ℝ) * ρ i) :
    ∃ c, a ≤ c ∧ c + C ≤ b ∧ ∀ t ∈ Icc c (c + C), ∀ i, δ ≤ nd (t / ρ i + φ i) := by
  classical
  by_contra hcon
  set A : ι × ℤ → ℝ := fun k => ((k.2:ℝ) - δ) * ρ k.1 - φ k.1 * ρ k.1 with hA
  set B : ι × ℤ → ℝ := fun k => ((k.2:ℝ) + δ) * ρ k.1 - φ k.1 * ρ k.1 with hB
  set U : Set ℝ := ⋃ i, badSet δ (ρ i) (φ i) with hU
  have hfin : {k : ι × ℤ | A k < b ∧ a < B k}.Finite := arcs_finite ρ φ hρ δ a b
  have arc_sub : ∀ k : ι × ℤ, Ioo (A k) (B k) ⊆ U := by
    intro k t ht
    refine mem_iUnion.2 ⟨k.1, ?_⟩
    exact (bad_iff_arc (hρ k.1)).2 ⟨k.2, ht.1, ht.2⟩
  have Ufin : ∀ c, volume (U ∩ Ioc a c) ≠ ⊤ := fun c =>
    ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)
  -- measure of the bad set
  have Uvol : ∀ c, c ≤ b → (volume (U ∩ Ioc a c)).toReal ≤ ∑ i, (n i : ℝ) * (2 * δ * ρ i) := by
    intro c hc
    have h1 : volume (U ∩ Ioc a c) ≤ ∑ i, ENNReal.ofReal ((n i : ℝ) * (2 * δ * ρ i)) := by
      have e : U ∩ Ioc a c = ⋃ i, (badSet δ (ρ i) (φ i) ∩ Ioc a c) := by
        rw [hU, iUnion_inter]
      rw [e]
      refine le_trans (measure_iUnion_fintype_le _ _) (Finset.sum_le_sum fun i _ => ?_)
      refine le_trans (measure_mono (inter_subset_inter_right _ (Ioc_subset_Ioc_right ?_)))
        (vol_periods hδ.le (hρ i) a (n i))
      have := hup i; linarith
    have h2 : ∀ i ∈ (Finset.univ : Finset ι), (0:ℝ) ≤ (n i : ℝ) * (2 * δ * ρ i) := fun i _ => by
      have := hρ i; positivity
    rw [← ENNReal.ofReal_sum_of_nonneg h2] at h1
    exact ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg h2) h1
  -- arcs starting inside the interval
  have count : ∀ T : Finset (ι × ℤ), (∀ k ∈ T, a < A k ∧ A k < b) → (T.card : ℝ) ≤ ∑ i, (n i : ℝ) := by
    intro T hT
    have h1 : T.card ≤ ∑ i, n i := by
      have hsub : T ⊆ Finset.univ.biUnion (fun i : ι =>
          (Finset.Ioc ⌊a / ρ i + φ i + δ⌋ (⌊a / ρ i + φ i + δ⌋ + n i)).image (fun m => (i, m))) := by
        intro k hk
        obtain ⟨h1, h2⟩ := hT k hk
        have hr := hρ k.1
        rw [Finset.mem_biUnion]
        refine ⟨k.1, Finset.mem_univ _, Finset.mem_image.2 ⟨k.2, ?_, rfl⟩⟩
        have l1 : a / ρ k.1 + φ k.1 + δ < k.2 := by
          have : a / ρ k.1 < k.2 - δ - φ k.1 := by
            rw [div_lt_iff₀ hr]; simp only [hA] at h1; nlinarith
          linarith
        have l2 : (k.2:ℝ) < a / ρ k.1 + φ k.1 + δ + n k.1 := by
          have h3 : A k < a + n k.1 * ρ k.1 := by have := hup k.1; linarith
          have : (k.2:ℝ) - δ - φ k.1 - n k.1 < a / ρ k.1 := by
            rw [lt_div_iff₀ hr]; simp only [hA] at h3; nlinarith
          linarith
        rw [Finset.mem_Ioc]
        constructor
        · exact Int.floor_lt.2 l1
        · have : k.2 - (n k.1 : ℤ) ≤ ⌊a / ρ k.1 + φ k.1 + δ⌋ := by
            rw [Int.le_floor]; push_cast; linarith
          omega
      refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le
        (Finset.sum_le_sum fun i _ => le_trans Finset.card_image_le ?_))
      rw [Int.card_Ioc]; omega
    exact_mod_cast h1
  -- the greedy chain
  have main : ∀ (N : ℕ) (c : ℝ) (T : Finset (ι × ℤ)), a ≤ c → c + C ≤ b →
      {k : ι × ℤ | A k < b ∧ c < B k}.ncard = N →
      (∀ k ∈ T, a < A k ∧ A k < b ∧ B k ≤ c) →
      c - a ≤ (volume (U ∩ Ioc a c)).toReal + C * T.card → False := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro c T hac hcb hN hT hinv
      have hbad : ∃ t ∈ Icc c (c + C), ∃ i, nd (t / ρ i + φ i) < δ := by
        by_contra h
        refine hcon ⟨c, hac, hcb, fun t ht i => ?_⟩
        by_contra h'
        exact h ⟨t, ht, i, not_le.1 h'⟩
      obtain ⟨t, ht, i, hti⟩ := hbad
      obtain ⟨m, m1, m2⟩ := (bad_iff_arc (hρ i)).1 hti
      set k : ι × ℤ := (i, m) with hk
      have kA : A k < t := m1
      have kB : t < B k := m2
      have hAB : A k < B k := lt_trans kA kB
      have hcB : c < B k := lt_of_le_of_lt ht.1 kB
      have hAc : A k < c + C := lt_of_lt_of_le kA ht.2
      have hAb : A k < b := lt_of_lt_of_le hAc hcb
      set c' := min (B k) b with hc'
      have hcc' : c ≤ c' := le_min hcB.le (le_trans (by linarith) hcb)
      have hc'b : c' ≤ b := min_le_right _ _
      have hkT : k ∉ T := fun h => absurd (hT k h).2.2 (not_le.2 hcB)
      set T' := if c < A k then insert k T else T with hT'
      have hT'mem : ∀ q ∈ T', a < A q ∧ A q < b ∧ B q ≤ B k := by
        intro q hq
        by_cases h : c < A k
        · rw [hT', if_pos h, Finset.mem_insert] at hq
          rcases hq with rfl | hq
          · exact ⟨lt_of_le_of_lt hac h, hAb, le_rfl⟩
          · exact ⟨(hT q hq).1, (hT q hq).2.1, le_trans (hT q hq).2.2 hcB.le⟩
        · rw [hT', if_neg h] at hq
          exact ⟨(hT q hq).1, (hT q hq).2.1, le_trans (hT q hq).2.2 hcB.le⟩
      -- new invariant at c'
      have hinv' : c' - a ≤ (volume (U ∩ Ioc a c')).toReal + C * T'.card := by
        set d := max (A k) c with hd
        have hdc : c ≤ d := le_max_right _ _
        have hdc' : d ≤ c' := max_le (le_min hAB.le hAb.le) hcc'
        have hgap : d - c ≤ C * (T'.card : ℝ) - C * T.card := by
          by_cases h : c < A k
          · rw [hT', if_pos h, Finset.card_insert_of_notMem hkT, hd, max_eq_left h.le]
            push_cast; linarith
          · rw [hT', if_neg h, hd, max_eq_right (not_lt.1 h)]; linarith
        have hmeas : (volume (U ∩ Ioc a c)).toReal + (c' - d) ≤ (volume (U ∩ Ioc a c')).toReal := by
          have hsub : (U ∩ Ioc a c) ∪ Ioo d c' ⊆ U ∩ Ioc a c' := by
            rintro x (⟨hx, h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨hx, h1, le_trans h2 hcc'⟩
            · refine ⟨arc_sub k ⟨lt_of_le_of_lt (le_max_left _ _) h1,
                lt_of_lt_of_le h2 (min_le_left _ _)⟩, ?_, h2.le⟩
              exact lt_of_le_of_lt (le_trans hac hdc) h1
          have hdisj : Disjoint (U ∩ Ioc a c) (Ioo d c') := by
            rw [Set.disjoint_left]
            rintro x ⟨_, _, h2⟩ ⟨h3, _⟩
            exact absurd h2 (not_le.2 (lt_of_le_of_lt hdc h3))
          have h := measure_mono (μ := volume) hsub
          rw [measure_union hdisj measurableSet_Ioo, Real.volume_Ioo] at h
          have := ENNReal.toReal_mono (Ufin c') h
          rwa [ENNReal.toReal_add (Ufin c) ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal (by linarith)] at this
        linarith
      by_cases hnext : B k + C ≤ b
      · have hc'B : c' = B k := min_eq_left (by linarith)
        rw [hc'B] at hinv'
        have hfine : {q : ι × ℤ | A q < b ∧ c < B q}.Finite :=
          hfin.subset (fun q hq => ⟨hq.1, lt_of_le_of_lt hac hq.2⟩)
        have hsub : {q : ι × ℤ | A q < b ∧ B k < B q} ⊂ {q : ι × ℤ | A q < b ∧ c < B q} := by
          refine ⟨fun q hq => ⟨hq.1, lt_trans hcB hq.2⟩, fun h => ?_⟩
          have : k ∈ {q : ι × ℤ | A q < b ∧ c < B q} := ⟨hAb, hcB⟩
          exact lt_irrefl _ (h this).2
        have hlt := Set.ncard_lt_ncard hsub hfine
        rw [hN] at hlt
        exact ih _ hlt (B k) T' (le_trans hac hcB.le) hnext rfl hT'mem hinv'
      · have h1 := Uvol c' hc'b
        have h2 := count T' (fun q hq => ⟨(hT'mem q hq).1, (hT'mem q hq).2.1⟩)
        have h3 : C * (T'.card : ℝ) ≤ C * ∑ i, (n i : ℝ) := mul_le_mul_of_nonneg_left h2 hC
        have h4 : b - C ≤ c' := le_min (by linarith [not_le.1 hnext]) (by linarith)
        rcases hstrict with hs | hs
        · have : b - C < c' := lt_min (by linarith [not_le.1 hnext]) (by linarith)
          linarith
        · rcases eq_or_lt_of_le hC with h0 | h0
          · have e : c' = b := le_antisymm hc'b (by linarith)
            rw [← h0] at hinv'
            linarith
          · have : b - C < c' := lt_min (by linarith [not_le.1 hnext]) (by linarith)
            linarith
  refine main _ a ∅ le_rfl hab rfl (by simp) ?_
  simp

/-- **Lemma M.** -/
theorem multi_jump {ι : Type*} [Fintype ι] {δ C a b : ℝ} (hδ : 0 < δ) (ρ φ : ι → ℝ) (n : ι → ℕ)
    (hρ : ∀ i, 0 < ρ i) (hn : ∀ i, 1 ≤ n i) (hC : 0 ≤ C)
    (J : ℝ) (hJ : J = ∑ i, (n i : ℝ) * (2 * δ * ρ i) + (1 + ∑ i, (n i : ℝ)) * C)
    (hlen : J ≤ b - a) (hup : ∀ i, J ≤ (n i : ℝ) * ρ i) :
    ∃ c, a ≤ c ∧ c + C ≤ b ∧ ∀ t ∈ Icc c (c + C), ∀ i, δ ≤ nd (t / ρ i + φ i) := by
  have hS : 0 ≤ ∑ i, (n i : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  have hM : 0 ≤ ∑ i, (n i : ℝ) * (2 * δ * ρ i) :=
    Finset.sum_nonneg fun i _ => by have := hρ i; positivity
  have hCS : 0 ≤ C * ∑ i, (n i : ℝ) := mul_nonneg hC hS
  have eJ : J = ∑ i, (n i : ℝ) * (2 * δ * ρ i) + C * ∑ i, (n i : ℝ) + C := by rw [hJ]; ring
  have hCJ : C ≤ J := by linarith
  have hJ0 : 0 ≤ J := le_trans hC hCJ
  -- work in `[a, a + J]`
  suffices h : ∃ c, a ≤ c ∧ c + C ≤ a + J ∧ ∀ t ∈ Icc c (c + C), ∀ i, δ ≤ nd (t / ρ i + φ i) by
    obtain ⟨c, h1, h2, h3⟩ := h
    exact ⟨c, h1, by linarith, h3⟩
  have e : a + J - a = J := by ring
  rcases eq_or_lt_of_le hC with h0 | h0
  swap
  · exact multi_greedy hδ ρ φ n hρ hC (by linarith) (by rw [e, ← eJ]) (Or.inl h0)
      (fun i => by rw [e]; exact hup i)
  subst h0
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨a, le_rfl, by linarith, fun t _ i => (hι.false i).elim⟩
  have hMpos : 0 < ∑ i, (n i : ℝ) * (2 * δ * ρ i) := by
    refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
    have := hρ i
    have : (0:ℝ) < n i := by exact_mod_cast hn i
    positivity
  have eJ' : J = ∑ i, (n i : ℝ) * (2 * δ * ρ i) := by rw [eJ]; ring
  set f : ℝ → ℝ := fun t => Finset.univ.inf' Finset.univ_nonempty (fun i => nd (t / ρ i + φ i))
    with hf
  have hfc : Continuous f := by
    refine Continuous.finset_inf'_apply _ (fun i _ => ?_)
    exact continuous_nd.comp (by fun_prop)
  obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (show a ≤ a + J by linarith)) hfc.continuousOn
  have key : δ ≤ f t0 := by
    by_contra h
    have h' : f t0 < δ := not_le.1 h
    obtain ⟨δ', d1, d2⟩ := exists_between (max_lt h' hδ)
    have dpos : 0 < δ' := lt_of_le_of_lt (le_max_right _ _) d1
    have hsum : ∑ i, (n i : ℝ) * (2 * δ' * ρ i) < J := by
      rw [eJ']
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => ?_)
      have := hρ i
      have : (0:ℝ) < n i := by exact_mod_cast hn i
      refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (by linarith) (hρ i)) this
    obtain ⟨c, c1, c2, c3⟩ := multi_greedy (C := 0) (a := a) (b := a + J) dpos ρ φ n hρ le_rfl
      (by linarith) (by rw [e]; linarith) (Or.inr (by rw [e]; exact hsum))
      (fun i => by rw [e]; exact hup i)
    have hc : δ' ≤ f c := Finset.le_inf' _ _ (fun i _ => c3 c ⟨le_rfl, by linarith⟩ i)
    have := hmax (show c ∈ Icc a (a + J) from ⟨c1, by linarith⟩)
    exact absurd (le_trans hc this) (not_le.2 (lt_of_le_of_lt (le_max_left _ _) d1))
  refine ⟨t0, ht0.1, by linarith [ht0.2], fun t ht i => ?_⟩
  have : t = t0 := le_antisymm (by linarith [ht.2]) ht.1
  rw [this]
  exact le_trans key (Finset.inf'_le _ (Finset.mem_univ i))

end RiffordN5
