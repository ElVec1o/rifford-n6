module

public import LRSpectrumFull.RiffordN6.Cluster

@[expose] public section


/-!
# `N₆ = 2`, conditional on the search statements `U`, `P1`, `P2a` and the list `L2.3`

Plan of FABLE_N6F section 6 (accounting) and 7.1 (statements), at level `δ₆ = 1/8`:

* `U_stmt`: the unit frame, `z₁ ∈ [1, 47/7]` (root `7/47 ≤ ρ₂ ≤ 1`, sorted speeds);
* `lemma_U` (FABLE_N6F 1.3): `z₁ ≥ 47/7`, `z₂ ≥ (89/9) z₁` is covered in the first round,
  given `St(5; {2,3,4,5} × {0})` (the list `L2.3`);
* `P1_stmt = St(6; W_3)` and `P2a_stmt = St(6; W_2)` on the root `9/89 ≤ ρ₂ ≤ 1`, sorted speeds,
  phases in `[0,1]`, linked to `z` by `lemma_W'` (FABLE_N6C 3.1, integer origin `p`):
  `W_3`, `p = 1`: `z₁ ∈ [47/7, 9]`; `W_2`, `p = 2`: `z₁ ∈ [9, 79/7]`;
  `W_3`, `p ≥ 2`: `z₁ ∈ [(40p-1)/7, 8p+1]`, which tile `[79/7, ∞)`.
-/

open CoveringAtInfinity Set

namespace RiffordN6

open RiffordN5 (nd_add_int le_nd_of_Icc)

/-! ## Statements -/

/-- `z` is covered in two rounds at level `1/8`, written with `nd`. -/
def UnitGood (z : Fin 6 → ℝ) : Prop :=
  ∃ k : ℕ, k < 2 ∧ ∃ s : ℝ, (k:ℝ) + 1/8 ≤ s ∧ s ≤ (k:ℝ) + 7/8 ∧ ∀ i, 1/8 ≤ nd (s * z i)

/-- Search statement `U` (unit frame, root `7/47 ≤ ρ₂ ≤ 1`, `0 < ρ₇ ≤ … ≤ ρ₂`). -/
def U_stmt : Prop :=
  ∀ z : Fin 6 → ℝ, Monotone z → 1 ≤ z 0 → z 0 ≤ 47/7 → UnitGood z

/-- `W_3`, in the order of FABLE_N6F 7.1. -/
def W3 : List Entry :=
  [(1,0), (2,0), (3,0), (4,0), (5,-1), (1,1), (2,1), (3,1), (4,1), (2,-1), (3,-1), (4,-1)]

/-- `W_2`, in the order of FABLE_N6F 7.1. -/
def W2 : List Entry :=
  [(1,0), (2,0), (3,0), (4,-1), (7,0), (8,0), (1,1), (2,1), (3,1), (6,1), (7,1), (5,3), (5,4),
   (2,-1), (3,-1), (7,-1), (8,-1)]

/-- The list `L2.3 = {2,3,4,5} × {0}` of Lemma U. -/
def L23 : List Entry := [(2,0), (3,0), (4,0), (5,0)]

/-- `St(6; W)` on the searched root: `9/89 ≤ ρ₂ ≤ 1`, `0 < ρ₆ ≤ … ≤ ρ₂`, `0 ≤ y_i ≤ ρ_i`,
i.e. sorted speeds `1 ≤ w₂ ≤ 89/9` and phases `X_i = y_i/ρ_i ∈ [0,1]`. -/
def PhaseStmt (W : List Entry) : Prop :=
  ∀ w : Fin 5 → ℝ, Monotone w → 1 ≤ w 0 → w 0 ≤ 89/9 →
    ∀ X : Fin 5 → ℝ, (∀ i, X i ∈ Icc (0:ℝ) 1) →
      ∃ e ∈ W, ∃ τ : ℝ, (e.2:ℝ) + 1/8 ≤ τ ∧ τ ≤ (e.2:ℝ) + 7/8 ∧
        ∀ i, 1/8 ≤ nd ((e.1:ℝ) * X i + τ * w i)

/-- Search statement `P1 = St(6; W_3)`. -/
def P1_stmt : Prop := PhaseStmt W3
/-- Search statement `P2a = St(6; W_2)`. -/
def P2a_stmt : Prop := PhaseStmt W2

/-! ## Lemma U -/

lemma exists_n (x : ℝ) (hx : 47/7 ≤ x) :
    ∃ n : ℕ, 1 ≤ n ∧ 40 * (n:ℝ) + 7 ≤ 7 * x ∧ x ≤ 16 * n + 1 := by
  by_cases h : x ≤ 17
  · exact ⟨1, le_rfl, by push_cast; linarith, by push_cast; linarith⟩
  have h' : 17 < x := not_le.1 h
  refine ⟨⌈(x - 1) / 16⌉₊, ?_, ?_, ?_⟩
  · have : (0:ℝ) < ⌈(x - 1) / 16⌉₊ :=
      lt_of_lt_of_le (by linarith) (Nat.le_ceil ((x - 1) / 16))
    exact Nat.one_le_iff_ne_zero.2 (by exact_mod_cast this.ne')
  · have := Nat.ceil_lt_add_one (show 0 ≤ (x - 1) / 16 by linarith)
    linarith
  · have := Nat.le_ceil ((x - 1) / 16)
    linarith

lemma L23_spec : ∀ e ∈ L23, 2 ≤ e.1 ∧ e.1 ≤ 5 ∧ e.2 = 0 := by decide

/-- **Lemma U** (FABLE_N6F 1.3). -/
theorem lemma_U (hL : St 4 L23) (z : Fin 6 → ℝ) (hz : Monotone z) (h0 : 47/7 ≤ z 0)
    (h1 : 89/9 * z 0 ≤ z 1) : UnitGood z := by
  obtain ⟨n, hn1, hn2, hn3⟩ := exists_n (z 0) h0
  set a := z 0 with ha_def
  set b := z 1 with hb_def
  have ha : 0 < a := by linarith
  have hb : 0 < b := by nlinarith
  set r := a / b with hr_def
  have hr0 : 0 < r := div_pos ha hb
  have hr : r ≤ 9/89 := by rw [hr_def, div_le_iff₀ hb]; linarith
  set t0 := ((n:ℝ) + (1 - r) / 16) / a with ht0
  have hle : ∀ i : Fin 4, b ≤ z ⟨i.1 + 2, by omega⟩ :=
    fun i => hz (show (⟨1, by norm_num⟩ : Fin 6) ≤ ⟨i.1 + 2, by omega⟩ from Fin.mk_le_mk.2 (by omega))
  obtain ⟨e, he, s, hA, hB, hc, hF, hT⟩ := lemma_ICW_interval (ι := Unit) L23 hL b 0
    (fun i => z ⟨i.1 + 2, by omega⟩) (fun _ => 0) hb hle (fun _ => a) (fun _ => 0)
    (fun _ => ha) (fun _ => 1/8) (fun _ => 7/8) (fun e _ => (e.1:ℤ) * n) t0 (by
      intro t ht e he
      obtain ⟨j2, j5, e0⟩ := L23_spec e he
      have j2' : (2:ℝ) ≤ e.1 := by exact_mod_cast j2
      have j5' : (e.1:ℝ) ≤ 5 := by exact_mod_cast j5
      have e0' : (e.2:ℝ) = 0 := by exact_mod_cast e0
      have hu1 : (n:ℝ) + (1 - r) / 16 ≤ t * a := by
        have := mul_le_mul_of_nonneg_right ht.1 ha.le
        rwa [ht0, div_mul_cancel₀ _ ha.ne'] at this
      have hu2 : t * a ≤ (n:ℝ) + (1 - r) / 16 + r := by
        have := mul_le_mul_of_nonneg_right ht.2 ha.le
        rwa [ht0, add_mul, div_mul_cancel₀ _ ha.ne', one_div_mul_eq_div] at this
      have E1 : ((e.1:ℝ) * t + ((e.2:ℝ) + 1/8) / b) * a = e.1 * (t * a) + r / 8 := by
        rw [e0', hr_def]; field_simp; ring
      have E2 : ((e.1:ℝ) * t + ((e.2:ℝ) + 7/8) / b) * a = e.1 * (t * a) + 7 * r / 8 := by
        rw [e0', hr_def]; field_simp; ring
      have p1 := mul_le_mul_of_nonneg_left hu1 (by linarith : (0:ℝ) ≤ e.1)
      have p2 := mul_le_mul_of_nonneg_left hu2 (by linarith : (0:ℝ) ≤ e.1)
      have q1 : 0 ≤ ((e.1:ℝ) - 2) * (1 - r) := mul_nonneg (by linarith) (by linarith)
      have q2 : 0 ≤ (5 - (e.1:ℝ)) * ((1 - r) / 16 + r) := mul_nonneg (by linarith) (by linarith)
      have q3 : 0 ≤ ((e.1:ℝ) - 2) * n := mul_nonneg (by linarith) (by positivity)
      have q4 : 0 ≤ (5 - (e.1:ℝ)) * n := mul_nonneg (by linarith) (by positivity)
      have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
      -- the two key inequalities, multiplied by `a`
      have K1 : (e.1:ℝ) * n + 1/8 ≤ ((e.1:ℝ) * t + ((e.2:ℝ) + 1/8) / b) * a := by
        rw [E1]; nlinarith
      have K2 : ((e.1:ℝ) * t + ((e.2:ℝ) + 7/8) / b) * a ≤ (e.1:ℝ) * n + 7/8 := by
        rw [E2]; nlinarith
      have G1 : gapLo e.1 ((e.1:ℤ) * n) a 0 ≤ e.1 * t + ((e.2:ℝ) + 1/8) / b := by
        unfold gapLo; rw [div_le_iff₀ ha]; push_cast; linarith
      have G2 : e.1 * t + ((e.2:ℝ) + 7/8) / b ≤ gapHi e.1 ((e.1:ℤ) * n) a 0 := by
        unfold gapHi; rw [le_div_iff₀ ha]; push_cast; linarith
      refine ⟨?_, ?_, fun _ => ⟨G1, G2⟩⟩
      · -- `1/8 ≤ (j n + 1/8)/a`, as `a ≤ 16 n + 1 ≤ 8 j n + 1`
        rw [← div_le_iff₀ ha] at K1
        refine le_trans ?_ K1
        rw [le_div_iff₀ ha]; nlinarith
      · rw [← le_div_iff₀ ha] at K2
        refine le_trans K2 ?_
        rw [div_le_iff₀ ha]; nlinarith)
  refine ⟨0, by norm_num, s, by simpa using hA, by simpa using hB, fun i => ?_⟩
  match i with
  | ⟨0, _⟩ => simpa using hT ()
  | ⟨1, _⟩ => simpa using hc
  | ⟨k + 2, hk⟩ => simpa using hF ⟨k, by omega⟩

/-! ## Lemma W′ (integer origin `p`) -/

/-- **Lemma W′** (FABLE_N6C 3.1) for an integer origin `p` and a list whose every window
`r = j p + κ` lies in a round `k ∈ {0,1}` (`(k + 1/8) z₁ ≤ r + 1/8`, `r + 7/8 ≤ (k + 7/8) z₁`). -/
theorem lemma_W' (W : List Entry) (hW : PhaseStmt W) (z : Fin 6 → ℝ) (hz : Monotone z)
    (h1 : 1 ≤ z 0) (hw : z 1 ≤ 89/9 * z 0) (p : ℕ)
    (hround : ∀ e ∈ W, ∃ k : ℕ, k < 2 ∧
      ((k:ℝ) + 1/8) * z 0 ≤ ((((e.1:ℤ) * p + e.2 : ℤ) : ℝ) + 1/8) ∧
      ((((e.1:ℤ) * p + e.2 : ℤ) : ℝ) + 7/8) ≤ ((k:ℝ) + 7/8) * z 0) :
    UnitGood z := by
  have h0 : 0 < z 0 := by linarith
  set ω : Fin 5 → ℝ := fun i => z i.succ / z 0 with hω
  have hωm : Monotone ω := fun i j hij => div_le_div_of_nonneg_right (hz (Fin.succ_le_succ_iff.2 hij)) h0.le
  have hω1 : 1 ≤ ω 0 := (one_le_div h0).2 (hz (Fin.zero_le _))
  have hω2 : ω 0 ≤ 89/9 := by
    show z 1 / z 0 ≤ 89/9
    rw [div_le_iff₀ h0]; linarith
  obtain ⟨e, he, τ, hτ1, hτ2, hg⟩ := hW ω hωm hω1 hω2 (fun i => Int.fract ((p:ℝ) * ω i))
    (fun i => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  obtain ⟨k, hk, hr1, hr2⟩ := hround e he
  set r : ℝ := (((e.1:ℤ) * p + e.2 : ℤ) : ℝ) with hr
  have hrc : r = (e.1:ℝ) * p + e.2 := by rw [hr]; push_cast; ring
  set s := (r + (τ - e.2)) / z 0 with hs
  refine ⟨k, hk, s, ?_, ?_, fun i => ?_⟩
  · rw [hs, le_div_iff₀ h0]; linarith
  · rw [hs, div_le_iff₀ h0]; linarith
  · refine Fin.cases ?_ (fun i => ?_) i
    · have e1 : s * z 0 = τ + (((e.1:ℤ) * p : ℤ) : ℝ) := by
        rw [hs, div_mul_cancel₀ _ h0.ne', hrc]; push_cast; ring
      rw [e1, nd_add_int]
      exact le_nd_of_Icc e.2 hτ1 (by linarith) (by norm_num)
    · have e1 : s * z i.succ = ((e.1:ℝ) * Int.fract ((p:ℝ) * ω i) + τ * ω i)
          + (((e.1:ℤ) * ⌊(p:ℝ) * ω i⌋ : ℤ) : ℝ) := by
        rw [hs, hrc, Int.fract, hω]; push_cast; field_simp; ring
      rw [e1, nd_add_int]
      exact hg i

/-! ## Coverage arithmetic for `W_3` and `W_2` -/

lemma round0 {z0 : ℝ} {r rlo rhi : ℤ} (h1 : rlo ≤ r) (h2 : r ≤ rhi)
    (hlo : z0 ≤ 8 * (rlo:ℝ) + 1) (hhi : 8 * (rhi:ℝ) + 7 ≤ 7 * z0) :
    ∃ k : ℕ, k < 2 ∧ ((k:ℝ) + 1/8) * z0 ≤ (r:ℝ) + 1/8 ∧ (r:ℝ) + 7/8 ≤ ((k:ℝ) + 7/8) * z0 := by
  have a1 : (rlo:ℝ) ≤ r := by exact_mod_cast h1
  have a2 : (r:ℝ) ≤ rhi := by exact_mod_cast h2
  exact ⟨0, by norm_num, by push_cast; linarith, by push_cast; linarith⟩

lemma round1 {z0 : ℝ} {r rlo rhi : ℤ} (h1 : rlo ≤ r) (h2 : r ≤ rhi)
    (hlo : 9 * z0 ≤ 8 * (rlo:ℝ) + 1) (hhi : 8 * (rhi:ℝ) + 7 ≤ 15 * z0) :
    ∃ k : ℕ, k < 2 ∧ ((k:ℝ) + 1/8) * z0 ≤ (r:ℝ) + 1/8 ∧ (r:ℝ) + 7/8 ≤ ((k:ℝ) + 7/8) * z0 := by
  have a1 : (rlo:ℝ) ≤ r := by exact_mod_cast h1
  have a2 : (r:ℝ) ≤ rhi := by exact_mod_cast h2
  exact ⟨1, by norm_num, by push_cast; linarith, by push_cast; linarith⟩

lemma W3_p1 : ∀ e ∈ W3, 1 ≤ (e.1:ℤ) * 1 + e.2 ∧ (e.1:ℤ) * 1 + e.2 ≤ 5 := by decide

lemma W2_p2 : ∀ e ∈ W2, (2 ≤ (e.1:ℤ) * 2 + e.2 ∧ (e.1:ℤ) * 2 + e.2 ≤ 7) ∨
    (13 ≤ (e.1:ℤ) * 2 + e.2 ∧ (e.1:ℤ) * 2 + e.2 ≤ 16) := by decide

lemma W3_shape : ∀ e ∈ W3, (e.1 = 1 ∧ 0 ≤ e.2 ∧ e.2 ≤ 1) ∨
    (2 ≤ e.1 ∧ e.1 ≤ 4 ∧ -1 ≤ e.2 ∧ e.2 ≤ 1) ∨ (e.1 = 5 ∧ e.2 = -1) := by decide

lemma W3_pge2 (p : ℕ) (hp : 2 ≤ p) :
    ∀ e ∈ W3, (p:ℤ) ≤ (e.1:ℤ) * p + e.2 ∧ (e.1:ℤ) * p + e.2 ≤ 5 * p - 1 := by
  intro e he
  have hp' : (2:ℤ) ≤ p := by exact_mod_cast hp
  rcases W3_shape e he with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
  · rw [h1]; push_cast; constructor <;> linarith
  · have a1 : (2:ℤ) ≤ e.1 := by exact_mod_cast h1
    have a2 : (e.1:ℤ) ≤ 4 := by exact_mod_cast h2
    constructor <;> nlinarith
  · rw [h1, h2]; push_cast; constructor <;> linarith

/-! ## Assembly -/

lemma mem_K_of_nd {δ x : ℝ} (hx : 0 ≤ x) (h : δ ≤ nd x) : x ∈ K δ := by
  unfold nd at h
  rw [abs_sub_round_eq_min] at h
  have h1 := (le_min_iff.1 h).1
  have h2 := (le_min_iff.1 h).2
  have hf0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.2 hx
  have e : (((⌊x⌋.toNat : ℕ) : ℤ) : ℝ) = (⌊x⌋ : ℝ) := by rw [Int.toNat_of_nonneg hf0]
  have hfr : Int.fract x = x - ⌊x⌋ := rfl
  refine ⟨⌊x⌋.toNat, ?_, ?_⟩
  · have : ((⌊x⌋.toNat : ℕ) : ℝ) = (⌊x⌋ : ℝ) := by exact_mod_cast e
    rw [this]; linarith
  · have : ((⌊x⌋.toNat : ℕ) : ℝ) = (⌊x⌋ : ℝ) := by exact_mod_cast e
    rw [this]; linarith

lemma covered_of_unitGood (z : Fin 6 → ℝ) (hz : ∀ i, 1 ≤ z i) (h : UnitGood z) :
    Covered 2 (1/8) z := by
  obtain ⟨k, hk, s, h1, h2, hg⟩ := h
  have hs : 0 ≤ s := by have : (0:ℝ) ≤ k := Nat.cast_nonneg _; linarith
  refine ⟨s, ⟨k, hk, h1, by linarith⟩, fun i => mem_K_of_nd ?_ (hg i)⟩
  exact mul_nonneg hs (by linarith [hz i])

/-- Every sorted `z` with `z₁ ≥ 1` is covered, given the search statements and `L2.3`. -/
theorem unitGood_sorted (hL : St 4 L23) (hU : U_stmt) (hP1 : P1_stmt) (hP2 : P2a_stmt)
    (z : Fin 6 → ℝ) (hz : Monotone z) (h0 : 1 ≤ z 0) : UnitGood z := by
  by_cases hs : z 0 ≤ 47/7
  · exact hU z hz h0 hs
  have hs' : 47/7 < z 0 := not_le.1 hs
  by_cases hbig : 89/9 * z 0 ≤ z 1
  · exact lemma_U hL z hz hs'.le hbig
  have hw : z 1 ≤ 89/9 * z 0 := (not_le.1 hbig).le
  by_cases h9 : z 0 ≤ 9
  · refine lemma_W' W3 hP1 z hz h0 hw 1 (fun e he => ?_)
    obtain ⟨a1, a2⟩ := W3_p1 e he
    exact round0 (z0 := z 0) (rlo := 1) (rhi := 5) (by exact_mod_cast a1) (by exact_mod_cast a2)
      (by push_cast; linarith) (by push_cast; linarith)
  by_cases h79 : z 0 ≤ 79/7
  · refine lemma_W' W2 hP2 z hz h0 hw 2 (fun e he => ?_)
    rcases W2_p2 e he with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact round0 (rlo := 2) (rhi := 7) (by exact_mod_cast a1) (by exact_mod_cast a2)
        (by push_cast; linarith) (by push_cast; linarith)
    · exact round1 (rlo := 13) (rhi := 16) (by exact_mod_cast a1) (by exact_mod_cast a2)
        (by push_cast; linarith) (by push_cast; linarith)
  have h79' : 79/7 < z 0 := not_le.1 h79
  -- `W_3` with `p ≥ 2`: windows `r ∈ [p, 5p - 1]`, all in round `0`
  have key : ∀ p : ℕ, 2 ≤ p → z 0 ≤ 8 * (p:ℝ) + 1 → 40 * (p:ℝ) - 1 ≤ 7 * z 0 → UnitGood z := by
    intro p hp hlo hhi
    refine lemma_W' W3 hP1 z hz h0 hw p (fun e he => ?_)
    obtain ⟨a1, a2⟩ := W3_pge2 p hp e he
    exact round0 (rlo := p) (rhi := 5 * p - 1) a1 a2 (by push_cast; linarith)
      (by push_cast; linarith)
  by_cases h17 : z 0 ≤ 17
  · exact key 2 le_rfl (by norm_num; linarith) (by norm_num; linarith)
  have h17' : 17 < z 0 := not_le.1 h17
  have c1 := Nat.le_ceil ((z 0 - 1) / 8)
  have c2 := Nat.ceil_lt_add_one (show 0 ≤ (z 0 - 1) / 8 by linarith)
  refine key ⌈(z 0 - 1) / 8⌉₊ ?_ (by linarith) (by linarith)
  have : (1:ℝ) < ⌈(z 0 - 1) / 8⌉₊ := by linarith
  exact_mod_cast this

lemma covered_perm {d N : ℕ} {δ : ℝ} {z : Fin d → ℝ} (σ : Equiv.Perm (Fin d))
    (h : Covered N δ (z ∘ σ)) : Covered N δ z := by
  obtain ⟨t, ht, hg⟩ := h
  exact ⟨t, ht, fun i => by simpa using hg (σ.symm i)⟩

lemma delta_six : delta 6 = 1/8 := by unfold delta; norm_num

/-- Every `z ∈ [1,∞)^6` is covered in two rounds at level `δ₆`. -/
theorem covered_two_of (hL : St 4 L23) (hU : U_stmt) (hP1 : P1_stmt) (hP2 : P2a_stmt)
    (z : Fin 6 → ℝ) (hz : ∀ i, 1 ≤ z i) : Covered 2 (delta 6) z := by
  rw [delta_six]
  refine covered_perm (Tuple.sort z) ?_
  exact covered_of_unitGood _ (fun i => hz _)
    (unitGood_sorted hL hU hP1 hP2 _ (Tuple.monotone_sort z) (hz _))

/-- `N₆ ≤ 2`, given the three search statements and the list statement `L2.3`
(the equality with the lower bound `two_le_riffordN` is in `Final.lean`). -/
theorem riffordN_six_le_of (hL : St 4 L23) (hU : U_stmt) (hP1 : P1_stmt) (hP2 : P2a_stmt) :
    riffordN 6 ≤ 2 := by
  unfold riffordN
  exact sInf_le ⟨2, ⟨by norm_num, fun z hz => covered_two_of hL hU hP1 hP2 z hz⟩, rfl⟩

/-! ## List statements in the searched form, and the certified table -/

/-- `St(m+1; l)` as the list certificates check it: sorted speeds, phases in `[0,1]`. -/
def StSearch (m : ℕ) (l : List Entry) : Prop :=
  ∀ w : Fin m → ℝ, Monotone w → (∀ i, 1 ≤ w i) → ∀ X : Fin m → ℝ, (∀ i, X i ∈ Icc (0:ℝ) 1) →
    ∃ e ∈ l, ∃ τ : ℝ, (e.2:ℝ) + 1/8 ≤ τ ∧ τ ≤ (e.2:ℝ) + 7/8 ∧
      ∀ i, 1/8 ≤ nd ((e.1:ℝ) * X i + τ * w i)

theorem st_of_search {m : ℕ} {l : List Entry} (h : StSearch m l) : St m l := by
  intro w hw X
  set σ := Tuple.sort w
  obtain ⟨e, he, τ, h1, h2, hg⟩ := h (w ∘ σ) (Tuple.monotone_sort w) (fun i => hw _)
    (fun i => Int.fract (X (σ i))) (fun i => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  refine ⟨e, he, τ, h1, h2, fun i => ?_⟩
  have := hg (σ.symm i)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
  have eq : (e.1:ℝ) * X i + τ * w i
      = ((e.1:ℝ) * Int.fract (X i) + τ * w i) + (((e.1:ℤ) * ⌊X i⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  rw [eq, nd_add_int]; exact this

/-- The certified list table `certified2.tab` (50 lists): `(f, entries)`, `f` = runners incl. base.
Role: the menus of the cluster witnesses (kinds 2, 3) in `U`, `P1`, `P2a`; `L2.3` also feeds Lemma U. -/
def listTable : List (ℕ × List Entry) :=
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

lemma listTable_length : listTable.length = 50 := by decide

/-- The 50 list statements, in the form their certificates check. -/
def Lists_stmt : Prop := ∀ L ∈ listTable, StSearch (L.1 - 1) L.2

lemma L23_mem : (5, L23) ∈ listTable := by decide

theorem riffordN_six_le_of_search (hLs : Lists_stmt) (hU : U_stmt) (hP1 : P1_stmt)
    (hP2 : P2a_stmt) : riffordN 6 ≤ 2 :=
  riffordN_six_le_of (st_of_search (hLs _ L23_mem)) hU hP1 hP2

end RiffordN6

#print axioms RiffordN6.riffordN_six_le_of_search
#print axioms RiffordN6.st_of_search
#print axioms RiffordN6.lemma_U
#print axioms RiffordN6.lemma_W'
#print axioms RiffordN6.riffordN_six_le_of
