module

public import Mathlib
public import LRSpectrumFull.RiffordN6C.Ck

@[expose] public section


/-!
# Soundness of the `N₆` checker, part A: packed forms and facts (seat N6L-D)

`cf f t` is the integer coefficient of a packed form at position `t`; `Rep f v` says that `f`
represents the coefficient vector `v` whenever its digit bound `f.c` is below the field width.
Every form built by the checker satisfies `Wf f = Rep f (cf f)`; sums and multiples have the
expected coefficients under the bound. `ev L v x = Σ_{t<L} v t x t`; `fact_sound`: an accepted
certificate proves `g ≥ 0` (with `g.c < W`) at every point of the box `x 0 = 1`, `0 ≤ x t ≤ 1`
that satisfies the cell rows.
-/

namespace RiffordN6.Ck

open Finset

lemma W_eq : W = 2 ^ 256 := by norm_num [W]

lemma W_pos : 0 < W := by rw [W_eq]; positivity

lemma digit_eq (x t : Nat) : digit x t = x / W ^ t % W := by
  unfold digit
  have h := Nat.shiftRight_eq_div_pow x (256*t)
  change Nat.mod (x >>> (256*t)) W = _
  rw [h, W_eq, ← pow_mul]
  rfl

lemma digit_zero (x : Nat) : digit x 0 = x % W := by simp [digit_eq]

lemma digit_succ (x t : Nat) : digit x (t+1) = digit (x / W) t := by
  simp only [digit_eq, Nat.div_div_eq_div_mul, pow_succ', mul_comm]

lemma digit_le_self (x t : Nat) : digit x t ≤ x := by
  rw [digit_eq]; exact le_trans (Nat.mod_le _ _) (Nat.div_le_self _ _)

@[simp] lemma digit_zero_nat (t : Nat) : digit 0 t = 0 := by simp [digit_eq]

lemma digit_add (t : Nat) : ∀ (a b ca cb : Nat), (∀ s, digit a s ≤ ca) → (∀ s, digit b s ≤ cb) →
    ca + cb < W → digit (a + b) t = digit a t + digit b t := by
  induction t with
  | zero =>
    intro a b ca cb ha hb h
    have h1 := ha 0; have h2 := hb 0
    rw [digit_zero] at h1 h2 ⊢; rw [digit_zero, digit_zero, Nat.add_mod, Nat.mod_eq_of_lt]; omega
  | succ t ih =>
    intro a b ca cb ha hb h
    have h1 := ha 0; have h2 := hb 0
    rw [digit_zero] at h1 h2
    rw [digit_succ, digit_succ, digit_succ, Nat.add_div_eq_of_add_mod_lt (by omega)]
    exact ih _ _ ca cb (fun s => by rw [← digit_succ]; exact ha _)
      (fun s => by rw [← digit_succ]; exact hb _) h

lemma digit_mul (m : Nat) : ∀ (a ca : Nat), (∀ s, digit a s ≤ ca) → m * ca < W →
    ∀ t, digit (m * a) t = m * digit a t := by
  induction m with
  | zero => intro a ca _ _ t; simp
  | succ m ih =>
    intro a ca ha h t
    have h' : m * ca < W := lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ m)) h
    have IH := ih a ca ha h'
    rw [Nat.succ_mul, digit_add t (m * a) a (m * ca) ca (fun s => by rw [IH]; exact Nat.mul_le_mul_left _ (ha s)) ha
      (by rw [← Nat.succ_mul]; exact h), IH, Nat.succ_mul]

lemma digit_shift (a pos t : Nat) : digit (Nat.shiftLeft a (Nat.mul 256 pos)) t
    = if t = pos then a % W else if pos < t then digit a (t - pos) else 0 := by
  have hs : Nat.shiftLeft a (Nat.mul 256 pos) = a * W ^ pos := by
    change a <<< (256*pos) = _
    rw [Nat.shiftLeft_eq, W_eq, ← pow_mul]
  rw [hs, digit_eq]
  rcases lt_trichotomy t pos with h | h | h
  · rw [if_neg (by omega), if_neg (by omega)]
    obtain ⟨d, rfl⟩ : ∃ d, pos = t + (d + 1) := ⟨pos - t - 1, by omega⟩
    rw [pow_add, ← mul_assoc, mul_right_comm, Nat.mul_div_cancel _ (pow_pos W_pos _), pow_succ, ← mul_assoc,
      Nat.mul_mod_left]
  · subst h; simp [Nat.mul_div_cancel _ (pow_pos W_pos _)]
  · rw [if_neg (by omega), if_pos h, digit_eq]
    obtain ⟨d, rfl⟩ : ∃ d, t = pos + d := ⟨t - pos, by omega⟩
    rw [Nat.add_sub_cancel_left, pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (pow_pos W_pos _)]

/-! ## Coefficients and representation -/

/-- Integer coefficient at position `t`. -/
def cf (f : Pf) (t : Nat) : ℤ := (digit f.p t : ℤ) - digit f.q t

def Bd (f : Pf) : Prop := ∀ t, digit f.p t ≤ f.c ∧ digit f.q t ≤ f.c

/-- `f` represents `v` (under its digit bound). -/
def Rep (f : Pf) (v : Nat → ℤ) : Prop := f.c < W → Bd f ∧ ∀ t, cf f t = v t

/-- Well-formed packed form. -/
def Wf (f : Pf) : Prop := Rep f (cf f)

lemma Rep.wf {f : Pf} {v : Nat → ℤ} (h : Rep f v) : Wf f := fun hc => ⟨(h hc).1, fun _ => rfl⟩

lemma Rep.cf_eq {f : Pf} {v : Nat → ℤ} (h : Rep f v) (hc : f.c < W) : cf f = v := funext (h hc).2

lemma rep_zero : Rep zeroP (fun _ => 0) := fun _ => ⟨fun t => by simp [zeroP], fun t => by simp [cf, zeroP]⟩

lemma rep_minusOne : Rep minusOne (fun t => if t = 0 then -1 else 0) := by
  intro _
  refine ⟨fun t => ?_, fun t => ?_⟩
  · simp only [minusOne]
    exact ⟨by simp, digit_le_self 1 t⟩
  · simp only [cf, minusOne, digit_zero_nat]
    rcases t with _ | t
    · simp [digit_zero, W_eq]
    · rw [digit_succ]; simp [W_eq]

lemma rep_unit (pos : Nat) (a : Int) : Rep (unitP pos a) (fun t => if t = pos then a else 0) := by
  intro hc
  cases a with
  | ofNat a =>
    simp only [unitP] at hc ⊢
    have ha : a % W = a := Nat.mod_eq_of_lt hc
    refine ⟨fun t => ⟨?_, by simp⟩, fun t => ?_⟩
    · rw [digit_shift]; split_ifs
      · exact Nat.mod_le _ _
      · exact digit_le_self _ _
      · exact Nat.zero_le _
    · simp only [cf, digit_zero_nat, Nat.cast_zero, sub_zero]
      rw [digit_shift]; split_ifs with h1 h2
      · simp [ha, h1]
      · have : t ≠ pos := by omega
        rw [digit_eq, Nat.div_eq_of_lt (lt_of_lt_of_le hc (Nat.le_self_pow (by omega) W))]
        simp
      · simp
  | negSucc a =>
    simp only [unitP] at hc ⊢
    have ha : (a+1) % W = a+1 := Nat.mod_eq_of_lt hc
    refine ⟨fun t => ⟨by simp, ?_⟩, fun t => ?_⟩
    · rw [digit_shift]; split_ifs
      · exact Nat.mod_le _ _
      · exact digit_le_self _ _
      · exact Nat.zero_le _
    · simp only [cf, digit_zero_nat, Nat.cast_zero, zero_sub]
      rw [digit_shift]; split_ifs with h1 h2
      · simp [ha, h1, Int.negSucc_eq]
      · have : t ≠ pos := by omega
        rw [digit_eq, Nat.div_eq_of_lt (lt_of_lt_of_le hc (Nat.le_self_pow (by omega) W))]
        simp
      · simp

lemma rep_add {x y : Pf} {v u : Nat → ℤ} (hx : Rep x v) (hy : Rep y u) :
    Rep (addP x y) (fun t => v t + u t) := by
  intro hc
  simp only [addP, Nat.add_eq] at hc ⊢
  have hx' := hx (by omega); have hy' := hy (by omega)
  have dp := fun t => digit_add t x.p y.p x.c y.c (fun s => (hx'.1 s).1) (fun s => (hy'.1 s).1) hc
  have dq := fun t => digit_add t x.q y.q x.c y.c (fun s => (hx'.1 s).2) (fun s => (hy'.1 s).2) hc
  refine ⟨fun t => ?_, fun t => ?_⟩
  · simp only [Nat.add_eq, dp, dq]
    exact ⟨Nat.add_le_add (hx'.1 t).1 (hy'.1 t).1, Nat.add_le_add (hx'.1 t).2 (hy'.1 t).2⟩
  · have e1 := hx'.2 t; have e2 := hy'.2 t
    simp only [cf] at e1 e2 ⊢
    simp only [Nat.add_eq, dp, dq]; push_cast; linarith

lemma rep_neg {x : Pf} {v : Nat → ℤ} (hx : Rep x v) : Rep (negP x) (fun t => - v t) := by
  intro hc
  simp only [negP] at hc ⊢
  have hx' := hx hc
  refine ⟨fun t => ⟨(hx'.1 t).2, (hx'.1 t).1⟩, fun t => ?_⟩
  have := hx'.2 t; simp only [cf] at this ⊢; linarith

lemma rep_sub {x y : Pf} {v u : Nat → ℤ} (hx : Rep x v) (hy : Rep y u) :
    Rep (subP x y) (fun t => v t - u t) := by
  have := rep_add hx (rep_neg hy)
  simpa [addP, negP, subP, sub_eq_add_neg] using this

lemma rep_smul (a : Nat) {x : Pf} {v : Nat → ℤ} (hx : Rep x v) :
    Rep (smulP a x) (fun t => a * v t) := by
  intro hc
  simp only [smulP, Nat.mul_eq] at hc ⊢
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact ⟨fun t => by simp, fun t => by simp [cf]⟩
  have hxc : x.c < W := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ ha) hc
  have hx' := hx hxc
  have dp := digit_mul a x.p x.c (fun s => (hx'.1 s).1) hc
  have dq := digit_mul a x.q x.c (fun s => (hx'.1 s).2) hc
  refine ⟨fun t => ?_, fun t => ?_⟩
  · rw [dp, dq]; exact ⟨Nat.mul_le_mul_left _ (hx'.1 t).1, Nat.mul_le_mul_left _ (hx'.1 t).2⟩
  · have := hx'.2 t; simp only [cf] at this ⊢; rw [dp, dq]; push_cast; rw [← this]; ring

lemma rep_subm {x y : Pf} {v u : Nat → ℤ} (a : Nat) (hx : Rep x v) (hy : Rep y u) :
    Rep (submP x a y) (fun t => v t - a * u t) := by
  have := rep_add hx (rep_smul a (rep_neg hy))
  simpa [addP, negP, smulP, submP, sub_eq_add_neg] using this

lemma wf_zero : Wf zeroP := rep_zero.wf
lemma wf_minusOne : Wf minusOne := rep_minusOne.wf
lemma wf_unit (pos : Nat) (a : Int) : Wf (unitP pos a) := (rep_unit pos a).wf
lemma wf_add {x y : Pf} (hx : Wf x) (hy : Wf y) : Wf (addP x y) := (rep_add hx hy).wf
lemma wf_neg {x : Pf} (hx : Wf x) : Wf (negP x) := (rep_neg hx).wf
lemma wf_sub {x y : Pf} (hx : Wf x) (hy : Wf y) : Wf (subP x y) := (rep_sub hx hy).wf
lemma wf_smul (a : Nat) {x : Pf} (hx : Wf x) : Wf (smulP a x) := (rep_smul a hx).wf
lemma wf_subm (a : Nat) {x y : Pf} (hx : Wf x) (hy : Wf y) : Wf (submP x a y) := (rep_subm a hx hy).wf

lemma c_add_left (x y : Pf) : x.c ≤ (addP x y).c := Nat.le_add_right _ _
lemma c_add_right (x y : Pf) : y.c ≤ (addP x y).c := Nat.le_add_left _ _
lemma c_sub_left (x y : Pf) : x.c ≤ (subP x y).c := Nat.le_add_right _ _
lemma c_sub_right (x y : Pf) : y.c ≤ (subP x y).c := Nat.le_add_left _ _

/-- Coefficients of a sum, under the bound of the sum. -/
lemma cf_add {x y : Pf} (hx : Wf x) (hy : Wf y) (hc : (addP x y).c < W) :
    cf (addP x y) = fun t => cf x t + cf y t := (rep_add hx hy).cf_eq hc
lemma cf_sub {x y : Pf} (hx : Wf x) (hy : Wf y) (hc : (subP x y).c < W) :
    cf (subP x y) = fun t => cf x t - cf y t := (rep_sub hx hy).cf_eq hc
lemma cf_neg (x : Pf) : cf (negP x) = fun t => - cf x t := by
  funext t; simp [cf, negP]
lemma cf_smul (a : Nat) {x : Pf} (hx : Wf x) (hc : (smulP a x).c < W) :
    cf (smulP a x) = fun t => a * cf x t := (rep_smul a hx).cf_eq hc
lemma cf_unit (pos : Nat) (a : Int) (hc : (unitP pos a).c < W) :
    cf (unitP pos a) = fun t => if t = pos then a else 0 := (rep_unit pos a).cf_eq hc

lemma wf_packFrom (l : List Int) : ∀ t, Wf (packFrom l t) := by
  induction l with
  | nil => intro t; exact wf_zero
  | cons a l ih => intro t; exact wf_add (wf_unit t a) (ih _)

lemma wf_packRow (l : List Int) : Wf (packRow l) := wf_packFrom l 0

/-! ## Evaluation and the box -/

/-- `Σ_{t<L} v t · x t` -/
noncomputable def ev (L : Nat) (v : Nat → ℤ) (x : Nat → ℝ) : ℝ := ∑ t ∈ range L, (v t : ℝ) * x t

def Box (L : Nat) (x : Nat → ℝ) : Prop := x 0 = 1 ∧ ∀ t, 1 ≤ t → t < L → 0 ≤ x t ∧ x t ≤ 1

/-- A row holds at `x` (rows above the bound hold vacuously). -/
def RowSat (L : Nat) (x : Nat → ℝ) (r : Pf) : Prop := r.c < W → 0 ≤ ev L (cf r) x

lemma ev_add (L : Nat) (v u : Nat → ℤ) (x : Nat → ℝ) :
    ev L (fun t => v t + u t) x = ev L v x + ev L u x := by
  simp [ev, add_mul, sum_add_distrib]
lemma ev_sub (L : Nat) (v u : Nat → ℤ) (x : Nat → ℝ) :
    ev L (fun t => v t - u t) x = ev L v x - ev L u x := by
  simp [ev, sub_mul, sum_sub_distrib]
lemma ev_neg (L : Nat) (v : Nat → ℤ) (x : Nat → ℝ) : ev L (fun t => - v t) x = - ev L v x := by
  simp [ev, neg_mul, sum_neg_distrib]
lemma ev_smul (L : Nat) (a : Int) (v : Nat → ℤ) (x : Nat → ℝ) :
    ev L (fun t => a * v t) x = a * ev L v x := by
  simp [ev, mul_sum, mul_assoc]
lemma ev_single (L pos : Nat) (a : Int) (x : Nat → ℝ) (h : pos < L) :
    ev L (fun t => if t = pos then a else 0) x = a * x pos := by
  simp only [ev]
  rw [sum_eq_single pos (fun b _ hb => by simp [hb]) (fun hn => absurd (mem_range.2 h) hn)]
  simp

/-- `Σ_{i<k} (q_{s+i} ∸ p_{s+i})` -/
lemma negDig_eq (e : Pf) (k : Nat) : ∀ s, negDig e k s = ∑ i ∈ range k, (digit e.q (s+i) - digit e.p (s+i)) := by
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    show Nat.add (Nat.sub (digit e.q s) (digit e.p s)) (negDig e k (Nat.succ s)) = _
    rw [ih, sum_range_succ']
    simp only [Nat.add_eq, Nat.sub_eq, Nat.add_zero]
    rw [add_comm]; congr 1
    refine sum_congr rfl (fun i _ => ?_); congr 2 <;> omega

/-- The box rule. -/
lemma box_sound {L : Nat} (hL : 1 ≤ L) {e : Pf} (h : boxOK L e = true) {x : Nat → ℝ} (hx : Box L x) :
    e.c < W ∧ 0 ≤ ev L (cf e) x := by
  simp only [boxOK, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨hc, _⟩, _⟩, hb⟩ := h
  refine ⟨hc, ?_⟩
  rw [negDig_eq] at hb
  obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  try simp only [Nat.sub_eq] at hb
  try simp only [Nat.add_sub_cancel] at hb
  simp only [ev]
  rw [sum_range_succ', hx.1, mul_one]
  have key : ∀ i ∈ range L, -((digit e.q (1+i) - digit e.p (1+i) : ℕ) : ℝ) ≤ (cf e (i+1) : ℝ) * x (i+1) := by
    intro i hi
    have hb := hx.2 (i+1) (by omega) (by simp at hi; omega)
    have hcf : (cf e (i+1) : ℝ) = (digit e.p (1+i) : ℝ) - digit e.q (1+i) := by
      simp [cf, add_comm]
    rw [hcf]
    rcases le_total (digit e.q (1+i)) (digit e.p (1+i)) with h' | h'
    · rw [Nat.sub_eq_zero_of_le h']
      have : (digit e.q (1+i) : ℝ) ≤ digit e.p (1+i) := by exact_mod_cast h'
      simp only [Nat.cast_zero, neg_zero]
      exact mul_nonneg (by linarith) hb.1
    · rw [Nat.cast_sub h']
      have : (digit e.p (1+i) : ℝ) ≤ digit e.q (1+i) := by exact_mod_cast h'
      nlinarith [hb.2]
  have s1 := sum_le_sum key
  rw [sum_neg_distrib] at s1
  have hb' : ((digit e.q 0 : ℕ) : ℝ) + ((∑ i ∈ range L, (digit e.q (1+i) - digit e.p (1+i)) : ℕ) : ℝ) ≤ digit e.p 0 := by
    exact_mod_cast hb
  have h0 : (cf e 0 : ℝ) = (digit e.p 0 : ℝ) - digit e.q 0 := by simp [cf]
  rw [h0]
  push_cast at hb'
  linarith

/-! ## Facts -/

def RowsOK (L : Nat) (x : Nat → ℝ) (rows : List Pf) : Prop := ∀ r ∈ rows, Wf r ∧ RowSat L x r

lemma nth_ok {L : Nat} {x : Nat → ℝ} {rows : List Pf} (h : RowsOK L x rows) (i : Nat) :
    Wf (nth rows i) ∧ RowSat L x (nth rows i) := by
  induction rows generalizing i with
  | nil => exact ⟨wf_zero, fun _ => by simp [nth, ev, cf, zeroP]⟩
  | cons r rows ih =>
    cases i with
    | zero => exact h r (List.mem_cons_self ..)
    | succ i => exact ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr')) i

lemma combo_sound {L : Nat} {x : Nat → ℝ} {rows : List Pf} (hr : RowsOK L x rows) (n : Nat) :
    ∀ (acc : Pf) (s : List Nat) (e : Pf) (s' : List Nat), combo rows n acc s = some (e, s') → Wf acc →
      Wf e ∧ acc.c ≤ e.c ∧ (e.c < W → ev L (cf e) x ≤ ev L (cf acc) x) := by
  induction n with
  | zero =>
    intro acc s e s' h ha
    simp only [combo, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨ha, le_rfl, fun _ => le_rfl⟩
  | succ n ih =>
    intro acc s e s' h ha
    match s, h with
    | i :: m :: s2, h =>
      have h' : combo rows n (submP acc m (nth rows i)) s2 = some (e, s') := h
      obtain ⟨wr, sr⟩ := nth_ok hr i
      have wa' := wf_subm m ha wr
      obtain ⟨we, hce, hev⟩ := ih _ _ _ _ h' wa'
      have hc1 : acc.c ≤ (submP acc m (nth rows i)).c := Nat.le_add_right _ _
      refine ⟨we, le_trans hc1 hce, fun hc => ?_⟩
      have hc2 : (submP acc m (nth rows i)).c < W := lt_of_le_of_lt hce hc
      have E := (rep_subm m ha wr).cf_eq hc2
      refine le_trans (hev hc) ?_
      rw [E, ev_sub]
      have : (fun t => (m:ℤ) * cf (nth rows i) t) = fun t => ((m:ℤ):ℤ) * cf (nth rows i) t := rfl
      rw [show (fun t => (m:ℤ) * cf (nth rows i) t) = fun t => ((m:ℕ):ℤ) * cf (nth rows i) t from rfl,
        ev_smul]
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm; simp
      · have hrc : (nth rows i).c < W := by
          refine lt_of_le_of_lt ?_ hc2
          show (nth rows i).c ≤ Nat.add acc.c (Nat.mul m (nth rows i).c)
          simp only [Nat.add_eq, Nat.mul_eq]
          exact le_trans (Nat.le_mul_of_pos_left _ hm) (Nat.le_add_left _ _)
        have := sr hrc
        have : (0:ℝ) ≤ ((m:ℤ):ℝ) * ev L (cf (nth rows i)) x := by positivity
        linarith
    | [], h => simp [combo] at h
    | [_], h => simp [combo] at h

/-- **Fact soundness.** -/
theorem fact_sound {L : Nat} (hL : 1 ≤ L) {x : Nat → ℝ} (hx : Box L x) {rows : List Pf}
    (hr : RowsOK L x rows) {g : Pf} (hg : Wf g) {s s' : List Nat} (h : fact L rows g s = some s') :
    g.c < W ∧ 0 ≤ ev L (cf g) x := by
  match s, h with
  | t :: d :: n :: s, h =>
    simp only [fact] at h
    split at h
    · simp at h
    · rename_i e s2 hcombo
      simp only [Bool.cond_eq_ite, Bool.and_eq_true, Nat.ble_eq] at h
      split_ifs at h with hok
      obtain ⟨hd, hbox⟩ := hok
      have wt : Wf (target g t) := by cases t <;> simp only [target] <;> first | exact hg | exact wf_minusOne
      obtain ⟨_, hce, hev⟩ := combo_sound hr n _ _ _ _ hcombo (wf_smul d wt)
      obtain ⟨hec, he0⟩ := box_sound hL hbox hx
      have hsc : (smulP d (target g t)).c < W := lt_of_le_of_lt hce hec
      have htc : (target g t).c < W := by
        refine lt_of_le_of_lt ?_ hsc
        show (target g t).c ≤ Nat.mul d (target g t).c
        exact Nat.le_mul_of_pos_left _ hd
      have E := cf_smul d wt hsc
      have h1 := hev hec
      rw [E, show (fun t' => (d:ℤ) * cf (target g t) t') = fun t' => ((d:ℕ):ℤ) * cf (target g t) t' from rfl,
        ev_smul] at h1
      have hd' : (1:ℝ) ≤ ((d:ℤ):ℝ) := by exact_mod_cast hd
      have hpos : 0 ≤ ev L (cf (target g t)) x := by
        by_contra hneg; push_neg at hneg
        have : ((d:ℤ):ℝ) * ev L (cf (target g t)) x < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
        linarith
      cases t with
      | zero => exact ⟨htc, hpos⟩
      | succ t =>
        exfalso
        simp only [target] at hpos htc
        rw [rep_minusOne.cf_eq htc] at hpos
        have : ev L (fun t => if t = 0 then -1 else 0) x = -1 := by
          rw [show (fun t : Nat => if t = 0 then (-1:ℤ) else 0) = fun t => if t = 0 then (-1:ℤ) else 0 from rfl,
            ev_single L 0 (-1) x (by omega), hx.1]; simp
        linarith
  | [], h => simp [fact] at h
  | [_], h => simp [fact] at h
  | [_, _], h => simp [fact] at h

/-- An accepted emptiness certificate (`g = minusOne`) refutes the cell. -/
theorem fact_minusOne {L : Nat} (hL : 1 ≤ L) {x : Nat → ℝ} (hx : Box L x) {rows : List Pf}
    (hr : RowsOK L x rows) {s s' : List Nat} (h : fact L rows minusOne s = some s') : False := by
  obtain ⟨hc, h0⟩ := fact_sound hL hx hr wf_minusOne h
  rw [rep_minusOne.cf_eq hc, ev_single L 0 (-1) x (by omega), hx.1] at h0
  norm_num at h0

end RiffordN6.Ck
