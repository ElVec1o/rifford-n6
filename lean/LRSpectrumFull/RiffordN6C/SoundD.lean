module

public import LRSpectrumFull.RiffordN6C.SoundC

@[expose] public section


/-!
# Soundness of the `N₆` checker, part D: cluster witnesses (kinds 2 and 3)
-/

namespace RiffordN6.Ck

open Finset CoveringAtInfinity Set

section helpers
variable {L : Nat} {x : Nat → ℝ}

lemma EV_self {f : Pf} (hf : Wf f) : EV L x f (ev L (cf f) x) := ⟨hf, fun _ => rfl⟩

lemma fact_ev {rows : List Pf} (hL : 1 ≤ L) (hx : Box L x) (hr : RowsOK L x rows) {g : Pf} {r : ℝ}
    (hg : EV L x g r) (h : ∃ s1 s2, fact L rows g s1 = some s2) : g.c < W ∧ 0 ≤ r := by
  obtain ⟨s1, s2, h⟩ := h; exact EV_fact hL hx hr hg h

end helpers

lemma tagJ_mem : ∀ (rs : List (Nat × List Pf × List Pf)) (b : Bool) (j : Nat) (los ups : List Pf) (f : Pf),
    (j, los, ups) ∈ rs → f ∈ (if b then los else ups) → (j, f) ∈ tagJ rs b := by
  intro rs
  induction rs with
  | nil => intro b j los ups f h; simp at h
  | cons r rs ih =>
    intro b j los ups f h hf
    obtain ⟨j', los', ups'⟩ := r
    simp only [tagJ, List.mem_append, List.mem_map]
    rcases List.mem_cons.1 h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      left; exact ⟨f, by cases b <;> simpa using hf, rfl⟩
    · right; exact ih b j los ups f h hf

lemma ents2_spec (S : Stmt) (rows : List Pf) (k c : Nat) : ∀ (l : List (Nat × Int)) (s : List Nat)
    (rs : List (Nat × List Pf × List Pf)) (s1 : List Nat), ents2 S rows k c l s = some (rs, s1) →
    ∀ e ∈ l, ∃ s0 r s', ent2 S rows k c e s0 = some (r, s') ∧ r ∈ rs := by
  intro l
  induction l with
  | nil => intro s rs s1 h e he; simp at he
  | cons e0 l ih =>
    intro s rs s1 h e he
    simp only [ents2] at h
    cases h0 : ent2 S rows k c e0 s with
    | none => simp [h0] at h
    | some r =>
    obtain ⟨r, s2⟩ := r
    simp only [h0] at h
    cases h1 : ents2 S rows k c l s2 with
    | none => simp [h1] at h
    | some q =>
    obtain ⟨rs', s3⟩ := q
    simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨s, r, s2, h0, List.mem_cons_self ..⟩
    · obtain ⟨s0, r', s', h2, h3⟩ := ih s2 rs' s3 h1 e he
      exact ⟨s0, r', s', h2, List.mem_cons_of_mem _ h3⟩

/-- Ends of a kind-2 entry. -/
def lo2 (S : Stmt) (c : Nat) (e : Nat × Int) (A : Int) (ms : List Int) : List Pf :=
  (unitP 0 A :: endsP S e.1 1 2 ms).map (fun f => subP f (unitP (c - 1) (k8 e.2 1)))
def up2 (S : Stmt) (c : Nat) (e : Nat × Int) (B : Int) (ms : List Int) : List Pf :=
  (unitP 0 B :: endsP S e.1 7 2 ms).map (fun f => subP f (unitP (c - 1) (k8 e.2 7)))

lemma ent2_spec {S : Stmt} {rows : List Pf} {k c : Nat} {e : Nat × Int} {s s' : List Nat}
    {r : Nat × List Pf × List Pf} (h : ent2 S rows k c e s = some (r, s')) :
    ∃ jw A B ms s1 s2 s3 los ups, r = (e.1, los, ups) ∧ (jw, A, B) ∈ S.wins ∧ (S.unit = true ∨ jw = e.1) ∧
      ms.length = k ∧ block S.L rows true (lo2 S c e A ms) s1 = some (los, s2) ∧
      block S.L rows false (up2 S c e B ms) s2 = some (ups, s3) := by
  match s, h with
  | w :: s, h =>
    simp only [ent2] at h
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
    · split at h
      · simp at h
      rename_i los s2 hlo
      split at h
      · simp at h
      rename_i ups s3 hup
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      refine ⟨jw, A, B, ms, s1, s2, s3, los, ups, h.1.symm, getW_mem _ _ _ hw, ?_,
        readInts_len _ _ _ _ hms, by rw [← hlo]; simp [lo2], by rw [← hup]; simp [up2]⟩
      simp only [Bool.or_eq_true, Nat.beq_eq] at hb; exact hb
  | [], h => simp [ent2] at h

lemma pair2_val {L : Nat} {x : Nat → ℝ} {rows : List Pf} (hL : 1 ≤ L) (hx : Box L x)
    (hr : RowsOK L x rows) {c : Nat} (hc : c - 1 < L) {u lo : Nat × Pf} (hu : Wf u.2) (hl : Wf lo.2)
    (hu1 : 1 ≤ u.1) (hl1 : 1 ≤ lo.1) (h : ∃ s1 s2, fact L rows (pair2 c u lo) s1 = some s2) :
    u.2.c < W ∧ lo.2.c < W ∧
      0 ≤ (lo.1:ℝ) * ev L (cf u.2) x - u.1 * ev L (cf lo.2) x - 8 * u.1 * lo.1 * x (c - 1) := by
  have E := EV_sub (EV_sub (EV_smul lo.1 (EV_self (L := L) (x := x) hu))
    (EV_smul u.1 (EV_self (L := L) (x := x) hl)))
    (EV_unit (L := L) (x := x) (Int.ofNat (Nat.mul 8 (Nat.mul u.1 lo.1))) hc)
  obtain ⟨hc', h0⟩ := fact_ev hL hx hr E h
  have a1 := lt_of_le_of_lt (c_sub_left _ _) hc'
  have a2 := lt_of_le_of_lt (c_sub_left _ _) a1
  have a3 := lt_of_le_of_lt (c_sub_right _ _) a1
  refine ⟨lt_of_le_of_lt ?_ a2, lt_of_le_of_lt ?_ a3, ?_⟩
  · show u.2.c ≤ Nat.mul lo.1 u.2.c; exact Nat.le_mul_of_pos_left _ (by omega)
  · show lo.2.c ≤ Nat.mul u.1 lo.2.c; exact Nat.le_mul_of_pos_left _ (by omega)
  · simp only [Int.ofNat_eq_natCast, Nat.mul_eq] at h0; push_cast at h0; linarith

/-- Dominance packaged. -/
def Dmn (L : Nat) (x : Nat → ℝ) (maxi : Bool) (ends kept : List Pf) : Prop :=
  (∀ e ∈ kept, e ∈ ends) ∧ ∀ e ∈ ends, ∃ e' ∈ kept, e' = e ∨
    (e.c < W ∧ e'.c < W ∧ rel maxi (ev L (cf e) x) (ev L (cf e') x))

lemma lo2_mem (S : Stmt) (c : Nat) (e : Nat × Int) (A : Int) (ms : List Int) :
    subP (unitP 0 A) (unitP (c - 1) (k8 e.2 1)) ∈ lo2 S c e A ms ∧
    ∀ t (ht : t < ms.length), subP (runP S e.1 (2 + t) (g8 ms[t] 1)) (unitP (c - 1) (k8 e.2 1)) ∈ lo2 S c e A ms :=
  ⟨List.mem_map_of_mem (List.mem_cons_self ..),
   fun t ht => List.mem_map_of_mem (List.mem_cons_of_mem _ (endsP_mem S e.1 1 ms 2 t ht))⟩

lemma up2_mem (S : Stmt) (c : Nat) (e : Nat × Int) (B : Int) (ms : List Int) :
    subP (unitP 0 B) (unitP (c - 1) (k8 e.2 7)) ∈ up2 S c e B ms ∧
    ∀ t (ht : t < ms.length), subP (runP S e.1 (2 + t) (g8 ms[t] 7)) (unitP (c - 1) (k8 e.2 7)) ∈ up2 S c e B ms :=
  ⟨List.mem_map_of_mem (List.mem_cons_self ..),
   fun t ht => List.mem_map_of_mem (List.mem_cons_of_mem _ (endsP_mem S e.1 7 ms 2 t ht))⟩

lemma wf_lo2 {S : Stmt} {x : Nat → ℝ} (hn : 2 ≤ S.n) {c : Nat} {e : Nat × Int} {A : Int} {ms : List Int}
    (hk : 2 + ms.length ≤ S.n + 1) : ∀ f ∈ lo2 S c e A ms, Wf f := by
  intro f hf
  simp only [lo2, List.mem_map, List.mem_cons] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  refine wf_sub ?_ (wf_unit _ _)
  rcases hg with rfl | hg
  · exact wf_unit _ _
  · obtain ⟨t, ht, rfl⟩ := endsP_cases S e.1 1 ms 2 g hg
    exact (EV_runP (x := x) hn (by omega) (by omega) _ _).1

lemma wf_up2 {S : Stmt} {x : Nat → ℝ} (hn : 2 ≤ S.n) {c : Nat} {e : Nat × Int} {B : Int} {ms : List Int}
    (hk : 2 + ms.length ≤ S.n + 1) : ∀ f ∈ up2 S c e B ms, Wf f := by
  intro f hf
  simp only [up2, List.mem_map, List.mem_cons] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  refine wf_sub ?_ (wf_unit _ _)
  rcases hg with rfl | hg
  · exact wf_unit _ _
  · obtain ⟨t, ht, rfl⟩ := endsP_cases S e.1 7 ms 2 g hg
    exact (EV_runP (x := x) hn (by omega) (by omega) _ _).1

/-- Full end with its kept dominator: bound and the comparison. -/
lemma dom_get {L : Nat} {x : Nat → ℝ} {maxi : Bool} {ends kept : List Pf} (hD : Dmn L x maxi ends kept)
    {f : Pf} (hf : f ∈ ends) (hkept : ∀ f' ∈ kept, f'.c < W) :
    ∃ f' ∈ kept, f.c < W ∧ rel maxi (ev L (cf f) x) (ev L (cf f') x) := by
  obtain ⟨f', hf', h⟩ := hD.2 f hf
  rcases h with h | ⟨h1, _, h3⟩
  · subst h; refine ⟨f', hf', hkept f' hf', ?_⟩; cases maxi <;> simp [rel]
  · exact ⟨f', hf', h1, h3⟩

theorem leaf2_sound {S : Stmt} {x : Nat → ℝ} (hx : Dom S x) (hT : TabOK S) {rows : List Pf}
    (hr : RowsOK S.L x rows) {s s' : List Nat} (h : leaf2 S rows s = some s') : Good S x := by
  obtain ⟨hn, hbox, hpos, hsort⟩ := hx
  have hx' : Dom S x := ⟨hn, hbox, hpos, hsort⟩
  have hL1 := L_pos hn
  have hLn := L_ge hn
  match s, h with
  | lid :: s, h =>
    simp only [leaf2] at h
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
    split at h
    · simp at h
    rename_i rs s1 he
    have he' : ents2 S rows k c l s = some (rs, s1) := he
    have hpairs : ∀ u ∈ tagJ rs false, ∀ lo ∈ tagJ rs true, ∃ s1 s2, fact S.L rows (pair2 c u lo) s1 = some s2 := by
      intro u hu lo hlo
      obtain ⟨s5, s6, h5⟩ := allS_mem _ _ _ h u hu
      exact allS_mem _ _ _ h5 lo hlo
    -- per-entry data
    have hdata : ∀ e ∈ l, ∃ d : Nat × Int × Int × List Int × List Pf × List Pf,
        (d.1, d.2.1, d.2.2.1) ∈ S.wins ∧ (S.unit = true ∨ d.1 = e.1) ∧ d.2.2.2.1.length = k ∧
        (e.1, d.2.2.2.2.1, d.2.2.2.2.2) ∈ rs ∧
        Dmn S.L x true (lo2 S c e d.2.1 d.2.2.2.1) d.2.2.2.2.1 ∧
        Dmn S.L x false (up2 S c e d.2.2.1 d.2.2.2.1) d.2.2.2.2.2 := by
      intro e hel
      obtain ⟨s0, r, s2, h0, hr0⟩ := ents2_spec S rows k c l s rs s1 he' e hel
      obtain ⟨jw, A, B, ms, s3, s4, s5, los, ups, rfl, hw, hu, hlen, hlo, hup⟩ := ent2_spec h0
      have hk2 : 2 + ms.length ≤ S.n + 1 := by omega
      exact ⟨(jw, A, B, ms, los, ups), hw, hu, hlen, hr0,
        block_sound hL1 hbox hr (wf_lo2 (x := x) hn hk2) hlo, block_sound hL1 hbox hr (wf_up2 (x := x) hn hk2) hup⟩
    choose! F hF using hdata
    -- the kept ends are bounded (via the pair facets)
    have hc1 : c - 1 < S.L := by omega
    have kept_lo : ∀ e ∈ l, ∀ lo ∈ (F e).2.2.2.2.1, Wf lo ∧ lo.c < W := by
      intro e hel lo hlo
      obtain ⟨-, -, hlen, hrs, hD, hU⟩ := hF e hel
      have wlo := wf_lo2 (x := x) hn (by omega) lo (hD.1 lo hlo)
      have hu0 := lo2_mem S c e (F e).2.1 (F e).2.2.2.1
      -- any kept upper end of the same entry
      obtain ⟨up, hup, -⟩ := hU.2 _ (up2_mem S c e (F e).2.2.1 (F e).2.2.2.1).1
      have wup := wf_up2 (x := x) hn (by omega) up (hU.1 up hup)
      have := pair2_val hL1 hbox hr hc1 (u := (e.1, up)) (lo := (e.1, lo)) wup wlo (hj e hel) (hj e hel)
        (hpairs _ (tagJ_mem rs false _ _ _ _ hrs (by simpa using hup)) _
          (tagJ_mem rs true _ _ _ _ hrs (by simpa using hlo)))
      exact ⟨wlo, this.2.1⟩
    have kept_up : ∀ e ∈ l, ∀ up ∈ (F e).2.2.2.2.2, Wf up ∧ up.c < W := by
      intro e hel up hup
      obtain ⟨-, -, hlen, hrs, hD, hU⟩ := hF e hel
      have wup := wf_up2 (x := x) hn (by omega) up (hU.1 up hup)
      obtain ⟨lo, hlo, -⟩ := hD.2 _ (lo2_mem S c e (F e).2.1 (F e).2.2.2.1).1
      have wlo := wf_lo2 (x := x) hn (by omega) lo (hD.1 lo hlo)
      have := pair2_val hL1 hbox hr hc1 (u := (e.1, up)) (lo := (e.1, lo)) wup wlo (hj e hel) (hj e hel)
        (hpairs _ (tagJ_mem rs false _ _ _ _ hrs (by simpa using hup)) _
          (tagJ_mem rs true _ _ _ _ hrs (by simpa using hlo)))
      exact ⟨wup, this.1⟩
    -- the frame
    have hρc : 0 < rho x c := hpos c (by omega) (by omega)
    have hρT : ∀ t : Fin k, 0 < rho x (t.1 + 2) := fun t => hpos _ (by omega) (by omega)
    let lowF : (Nat × Int) → Option (Fin k) → Pf
      | e, none => subP (unitP 0 (F e).2.1) (unitP (c - 1) (k8 e.2 1))
      | e, some t => subP (runP S e.1 (2 + t.1) (g8 ((F e).2.2.2.1.getD t.1 0) 1)) (unitP (c - 1) (k8 e.2 1))
    let upF : (Nat × Int) → Option (Fin k) → Pf
      | e, none => subP (unitP 0 (F e).2.2.1) (unitP (c - 1) (k8 e.2 7))
      | e, some t => subP (runP S e.1 (2 + t.1) (g8 ((F e).2.2.2.1.getD t.1 0) 7)) (unitP (c - 1) (k8 e.2 7))
    have memL : ∀ e ∈ l, ∀ a, lowF e a ∈ lo2 S c e (F e).2.1 (F e).2.2.2.1 := by
      intro e hel a
      cases a with
      | none => exact (lo2_mem S c e _ _).1
      | some t =>
        have hlen := (hF e hel).2.2.1
        have := (lo2_mem S c e (F e).2.1 (F e).2.2.2.1).2 t.1 (by omega)
        simpa [lowF, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t.1 < (F e).2.2.2.1.length by omega)] using this
    have memU : ∀ e ∈ l, ∀ b, upF e b ∈ up2 S c e (F e).2.2.1 (F e).2.2.2.1 := by
      intro e hel b
      cases b with
      | none => exact (up2_mem S c e _ _).1
      | some t =>
        have hlen := (hF e hel).2.2.1
        have := (up2_mem S c e (F e).2.2.1 (F e).2.2.2.1).2 t.1 (by omega)
        simpa [upF, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t.1 < (F e).2.2.2.1.length by omega)] using this
    -- values
    set wc : ℝ := 1 / rho x c
    set Xc : ℝ := yv S x c / rho x c
    set wT : Fin k → ℝ := fun t => 1 / rho x (t.1 + 2)
    set XT : Fin k → ℝ := fun t => yv S x (t.1 + 2) / rho x (t.1 + 2)
    set Af : Nat × Int → ℝ := fun e => ((F e).2.1 : ℝ) / 8
    set Bf : Nat × Int → ℝ := fun e => ((F e).2.2.1 : ℝ) / 8
    set mT : Nat × Int → Fin k → ℤ := fun e t => (F e).2.2.2.1.getD t.1 0
    have valL : ∀ e a, (lowF e a).c < W → ev S.L (cf (lowF e a)) x / 8 = icwLo wc wT XT Af mT e a := by
      intro e a hcl
      cases a with
      | none =>
        have E := EV_sub (EV_unit (L := S.L) (x := x) (pos := 0) (F e).2.1 (by omega)) (EV_unit (L := S.L) (x := x) (k8 e.2 1) hc1)
        simp only [lowF] at hcl ⊢
        rw [E.2 hcl, k8_cast, hbox.1]
        simp only [icwLo, Af, wc, rho]
        have := hρc; simp only [rho] at this
        field_simp; ring
      | some t =>
        have E := EV_sub (EV_runP (x := x) hn (i := 2 + t.1) (by omega) (by omega) e.1
          (g8 ((F e).2.2.2.1.getD t.1 0) 1)) (EV_unit (L := S.L) (x := x) (k8 e.2 1) hc1)
        simp only [lowF] at hcl ⊢
        rw [E.2 hcl, k8_cast, g8_cast]
        simp only [icwLo, gapLo, wc, wT, XT, mT, rho]
        have h1 := hρc; have h2 := hρT t; simp only [rho] at h1 h2
        rw [show 2 + t.1 = t.1 + 2 by omega]
        field_simp; ring
    have valU : ∀ e b, (upF e b).c < W → ev S.L (cf (upF e b)) x / 8 = icwUp wc wT XT Bf mT e b := by
      intro e b hcl
      cases b with
      | none =>
        have E := EV_sub (EV_unit (L := S.L) (x := x) (pos := 0) (F e).2.2.1 (by omega)) (EV_unit (L := S.L) (x := x) (k8 e.2 7) hc1)
        simp only [upF] at hcl ⊢
        rw [E.2 hcl, k8_cast, hbox.1]
        simp only [icwUp, Bf, wc, rho]
        have := hρc; simp only [rho] at this
        field_simp; ring
      | some t =>
        have E := EV_sub (EV_runP (x := x) hn (i := 2 + t.1) (by omega) (by omega) e.1
          (g8 ((F e).2.2.2.1.getD t.1 0) 7)) (EV_unit (L := S.L) (x := x) (k8 e.2 7) hc1)
        simp only [upF] at hcl ⊢
        rw [E.2 hcl, k8_cast, g8_cast]
        simp only [icwUp, gapHi, wc, wT, XT, mT, rho]
        have h1 := hρc; have h2 := hρT t; simp only [rho] at h1 h2
        rw [show 2 + t.1 = t.1 + 2 by omega]
        field_simp; ring
    have hfac : ∀ e ∈ l, ∀ e' ∈ l, ∀ a b : Option (Fin k),
        0 ≤ (e'.1:ℝ) * icwUp wc wT XT Bf mT e b - e.1 * icwLo wc wT XT Af mT e' a
          - (e.1:ℝ) * e'.1 * (1 / wc) := by
      intro e hel e' hel' a b
      obtain ⟨-, -, -, hrs, -, hU⟩ := hF e hel
      obtain ⟨-, -, -, hrs', hD', -⟩ := hF e' hel'
      obtain ⟨up', hup', hcu, hru⟩ := dom_get hU (memU e hel b) (fun f hf => (kept_up e hel f hf).2)
      obtain ⟨lo', hlo', hcl, hrl⟩ := dom_get hD' (memL e' hel' a) (fun f hf => (kept_lo e' hel' f hf).2)
      have P := pair2_val hL1 hbox hr hc1 (u := (e.1, up')) (lo := (e'.1, lo')) (kept_up e hel up' hup').1
        (kept_lo e' hel' lo' hlo').1 (hj e hel) (hj e' hel')
        (hpairs _ (tagJ_mem rs false _ _ _ _ hrs (by simpa using hup')) _
          (tagJ_mem rs true _ _ _ _ hrs' (by simpa using hlo')))
      obtain ⟨-, -, P⟩ := P
      simp only [rel, Bool.false_eq_true, if_false, if_true] at hru hrl
      rw [← valU e b hcu, ← valL e' a hcl]
      have j1 : (0:ℝ) ≤ e.1 := Nat.cast_nonneg _
      have j2 : (0:ℝ) ≤ e'.1 := Nat.cast_nonneg _
      have m1 := mul_le_mul_of_nonneg_left hru j2
      have m2 := mul_le_mul_of_nonneg_left hrl j1
      have hw : 1 / wc = x (c - 1) := by simp only [wc, rho]; field_simp
      rw [hw]
      simp only at P
      nlinarith
    -- apply Lemma ICW
    have hfk : f - 1 + c = S.n := by omega
    obtain ⟨e, hel, sT, hA, hB, hbase, hclu, htr⟩ := lemma_ICW (m := f - 1) (ι := Fin k) l hSt hj wc Xc
      (fun i => 1 / rho x (c + 1 + i.1)) (fun i => yv S x (c + 1 + i.1) / rho x (c + 1 + i.1))
      (by simp only [wc]; positivity)
      (fun i => one_div_le_one_div_of_le (hpos _ (by omega) (by omega)) (rho_anti hx' (by omega) (by omega) (by omega)))
      wT XT (fun t => by simp only [wT]; have := hρT t; positivity) Af Bf mT hfac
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
  | [], h => simp [leaf2] at h

end RiffordN6.Ck
