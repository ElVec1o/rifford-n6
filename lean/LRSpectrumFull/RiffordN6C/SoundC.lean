module

public import LRSpectrumFull.RiffordN6C.SoundB

@[expose] public section


/-!
# Soundness of the `N₆` checker, part C: the three witness kinds

* `leaf0_sound` (kind 0): sandwich blocks + jump + `lemma_P`;
* `leaf2_sound` (kind 2): per-entry sandwich blocks + pair facets + `lemma_ICW`;
* `leaf3_sound` (kind 3): facets + `lemma_CW`.
Kinds 2 and 3 use the certified list statements (`TabOK S`): every table list `(f, l)` with
`f + 1 ≤ n` satisfies `St (f - 1) l`.
-/

namespace RiffordN6.Ck

open Finset CoveringAtInfinity Set

/-! ## Common facts -/

lemma rho_anti {S : Stmt} {x : Nat → ℝ} (hx : Dom S x) {a b : Nat} (ha : 2 ≤ a) (hab : a ≤ b)
    (hb : b ≤ S.n) : rho x b ≤ rho x a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact le_trans (hx.2.2.2 b (by omega) (by omega)) (ih (by omega))

lemma pos_eq {ρ y s : ℝ} (hρ : 0 < ρ) (j : ℝ) : j * (y / ρ) + s * (1 / ρ) = (s + j * y) / ρ := by
  field_simp; ring

lemma yv_unit {S : Stmt} {x : Nat → ℝ} (hu : S.unit = true) (i : Nat) : yv S x i = 0 := by
  simp [yv, hu]

/-- The dilation of an entry may be replaced by the window's when they agree or in unit mode. -/
lemma dil_eq {S : Stmt} {x : Nat → ℝ} {je jw : Nat} (h : S.unit = true ∨ jw = je) (i : Nat) (s : ℝ) :
    (s + (je:ℝ) * yv S x i) = s + (jw:ℝ) * yv S x i := by
  rcases h with h | rfl
  · simp [yv_unit h]
  · rfl

lemma table_spec : ∀ L ∈ table, 2 ≤ L.1 ∧ ∀ e ∈ L.2, 1 ≤ e.1 := by decide

/-- The certified lists usable inside the statement `S`. -/
def TabOK (S : Stmt) : Prop := ∀ L ∈ table, L.1 + 1 ≤ S.n → St (L.1 - 1) L.2

/-! ## Kind 0 -/

lemma pairs0_sound {L : Nat} {x : Nat → ℝ} {rows : List Pf} (hL : 1 ≤ L) (hx : Box L x)
    (hr : RowsOK L x rows) {lows ups klo kup : List Pf} {J : Pf}
    (hwl : ∀ e ∈ lows, Wf e) (hwu : ∀ e ∈ ups, Wf e) (hJ : Wf J)
    (hbl : (∀ e ∈ klo, e ∈ lows) ∧ ∀ e ∈ lows, ∃ e' ∈ klo, e' = e ∨
      (e.c < W ∧ e'.c < W ∧ rel true (ev L (cf e) x) (ev L (cf e') x)))
    (hbu : (∀ e ∈ kup, e ∈ ups) ∧ ∀ e ∈ ups, ∃ e' ∈ kup, e' = e ∨
      (e.c < W ∧ e'.c < W ∧ rel false (ev L (cf e) x) (ev L (cf e') x)))
    (hp : ∀ lo ∈ klo, ∀ up ∈ kup, ∃ s1 s2, fact L rows (subP (subP up lo) J) s1 = some s2) :
    ∀ lo ∈ lows, ∀ up ∈ ups, lo.c < W ∧ up.c < W ∧ J.c < W ∧
      ev L (cf J) x ≤ ev L (cf up) x - ev L (cf lo) x := by
  intro lo hlo up hup
  obtain ⟨lo', hlo', hl⟩ := hbl.2 lo hlo
  obtain ⟨up', hup', hu⟩ := hbu.2 up hup
  obtain ⟨s1, s2, hf⟩ := hp lo' hlo' up' hup'
  have wlo' := hwl _ (hbl.1 _ hlo'); have wup' := hwu _ (hbu.1 _ hup')
  have w1 := wf_sub wup' wlo'
  obtain ⟨hc, h0⟩ := fact_sound hL hx hr (wf_sub w1 hJ) hf
  have hc1 : (subP up' lo').c < W := lt_of_le_of_lt (c_sub_left _ _) hc
  have hcJ : J.c < W := lt_of_le_of_lt (c_sub_right _ _) hc
  have hcu : up'.c < W := lt_of_le_of_lt (c_sub_left _ _) hc1
  have hcl : lo'.c < W := lt_of_le_of_lt (c_sub_right _ _) hc1
  rw [cf_sub w1 hJ hc, ev_sub, cf_sub wup' wlo' hc1, ev_sub] at h0
  refine ⟨?_, ?_, hcJ, ?_⟩
  · rcases hl with rfl | ⟨h1, _, _⟩ <;> assumption
  · rcases hu with rfl | ⟨h1, _, _⟩ <;> assumption
  · rcases hl with rfl | ⟨_, _, h3⟩ <;> rcases hu with rfl | ⟨_, _, h4⟩ <;>
      simp only [rel, if_true, Bool.false_eq_true, if_false] at * <;> linarith

theorem leaf0_sound {S : Stmt} {x : Nat → ℝ} (hx : Dom S x) {rows : List Pf} (hr : RowsOK S.L x rows)
    {s s' : List Nat} (h : leaf0 S rows s = some s') : Good S x := by
  obtain ⟨hn, hbox, hpos, hsort⟩ := hx
  have hL1 := L_pos hn
  match s, h with
  | bid :: k :: w :: s, h =>
    simp only [leaf0] at h
    by_cases hk' : k ≤ S.n - 1
    swap
    · simp [Bool.cond_eq_ite, Nat.ble_eq, hk'] at h
    simp only [Bool.cond_eq_ite, Nat.ble_eq, Nat.sub_eq, hk', if_true] at h
    cases hw : getW S.wins w with
    | none => simp [hw] at h
    | some v =>
    obtain ⟨j, A, B⟩ := v
    cases hms : readInts k s with
    | none => simp [hw, hms] at h
    | some r =>
    obtain ⟨ms, s1⟩ := r
    cases hjd : jumpData bid (rng (k+2) (S.n - 1 - k)) with
    | none => simp [hw, hms, hjd] at h
    | some r =>
    obtain ⟨J, vs⟩ := r
    simp only [hw, hms, hjd] at h
    cases hlo : block S.L rows true (unitP 0 A :: endsP S j 1 2 ms) s1 with
    | none => simp [hlo] at h
    | some r =>
    obtain ⟨klo, s2⟩ := r
    simp only [hlo] at h
    cases hup : block S.L rows false (unitP 0 B :: endsP S j 7 2 ms) s2 with
    | none => simp [hup] at h
    | some r =>
    obtain ⟨kup, s3⟩ := r
    simp only [hup] at h
    cases hv : allS (fact S.L rows) vs s3 with
    | none => simp [hv] at h
    | some s4 =>
    simp only [hv] at h
    -- facts
    have hlen := readInts_len k s ms s1 hms
    have hx : Dom S x := ⟨hn, hbox, hpos, hsort⟩
    set G := rng (k+2) (S.n - 1 - k) with hGdef
    have hG : ∀ g ∈ G, 2 ≤ g ∧ g ≤ S.n := by
      intro g hg; rw [hGdef, rng_mem] at hg; omega
    obtain ⟨wJ, wvs, hjump⟩ := jumpData_sound hx hG hjd
    have hval : ∀ v ∈ vs, v.c < W ∧ 0 ≤ ev S.L (cf v) x := fun v hv' => by
      obtain ⟨s1, s2, hf⟩ := allS_mem vs _ _ hv v hv'
      exact fact_sound hL1 hbox hr (wvs v hv') hf
    have EVe : ∀ (c : Int) (f : Pf), f ∈ endsP S j c 2 ms → ∃ t, ∃ ht : t < k,
        f = runP S j (2 + t) (g8 ms[t] c) ∧
        EV S.L x f ((g8 ms[t] c : ℝ) * rho x (2+t) - 8 * j * yv S x (2+t)) := by
      intro c f hf
      obtain ⟨t, ht, rfl⟩ := endsP_cases S j c ms 2 f hf
      exact ⟨t, by omega, rfl, EV_runP hn (by omega) (by omega) j _⟩
    have wl : ∀ e ∈ unitP 0 A :: endsP S j 1 2 ms, Wf e := by
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact wf_unit _ _
      · obtain ⟨t, ht, -, hE⟩ := EVe 1 e he; exact hE.1
    have wu : ∀ e ∈ unitP 0 B :: endsP S j 7 2 ms, Wf e := by
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact wf_unit _ _
      · obtain ⟨t, ht, -, hE⟩ := EVe 7 e he; exact hE.1
    have hP := pairs0_sound hL1 hbox hr wl wu wJ (block_sound hL1 hbox hr wl hlo)
      (block_sound hL1 hbox hr wu hup)
      (fun lo hl up hu => by
        obtain ⟨s5, s6, hf⟩ := allS_mem _ _ _ h lo hl
        obtain ⟨s7, s8, hf'⟩ := allS_mem _ _ _ hf up hu
        exact ⟨s7, s8, hf'⟩)
    have hJc : J.c < W := (hP _ (List.mem_cons_self ..) _ (List.mem_cons_self ..)).2.2.1
    obtain ⟨hJ0, hjmp⟩ := hjump (fun g => j * yv S x g / rho x g) hJc hval
    -- the frame of `lemma_P`
    have hρT : ∀ t : Fin k, 0 < rho x (t.1 + 2) := fun t => hpos _ (by omega) (by omega)
    -- lower and upper ends as reals
    have hEA : EV S.L x (unitP 0 A) (A * x 0) := EV_unit A (by omega)
    have hEB : EV S.L x (unitP 0 B) (B * x 0) := EV_unit B (by omega)
    have hx0 : x 0 = 1 := hbox.1
    let lowF : Option (Fin k) → Pf
      | none => unitP 0 A
      | some t => runP S j (2 + t.1) (g8 (ms[t.1]'(by omega)) 1)
    let upF : Option (Fin k) → Pf
      | none => unitP 0 B
      | some t => runP S j (2 + t.1) (g8 (ms[t.1]'(by omega)) 7)
    have memL : ∀ o, lowF o ∈ unitP 0 A :: endsP S j 1 2 ms := by
      intro o; cases o with
      | none => exact List.mem_cons_self ..
      | some t => exact List.mem_cons_of_mem _ (endsP_mem S j 1 ms 2 t.1 (by omega))
    have memU : ∀ o, upF o ∈ unitP 0 B :: endsP S j 7 2 ms := by
      intro o; cases o with
      | none => exact List.mem_cons_self ..
      | some t => exact List.mem_cons_of_mem _ (endsP_mem S j 7 ms 2 t.1 (by omega))
    have valL : ∀ o, (lowF o).c < W → ev S.L (cf (lowF o)) x / 8 =
        lowP (1/8) ((A:ℝ)/8) (fun t : Fin k => rho x (t.1+2)) (fun t => j * yv S x (t.1+2) / rho x (t.1+2))
          (fun t => ms[t.1]'(by omega)) o := by
      intro o hc
      cases o with
      | none => simp only [lowF] at hc ⊢; rw [hEA.2 hc, hx0]; simp [lowP]
      | some t =>
        simp only [lowF] at hc ⊢
        rw [(EV_runP hn (by omega) (by omega) j _).2 hc, g8_cast]
        simp only [lowP]
        have := hρT t
        rw [show 2 + t.1 = t.1 + 2 by omega]
        field_simp; ring
    have valU : ∀ o, (upF o).c < W → ev S.L (cf (upF o)) x / 8 =
        upP (1/8) ((B:ℝ)/8) (fun t : Fin k => rho x (t.1+2)) (fun t => j * yv S x (t.1+2) / rho x (t.1+2))
          (fun t => ms[t.1]'(by omega)) o := by
      intro o hc
      cases o with
      | none => simp only [upF] at hc ⊢; rw [hEB.2 hc, hx0]; simp [upP]
      | some t =>
        simp only [upF] at hc ⊢
        rw [(EV_runP hn (by omega) (by omega) j _).2 hc, g8_cast]
        simp only [upP]
        have := hρT t
        rw [show 2 + t.1 = t.1 + 2 by omega]
        field_simp; ring
    obtain ⟨t, ht, htr, hsk⟩ := lemma_P (ιG := {g // g ∈ G}) (δ := 1/8) (by norm_num) ((A:ℝ)/8) ((B:ℝ)/8)
      (fun t : Fin k => rho x (t.1+2)) (fun t => j * yv S x (t.1+2) / rho x (t.1+2))
      (fun t => ms[t.1]'(by omega)) hρT (fun g => rho x g.1) (fun g => j * yv S x g.1 / rho x g.1)
      (ev S.L (cf J) x / 8) (by linarith)
      (fun c d hcd hl => by
        obtain ⟨t, ht, hg⟩ := hjmp c d hcd hl
        exact ⟨t, ht, fun g => hg g.1 g.2⟩)
      (fun a b => by
        obtain ⟨h1, h2, -, h4⟩ := hP _ (memL a) _ (memU b)
        rw [← valL a h1, ← valU b h2]; linarith)
    refine ⟨(j, A, B), getW_mem _ _ _ hw, t, ht.1, ht.2, fun i hi hi' => ?_⟩
    simp only
    have hρi := hpos i hi hi'
    rw [add_div]
    by_cases hik : i ≤ k + 1
    · have := htr ⟨i - 2, by omega⟩
      simp only at this
      rw [show i - 2 + 2 = i by omega] at this
      exact this
    · have hiG : i ∈ G := by
        rw [hGdef, rng_mem]; omega
      exact hsk ⟨i, hiG⟩
  | [], h => simp [leaf0] at h
  | [_], h => simp [leaf0] at h
  | [_, _], h => simp [leaf0] at h

end RiffordN6.Ck
