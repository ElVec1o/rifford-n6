module

public import LRSpectrumFull.RiffordN6C.SoundA
public import LRSpectrumFull.RiffordN6.Rules
public import LRSpectrumFull.RiffordN6.Cluster

@[expose] public section


/-!
# Soundness of the `N₆` checker, part B: semantics, sandwich blocks, jumps, Lemma P leaves

A point `x : ℕ → ℝ` carries `ρ_i = x (i-1)` and (phase mode) `y_i = x (n-1 + i-1)`, `i = 2..n`;
`Dom S x`: the box, `ρ_i > 0`, sorted `ρ_{i+1} ≤ ρ_i`. `Good S x`: some window `(j, A, B)` of the
statement has a time `s ∈ [A/8, B/8]` with `‖(s + j y_i)/ρ_i‖ ≥ 1/8` for all `i = 2..n`.
`EV L x f r`: the packed form `f` evaluates to `r` at `x` (under its bound).
-/

namespace RiffordN6.Ck

open Finset CoveringAtInfinity Set
open RiffordN5 (casc cascValid)

/-! ## Evaluation of built forms -/

def EV (L : Nat) (x : Nat → ℝ) (f : Pf) (r : ℝ) : Prop := Wf f ∧ (f.c < W → ev L (cf f) x = r)

section EVlemmas
variable {L : Nat} {x : Nat → ℝ}

lemma EV_zero : EV L x zeroP 0 :=
  ⟨wf_zero, fun hc => by rw [rep_zero.cf_eq hc]; simp [ev]⟩

lemma EV_unit {pos : Nat} (a : Int) (h : pos < L) : EV L x (unitP pos a) (a * x pos) :=
  ⟨wf_unit _ _, fun hc => by rw [cf_unit pos a hc, ev_single L pos a x h]⟩

lemma EV_add {f g : Pf} {r r' : ℝ} (hf : EV L x f r) (hg : EV L x g r') : EV L x (addP f g) (r + r') :=
  ⟨wf_add hf.1 hg.1, fun hc => by
    rw [cf_add hf.1 hg.1 hc, ev_add, hf.2 (lt_of_le_of_lt (c_add_left f g) hc),
      hg.2 (lt_of_le_of_lt (c_add_right f g) hc)]⟩

lemma EV_sub {f g : Pf} {r r' : ℝ} (hf : EV L x f r) (hg : EV L x g r') : EV L x (subP f g) (r - r') :=
  ⟨wf_sub hf.1 hg.1, fun hc => by
    rw [cf_sub hf.1 hg.1 hc, ev_sub, hf.2 (lt_of_le_of_lt (c_sub_left f g) hc),
      hg.2 (lt_of_le_of_lt (c_sub_right f g) hc)]⟩

lemma EV_smul (a : Nat) {f : Pf} {r : ℝ} (hf : EV L x f r) : EV L x (smulP a f) (a * r) :=
  ⟨wf_smul a hf.1, fun hc => by
    rw [cf_smul a hf.1 hc]
    rw [show (fun t => (a:ℤ) * cf f t) = fun t => ((a:ℕ):ℤ) * cf f t from rfl, ev_smul]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · have : f.c < W := by
        refine lt_of_le_of_lt ?_ hc
        show f.c ≤ Nat.mul a f.c
        exact Nat.le_mul_of_pos_left _ ha
      rw [hf.2 this]; push_cast; ring⟩

lemma EV_cf {f : Pf} {r : ℝ} (hf : EV L x f r) (hc : f.c < W) : ev L (cf f) x = r := hf.2 hc

lemma EV_fact {rows : List Pf} {g : Pf} {r : ℝ} (hL : 1 ≤ L) (hx : Box L x) (hr : RowsOK L x rows)
    (hg : EV L x g r) {s s' : List Nat} (h : fact L rows g s = some s') : g.c < W ∧ 0 ≤ r := by
  obtain ⟨hc, h0⟩ := fact_sound hL hx hr hg.1 h
  exact ⟨hc, hg.2 hc ▸ h0⟩

end EVlemmas

/-! ## Points -/

noncomputable def rho (x : Nat → ℝ) (i : Nat) : ℝ := x (i - 1)
noncomputable def yv (S : Stmt) (x : Nat → ℝ) (i : Nat) : ℝ := if S.unit then 0 else x (S.n - 1 + (i - 1))

def Dom (S : Stmt) (x : Nat → ℝ) : Prop :=
  2 ≤ S.n ∧ Box S.L x ∧ (∀ i, 2 ≤ i → i ≤ S.n → 0 < rho x i) ∧
    (∀ i, 2 ≤ i → i < S.n → rho x (i+1) ≤ rho x i)

def Good (S : Stmt) (x : Nat → ℝ) : Prop :=
  ∃ w ∈ S.wins, ∃ s : ℝ, ((w.2.1 : ℤ) : ℝ) / 8 ≤ s ∧ s ≤ ((w.2.2 : ℤ) : ℝ) / 8 ∧
    ∀ i, 2 ≤ i → i ≤ S.n → 1/8 ≤ nd ((s + w.1 * yv S x i) / rho x i)

lemma L_eq (S : Stmt) : S.L = if S.unit then S.n else 2 * S.n - 1 := by
  unfold Stmt.L; cases S.unit <;> rfl

lemma L_ge {S : Stmt} (h : 2 ≤ S.n) : S.n ≤ S.L := by
  rw [L_eq]; split_ifs <;> omega

lemma L_pos {S : Stmt} (h : 2 ≤ S.n) : 1 ≤ S.L := le_trans (by omega) (L_ge h)

lemma EV_runP {S : Stmt} {x : Nat → ℝ} (hn : 2 ≤ S.n) {i : Nat} (hi : 2 ≤ i) (hi' : i ≤ S.n) (j : Nat) (c : Int) :
    EV S.L x (runP S j i c) (c * rho x i - 8 * j * yv S x i) := by
  have hL := L_ge hn
  cases hu : S.unit
  · have e : runP S j i c = addP (unitP (i - 1) c)
        (unitP (S.n - 1 + (i - 1)) (-((8 * j : ℕ) : ℤ))) := by
      simp only [runP, hu, cond_false]; rfl
    rw [e]
    have hL2 : S.n - 1 + (i - 1) < S.L := by rw [L_eq, hu]; simp; omega
    have := EV_add (EV_unit (L := S.L) (x := x) c (by omega : i - 1 < S.L))
      (EV_unit (L := S.L) (x := x) (-((8 * j : ℕ) : ℤ)) hL2)
    convert this using 1
    simp only [rho, yv, hu, Bool.false_eq_true, if_false]
    push_cast [Int.neg_eq_neg, Int.ofNat_eq_coe, Nat.mul_eq]
    try ring
  · have e : runP S j i c = unitP (i - 1) c := by simp [runP, hu]
    rw [e]
    convert EV_unit (L := S.L) (x := x) c (by omega : i - 1 < S.L) using 1
    simp [rho, yv, hu]

/-! ## List and stream combinators -/

lemma allS_cons {α : Type} (p : α → List Nat → Option (List Nat)) (a : α) (l : List α) (s : List Nat) :
    allS p (a :: l) s = (p a s).bind (fun s' => allS p l s') := by
  show Option.casesOn (motive := fun _ => Option (List Nat)) (p a s) none (fun s' => allS p l s') = _
  cases p a s <;> rfl

lemma allS_mem {α : Type} {p : α → List Nat → Option (List Nat)} :
    ∀ (l : List α) (s s' : List Nat), allS p l s = some s' → ∀ a ∈ l, ∃ s1 s2, p a s1 = some s2 := by
  intro l
  induction l with
  | nil => intro s s' _ a ha; simp at ha
  | cons b l ih =>
    intro s s' h a ha
    rw [allS_cons] at h
    cases hb : p b s with
    | none => rw [hb] at h; simp at h
    | some s1 =>
      rw [hb] at h
      simp only [Option.bind_some] at h
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨s, s1, hb⟩
      · exact ih s1 s' h a ha

lemma readInts_len : ∀ (k : Nat) (s : List Nat) (l : List Int) (s' : List Nat),
    readInts k s = some (l, s') → l.length = k := by
  intro k
  induction k with
  | zero => intro s l s' h; simp [readInts] at h; rw [h.1]; rfl
  | succ k ih =>
    intro s l s' h
    match s, h with
    | z :: s, h =>
      simp only [readInts] at h
      split at h
      · simp at h
      · rename_i l1 s1 h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]; simp [ih _ _ _ h1]
    | [], h => simp [readInts] at h

lemma readNat_len : ∀ (k : Nat) (s : List Nat) (l : List Nat) (s' : List Nat),
    readNat k s = some (l, s') → l.length = k := by
  intro k
  induction k with
  | zero => intro s l s' h; simp [readNat] at h; rw [h.1]; rfl
  | succ k ih =>
    intro s l s' h
    match s, h with
    | z :: s, h =>
      simp only [readNat] at h
      split at h
      · simp at h
      · rename_i l1 s1 h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]; simp [ih _ _ _ h1]
    | [], h => simp [readNat] at h

lemma getW_mem : ∀ (l : List (Nat × Int × Int)) (w : Nat) (v : Nat × Int × Int), getW l w = some v → v ∈ l := by
  intro l
  induction l with
  | nil => intro w v h; simp [getW] at h
  | cons a l ih =>
    intro w v h
    cases w with
    | zero => simp [getW] at h; subst h; exact List.mem_cons_self ..
    | succ w => exact List.mem_cons_of_mem _ (ih w v h)

lemma getL_mem : ∀ (l : List (Nat × List (Nat × Int))) (w : Nat) v, getL l w = some v → v ∈ l := by
  intro l
  induction l with
  | nil => intro w v h; simp [getL] at h
  | cons a l ih =>
    intro w v h
    cases w with
    | zero => simp [getL] at h; subst h; exact List.mem_cons_self ..
    | succ w => exact List.mem_cons_of_mem _ (ih w v h)

lemma endsP_mem (S : Stmt) (j : Nat) (c : Int) : ∀ (ms : List Int) (i t : Nat) (ht : t < ms.length),
    runP S j (i + t) (g8 ms[t] c) ∈ endsP S j c i ms := by
  intro ms
  induction ms with
  | nil => intro i t ht; simp at ht
  | cons m ms ih =>
    intro i t ht
    cases t with
    | zero => simp [endsP]
    | succ t =>
      simp only [endsP, List.getElem_cons_succ]
      refine List.mem_cons_of_mem _ ?_
      have := ih (i+1) t (by simpa using ht)
      rwa [show i + 1 + t = i + (t + 1) by omega] at this

lemma endsP_cases (S : Stmt) (j : Nat) (c : Int) : ∀ (ms : List Int) (i : Nat) (f : Pf), f ∈ endsP S j c i ms →
    ∃ t, ∃ ht : t < ms.length, f = runP S j (i + t) (g8 ms[t] c) := by
  intro ms
  induction ms with
  | nil => intro i f h; simp [endsP] at h
  | cons m ms ih =>
    intro i f h
    simp only [endsP, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨t, ht, rfl⟩ := ih (i+1) f h
      exact ⟨t+1, by simpa using ht, by simp [show i + 1 + t = i + (t + 1) by omega]⟩

lemma g8_cast (m c : Int) : ((g8 m c : ℤ) : ℝ) = 8 * m + c := by
  simp [g8, Int.add_def, Int.mul_def]

lemma k8_cast (m c : Int) : ((k8 m c : ℤ) : ℝ) = 8 * m + c := by
  simp [k8, Int.add_def, Int.mul_def]

/-! ## Sandwich blocks -/

/-- `rel true a b : a ≤ b` (lower ends: dominated `≤` dominator), `rel false a b : b ≤ a`. -/
def rel (maxi : Bool) (a b : ℝ) : Prop := if maxi then a ≤ b else b ≤ a

lemma lenEq_mem : ∀ (a : List Pf) (b : List Nat), lenEq a b = true → ∀ e ∈ a, ∃ f, (e, f) ∈ a.zip b := by
  intro a
  induction a with
  | nil => intro b _ e he; simp at he
  | cons x a ih =>
    intro b h e he
    match b, h with
    | f :: b, h =>
      simp only [lenEq] at h
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨f, by simp⟩
      · obtain ⟨f', hf'⟩ := ih b h e he
        exact ⟨f', by simp [hf']⟩
    | [], h => simp [lenEq] at h

lemma keep_mem_zero : ∀ (a : List Pf) (b : List Nat) (e : Pf), (e, 0) ∈ a.zip b → e ∈ keep a b := by
  intro a
  induction a with
  | nil => intro b e h; simp at h
  | cons x a ih =>
    intro b e h
    match b, h with
    | f :: b, h =>
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      cases f with
      | zero =>
        simp only [keep]
        rcases h with ⟨rfl, -⟩ | h
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih b e h)
      | succ f =>
        simp only [keep]
        rcases h with ⟨-, h⟩ | h
        · exact absurd h (by omega)
        · exact ih b e h
    | [], h => simp at h

lemma keep_sub : ∀ (a : List Pf) (b : List Nat) (e : Pf), e ∈ keep a b → e ∈ a := by
  intro a
  induction a with
  | nil => intro b e h; simp [keep] at h
  | cons x a ih =>
    intro b e h
    match b, h with
    | f :: b, h =>
      cases f with
      | zero =>
        simp only [keep, List.mem_cons] at h
        rcases h with rfl | h
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih b e h)
      | succ f => simp only [keep] at h; exact List.mem_cons_of_mem _ (ih b e h)
    | [], h => simp [keep] at h

lemma nthN_keep : ∀ (a : List Pf) (b : List Nat) (p : Nat), lenEq a b = true → nthN b p = 0 →
    nth a p ∈ keep a b := by
  intro a
  induction a with
  | nil =>
    intro b p h1 h2
    match b, h1 with
    | [], _ => simp [nthN] at h2
  | cons x a ih =>
    intro b p h1 h2
    match b, h1 with
    | f :: b, h1 =>
      simp only [lenEq] at h1
      cases p with
      | zero =>
        simp only [nthN] at h2; subst h2
        simp only [keep]; exact List.mem_cons_self ..
      | succ p =>
        simp only [nthN] at h2
        have := ih b p h1 h2
        show nth a p ∈ keep (x :: a) (f :: b)
        cases f with
        | zero => simp only [keep]; exact List.mem_cons_of_mem _ this
        | succ f => simp only [keep]; exact this

lemma nth_mem_or : ∀ (a : List Pf) (p : Nat), nth a p ∈ a ∨ nth a p = zeroP := by
  intro a
  induction a with
  | nil => intro p; right; rfl
  | cons x a ih =>
    intro p
    cases p with
    | zero => left; exact List.mem_cons_self ..
    | succ p =>
      rcases ih p with h | h
      · left; exact List.mem_cons_of_mem _ h
      · right; exact h

section blocks
variable {L : Nat} {x : Nat → ℝ} {rows : List Pf}

lemma domB_sound (hL : 1 ≤ L) (hx : Box L x) (hr : RowsOK L x rows) {maxi : Bool} {all : List Pf}
    {flags : List Nat} (hw : ∀ e ∈ all, Wf e) :
    ∀ (es : List Pf) (fs : List Nat) (s s' : List Nat), (∀ e ∈ es, Wf e) →
      domB L rows maxi all flags es fs s = some s' →
      ∀ e f, (e, f) ∈ es.zip fs → f = 0 ∨ ∃ p, f = p + 1 ∧ nthN flags p = 0 ∧
        e.c < W ∧ (nth all p).c < W ∧ rel maxi (ev L (cf e) x) (ev L (cf (nth all p)) x) := by
  intro es
  induction es with
  | nil => intro fs s s' _ _ e f h; simp at h
  | cons e0 es ih =>
    intro fs s s' hwe h e f hef
    match fs, h with
    | [], h => simp at hef
    | 0 :: fs, h =>
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hef
      rcases hef with ⟨-, rfl⟩ | hef
      · left; rfl
      · exact ih fs s s' (fun e he => hwe e (List.mem_cons_of_mem _ he)) h e f hef
    | (p+1) :: fs, h =>
      simp only [domB] at h
      have wn : Wf (nth all p) := by
        rcases nth_mem_or all p with h' | h'
        · exact hw _ h'
        · rw [h']; exact wf_zero
      have we0 := hwe e0 (List.mem_cons_self ..)
      cases hfl : Nat.beq (nthN flags p) 0
      · simp [hfl] at h
      · simp only [hfl, cond_true] at h
        split at h
        · simp at h
        · rename_i s1 hfa
          simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hef
          rcases hef with ⟨rfl, rfl⟩ | hef
          · right
            refine ⟨p, rfl, Nat.eq_of_beq_eq_true hfl, ?_⟩
            cases maxi
            · simp only [cond_false] at hfa
              obtain ⟨hc, h0⟩ := fact_sound hL hx hr (wf_sub we0 wn) hfa
              rw [cf_sub we0 wn hc, ev_sub] at h0
              exact ⟨lt_of_le_of_lt (c_sub_left _ _) hc, lt_of_le_of_lt (c_sub_right _ _) hc,
                by simp only [rel]; simp; linarith⟩
            · simp only [cond_true] at hfa
              obtain ⟨hc, h0⟩ := fact_sound hL hx hr (wf_sub wn we0) hfa
              rw [cf_sub wn we0 hc, ev_sub] at h0
              exact ⟨lt_of_le_of_lt (c_sub_right _ _) hc, lt_of_le_of_lt (c_sub_left _ _) hc,
                by simp only [rel]; simp; linarith⟩
          · exact ih fs s1 s' (fun e he => hwe e (List.mem_cons_of_mem _ he)) h e f hef

/-- **Sandwich block.** Every end is either kept, or below/above a kept end. -/
lemma block_sound (hL : 1 ≤ L) (hx : Box L x) (hr : RowsOK L x rows) {maxi : Bool} {ends : List Pf}
    (hw : ∀ e ∈ ends, Wf e) {s : List Nat} {kept : List Pf} {s2 : List Nat}
    (h : block L rows maxi ends s = some (kept, s2)) :
    (∀ e ∈ kept, e ∈ ends) ∧ ∀ e ∈ ends, ∃ e' ∈ kept, e' = e ∨
      (e.c < W ∧ e'.c < W ∧ rel maxi (ev L (cf e) x) (ev L (cf e') x)) := by
  simp only [block] at h
  split at h
  · simp at h
  · rename_i fl s1 hfl
    split at h
    · simp at h
    · rename_i s3 hd
      cases hle : lenEq ends fl
      · simp [hle] at h
      · simp only [hle, cond_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨fun e he => keep_sub _ _ _ he, fun e he => ?_⟩
        obtain ⟨f, hf⟩ := lenEq_mem ends fl hle e he
        rcases domB_sound hL hx hr hw ends fl s1 s3 hw hd e f hf with rfl | ⟨p, rfl, hp, hc1, hc2, hrel⟩
        · exact ⟨e, keep_mem_zero _ _ _ hf, Or.inl rfl⟩
        · exact ⟨nth ends p, nthN_keep ends fl p hle hp, Or.inr ⟨hc1, hc2, hrel⟩⟩

end blocks

/-! ## Jumps -/

lemma rng_mem : ∀ (c a g : Nat), g ∈ rng a c ↔ a ≤ g ∧ g < a + c := by
  intro c
  induction c with
  | zero => intro a g; simp [rng]
  | succ c ih => intro a g; simp only [rng, List.mem_cons, ih]; omega

lemma jumpM_spec : ∀ (G : List Nat) (bid : Nat) (J : Pf) (l : List (Nat × Nat)), jumpM bid G = some (J, l) →
    l.map Prod.fst = G ∧ (∀ p ∈ l, 1 ≤ p.2) ∧
    ∀ (L : Nat) (x : Nat → ℝ), (∀ g ∈ G, 1 ≤ g ∧ g ≤ L) →
      EV L x J ((l.map (fun p => (2 * p.2 : ℝ) * x (p.1 - 1))).sum) := by
  intro G
  induction G with
  | nil =>
    intro bid J l h
    simp only [jumpM] at h
    cases hb : Nat.beq bid 0
    · simp [hb] at h
    · simp only [hb, cond_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, by simp, fun L x _ => by simpa using (EV_zero : EV L x zeroP 0)⟩
  | cons g G ih =>
    intro bid J l h
    simp only [jumpM] at h
    cases hb : Nat.beq (Nat.mod bid 4) 0
    · simp only [hb, cond_false] at h
      split at h
      · simp at h
      · rename_i J' l' h'
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2, h3⟩ := ih _ _ _ h'
        have hd : 1 ≤ Nat.mod bid 4 := by
          have := Nat.ne_of_beq_eq_false hb; omega
        refine ⟨by simp [h1], ?_, fun L x hG => ?_⟩
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact hd
          · exact h2 p hp
        · have hg := hG g (List.mem_cons_self ..)
          have := EV_add (EV_unit (L := L) (x := x) (Int.ofNat (Nat.mul 2 (Nat.mod bid 4))) (by omega : g - 1 < L))
            (h3 L x (fun g' hg' => hG g' (List.mem_cons_of_mem _ hg')))
          convert this using 1
          simp [Nat.mul_eq]
    · simp [hb] at h

lemma valM_spec (J : Pf) : ∀ (l : List (Nat × Nat)) (v : Pf), v ∈ valM J l →
    ∃ p ∈ l, v = subP (unitP (p.1 - 1) (Int.ofNat (Nat.mul 8 p.2))) J := by
  intro l
  induction l with
  | nil => intro v h; simp [valM] at h
  | cons p l ih =>
    intro v h
    obtain ⟨g, d⟩ := p
    simp only [valM, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨(g, d), List.mem_cons_self .., rfl⟩
    · obtain ⟨q, hq, rfl⟩ := ih v h
      exact ⟨q, List.mem_cons_of_mem _ hq, rfl⟩

/-- Real cascade data of the skipped runners. -/
noncomputable def cascR (x : Nat → ℝ) (φ : Nat → ℝ) (G : List Nat) : List (ℝ × ℝ) :=
  G.map (fun g => (rho x g, φ g))

lemma cascP_spec (L : Nat) (x : Nat → ℝ) (φ : Nat → ℝ) : ∀ (G : List Nat), (∀ g ∈ G, 1 ≤ g ∧ g ≤ L) →
    EV L x (cascP G).1 (8 * casc (1/8) (cascR x φ G)) ∧ (∀ v ∈ (cascP G).2, Wf v) ∧
    ((∀ v ∈ (cascP G).2, v.c < W ∧ 0 ≤ ev L (cf v) x) → (cascP G).1.c < W →
      cascValid (1/8) (cascR x φ G)) := by
  intro G
  induction G with
  | nil => intro _; refine ⟨?_, by simp [cascP], fun _ _ => by simp [cascR, cascValid]⟩
           simpa [cascP, cascR, casc] using (EV_zero : EV L x zeroP 0)
  | cons g G ih =>
    intro hG
    obtain ⟨i1, i2, i3⟩ := ih (fun g' hg' => hG g' (List.mem_cons_of_mem _ hg'))
    have hg := hG g (List.mem_cons_self ..)
    have hu2 := EV_unit (L := L) (x := x) 2 (by omega : g - 1 < L)
    have hu6 := EV_unit (L := L) (x := x) 6 (by omega : g - 1 < L)
    have e1 : (cascP (g :: G)).1 = addP (smulP 2 (cascP G).1) (unitP (g - 1) 2) := rfl
    have e2 : (cascP (g :: G)).2 = subP (unitP (g - 1) 6) (cascP G).1 :: (cascP G).2 := rfl
    refine ⟨?_, ?_, fun hv hc => ?_⟩
    · rw [e1]
      convert EV_add (EV_smul 2 i1) hu2 using 1
      simp only [cascR, List.map_cons, casc, rho]; push_cast; ring
    · rw [e2]; intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact wf_sub (wf_unit _ _) i1.1
      · exact i2 v hv
    · rw [e2] at hv
      have hv0 := hv _ (List.mem_cons_self ..)
      have hcG : (cascP G).1.c < W := lt_of_le_of_lt (c_sub_right _ _) hv0.1
      have E := EV_sub hu6 i1
      rw [E.2 hv0.1] at hv0
      have := hv0.2
      simp only [cascR, List.map_cons, cascValid]
      refine ⟨?_, i3 (fun v hv' => hv v (List.mem_cons_of_mem _ hv')) hcG⟩
      show casc (1/8) (cascR x φ G) ≤ (1 - 2 * (1/8)) * rho x g
      simp only [rho]; push_cast at this; linarith

lemma valM_mem (J : Pf) : ∀ (l : List (Nat × Nat)) (p : Nat × Nat), p ∈ l →
    subP (unitP (p.1 - 1) (Int.ofNat (Nat.mul 8 p.2))) J ∈ valM J l := by
  intro l
  induction l with
  | nil => intro p h; simp at h
  | cons q l ih =>
    intro p h
    obtain ⟨g, d⟩ := q
    simp only [valM, List.mem_cons]
    rcases List.mem_cons.1 h with rfl | h
    · left; rfl
    · right; exact ih p h

/-- **Jump soundness**: the skipped runners `G` are good somewhere in any interval of length `J/8`. -/
lemma jumpData_sound {S : Stmt} {x : Nat → ℝ} (hx : Dom S x) {G : List Nat}
    (hG : ∀ g ∈ G, 2 ≤ g ∧ g ≤ S.n) {bid : Nat} {J : Pf} {vs : List Pf}
    (h : jumpData bid G = some (J, vs)) :
    Wf J ∧ (∀ v ∈ vs, Wf v) ∧ ∀ φ : Nat → ℝ, J.c < W → (∀ v ∈ vs, v.c < W ∧ 0 ≤ ev S.L (cf v) x) →
      0 ≤ ev S.L (cf J) x ∧ ∀ c d, c ≤ d → ev S.L (cf J) x / 8 ≤ d - c →
        ∃ t ∈ Icc c d, ∀ g ∈ G, 1/8 ≤ nd (t / rho x g + φ g) := by
  obtain ⟨hn, hbox, hpos, _⟩ := hx
  have hL := L_ge hn
  have hG' : ∀ g ∈ G, 1 ≤ g ∧ g ≤ S.L := fun g hg => ⟨by have := hG g hg; omega, by have := hG g hg; omega⟩
  simp only [jumpData] at h
  cases hb : Nat.beq bid 0
  · simp only [hb, cond_false] at h
    split at h
    · simp at h
    · rename_i J' l hJ
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2, h3⟩ := jumpM_spec G bid J' l hJ
      have EJ := h3 S.L x hG'
      have hl : ∀ p ∈ l, 2 ≤ p.1 ∧ p.1 ≤ S.n := fun p hp => hG p.1 (h1 ▸ List.mem_map_of_mem hp)
      have EV_v : ∀ p ∈ l, EV S.L x (subP (unitP (p.1 - 1) (Int.ofNat (Nat.mul 8 p.2))) J')
          (((Int.ofNat (Nat.mul 8 p.2) : ℤ) : ℝ) * x (p.1 - 1) - (l.map (fun p => (2 * p.2 : ℝ) * x (p.1 - 1))).sum) :=
        fun p hp => EV_sub (EV_unit _ (by have := hl p hp; omega)) EJ
      refine ⟨EJ.1, fun v hv => ?_, fun φ hc hv => ?_⟩
      · obtain ⟨p, hp, rfl⟩ := valM_spec J' l v hv
        exact (EV_v p hp).1
      · rw [EJ.2 hc]
        have hsum : (l.map (fun p => (2 * p.2 : ℝ) * x (p.1 - 1))).sum
            = ∑ i : Fin l.length, (l[i.1].2 : ℝ) * (2 * (1/8) * rho x l[i.1].1) * 8 := by
          rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
          refine Finset.sum_congr rfl (fun i _ => ?_); simp only [rho]; ring
        have hvi : ∀ i : Fin l.length, ∑ i' : Fin l.length, (l[i'.1].2 : ℝ) * (2 * (1/8) * rho x l[i'.1].1)
            ≤ (l[i.1].2 : ℝ) * rho x l[i.1].1 := by
          intro i
          have hp : l[i.1] ∈ l := List.getElem_mem _
          have hm := hv _ (valM_mem J' l _ hp)
          rw [(EV_v _ hp).2 hm.1, hsum, ← Finset.sum_mul] at hm
          have h8 := hm.2
          simp only [rho, Int.ofNat_eq_coe, Nat.mul_eq] at h8 ⊢
          push_cast at h8
          linarith
        have hρ : ∀ i : Fin l.length, 0 < rho x l[i.1].1 := fun i =>
          hpos _ (hl _ (List.getElem_mem _)).1 (hl _ (List.getElem_mem _)).2
        refine ⟨?_, fun c d hcd hlen => ?_⟩
        · rw [hsum]
          exact Finset.sum_nonneg (fun i _ => by have := hρ i; positivity)
        · rw [hsum, ← Finset.sum_mul] at hlen
          obtain ⟨t, ht, hgood⟩ := jump_M (ιG := Fin l.length) (δ := 1/8) (by norm_num)
            (fun i => rho x l[i.1].1) (fun i => φ l[i.1].1) (fun i => l[i.1].2) hρ
            (fun i => h2 _ (List.getElem_mem _)) hvi c d hcd (by linarith)
          refine ⟨t, ht, fun g hg => ?_⟩
          rw [← h1] at hg
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
          exact hgood ⟨i, hi⟩
  · simp only [hb, cond_true, Option.some.injEq] at h
    have c0 := cascP_spec S.L x (fun _ => 0) G hG'
    rw [h] at c0
    refine ⟨c0.1.1, c0.2.1, fun φ hc hv => ?_⟩
    obtain ⟨e1, -, e3⟩ := cascP_spec S.L x φ G hG'
    rw [h] at e1 e3
    have hval := e3 hv hc
    rw [e1.2 hc]
    have hpos' : ∀ r ∈ cascR x φ G, 0 < r.1 := by
      intro r hr
      simp only [cascR, List.mem_map] at hr
      obtain ⟨g, hg, rfl⟩ := hr
      exact hpos g (hG g hg).1 (hG g hg).2
    refine ⟨by have := RiffordN5.casc_nonneg (by norm_num : (0:ℝ) ≤ 1/8) _ hpos'; linarith,
      fun c d hcd hlen => ?_⟩
    obtain ⟨t, ht, hg⟩ := jump_cascade (by norm_num) _ hpos' hval c d hcd (by linarith)
    exact ⟨t, ht, fun g hgG => hg (rho x g, φ g) (List.mem_map_of_mem hgG)⟩

end RiffordN6.Ck
