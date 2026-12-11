module

public import LRSpectrumFull.RiffordN6C.AsmDefs
public import LRSpectrumFull.RiffordN6C.SoundF

@[expose] public section


/-!
# From certified parts to covered global cells (seat N6L-E)

`cover_all`: if all `N = G.length` parts of a statement are certified (`PartsFrom S G N 0`),
every global cell is covered (`Cov S`), by downward induction on the part index, using seat D's
`bundle_sound` (a part refers only to parts with larger index, `gme = g + 1`).
-/

namespace RiffordN6.Ck

lemma nthO_none : ∀ (G : List (List (List Int))) (k : Nat), G.length ≤ k → nthO G k = none
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (by simp)
  | _ :: l, k+1, h => nthO_none l k (by simp at h; omega)

theorem cover_all {S : Stmt} (hT : TabOK S) {G : List (List (List Int))} (N : Nat)
    (hN : G.length = N) (hP : PartsFrom S G N 0) :
    ∀ k c, nthO G k = some c → Cov S c := by
  have key : ∀ m k c, N - m ≤ k → nthO G k = some c → Cov S c := by
    intro m
    induction m with
    | zero =>
      intro k c h1 h2
      rw [nthO_none G k (by omega)] at h2; exact absurd h2 (by simp)
    | succ m ih =>
      intro k c h1 h2
      by_cases hk : N - m ≤ k
      · exact ih k c hk h2
      have hkN : k < N := by
        rcases Nat.lt_or_ge k G.length with h | h
        · omega
        · rw [nthO_none G k h] at h2; exact absurd h2 (by simp)
      obtain ⟨cells, ds, hA, hlen, hc0⟩ := PartsFrom.get N 0 hP k (Nat.zero_le k) (by omega)
      exact bundle_sound hT hA hlen (fun k' c' hk' h' => ih k' c' (by omega) h') 0 c (hc0 ▸ h2)
  intro k c h
  exact key N k c (by omega) h

end RiffordN6.Ck
