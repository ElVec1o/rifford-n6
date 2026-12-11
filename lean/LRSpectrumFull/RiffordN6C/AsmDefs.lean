module

public import LRSpectrumFull.RiffordN6C.Ck

/-!
# Part statements for the generated `N₆` certificate modules (seat N6L-E)

A statement is split into *parts*. The global cell list `G` lists the root cell of every part,
`G[0]` being the statement's root cell, and a part may refer (by a global hole `4 k`) only to
parts `k > g`. `PartOK S G g` says: part `g` is a bundle whose slices all pass `chkSlice` with
`gme = g + 1` and whose first local cell is `G[g]` (`nthO cells 0 = nthO G g`). It mentions no certificate data, so the
generated data modules keep their data private and export only this statement.
-/

@[expose] public section

namespace RiffordN6.Ck

/-- Part `g` of `G` is certified (existentially over the private bundle data). -/
def PartOK (S : Stmt) (G : List (List (List Int))) (g : Nat) : Prop :=
  ∃ cells : List (List (List Int)), ∃ ds : List (List Nat),
    AllOk S G (Nat.succ g) cells 0 ds ∧ ds.length = cells.length ∧ nthO cells 0 = nthO G g

/-- `PartsFrom S G n g`: parts `g, g+1, …, g+n-1` are certified. -/
def PartsFrom (S : Stmt) (G : List (List (List Int))) (n : Nat) : Nat → Prop :=
  Nat.rec (motive := fun _ => Nat → Prop) (fun _ => True)
    (fun _ ih g => PartOK S G g ∧ ih (Nat.succ g)) n

theorem PartsFrom.get {S : Stmt} {G : List (List (List Int))} :
    ∀ (n g : Nat), PartsFrom S G n g → ∀ k, g ≤ k → k < g + n → PartOK S G k
  | 0, _, _, k, h1, h2 => absurd h2 (by omega)
  | n+1, g, h, k, h1, h2 => by
    by_cases hk : k = g
    · subst hk; exact h.1
    · exact PartsFrom.get n (g+1) h.2 k (by omega) (by omega)

end RiffordN6.Ck

end
