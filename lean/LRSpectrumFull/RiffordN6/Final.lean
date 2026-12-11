module

public import LRSpectrumFull.RiffordN6.Main
public import LRSpectrumFull.CoveringEffective

@[expose] public section


/-! # `N₆ = 2`, conditional on the search statements (lower bound from `CoveringEffective`) -/

open CoveringAtInfinity

namespace RiffordN6

/-- **`N₆ = 2`**, given `St(5; L2.3)`, `U`, `P1`, `P2a`. -/
theorem riffordN_six_of (hL : St 4 L23) (hU : U_stmt) (hP1 : P1_stmt) (hP2 : P2a_stmt) :
    riffordN 6 = 2 :=
  le_antisymm (riffordN_six_le_of hL hU hP1 hP2) (two_le_riffordN 6 (by norm_num) (by norm_num))

/-- **`N₆ = 2`** from the search statements in certificate form: the 50 lists, `U`, `P1`, `P2a`. -/
theorem riffordN_six_of_search (hLs : Lists_stmt) (hU : U_stmt) (hP1 : P1_stmt)
    (hP2 : P2a_stmt) : riffordN 6 = 2 :=
  riffordN_six_of (st_of_search (hLs _ L23_mem)) hU hP1 hP2

end RiffordN6

#print axioms RiffordN6.riffordN_six_of
#print axioms RiffordN6.riffordN_six_of_search
