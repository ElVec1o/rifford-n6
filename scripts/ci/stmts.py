#!/usr/bin/env python3
"""Statement table of the N_6 = 2 kernel check (thin glue, no data processing).

  stmts.py tsv STREAMDIR      print  NAME  CERTDIR  SEXPR  KIND  F   (KIND: U | P1 | P2a | list; F = list size)
  stmts.py final OUT.lean NS  write the final assembly module (imports every E/<NAME>/Asm, proves riffordN_six)

List statements are named T00..T49 after their index in `RiffordN6.Ck.table`; the certificate directory of
each is found by matching its header windows against the table (so the mapping is checked, not assumed).
"""
import os, sys

TABLE = ("4 1:0 2:0;4 1:0 3:0;4 2:0 3:0;4 1:0 2:0 3:0;5 1:0 2:0 3:0 5:0;5 1:0 2:0 4:0 5:0;5 2:0 3:0 4:0 5:0;"
         "5 1:0 2:0 3:0 4:0 5:0;5 1:-1 2:-1 3:-1 5:-1;5 1:-1 2:-1 4:-1 5:-1;5 2:-1 3:-1 4:-1 5:-1;4 1:-1 2:-1;"
         "4 1:-1 3:-1;4 2:-1 3:-1;4 1:-1 2:-1 3:-1;4 1:0 1:1;4 1:0 1:2;4 1:0 1:3;4 1:0 1:4;4 1:0 1:6;4 1:0 2:-5;"
         "4 1:0 2:-4;4 1:0 2:-3;4 1:0 2:-2;4 1:0 2:-1;4 1:0 2:1;4 1:0 2:2;4 1:0 2:3;4 1:0 2:4;4 1:0 2:5;4 1:0 2:6;"
         "4 1:0 3:-5;4 1:0 3:-4;4 1:0 3:-3;4 1:0 3:-2;4 1:0 3:-1;4 1:0 3:1;4 1:0 3:2;4 1:0 3:3;4 1:0 3:4;4 1:0 3:5;"
         "4 2:0 3:-2;4 2:0 3:-1;4 2:0 3:1;4 2:0 2:1;4 2:0 2:2;4 2:0 2:3;4 3:0 3:1;4 3:0 3:2;4 3:0 3:3")

def table():
    out = []
    for e in TABLE.split(";"):
        p = e.split()
        out.append((int(p[0]), [tuple(int(x) for x in q.split(":")) for q in p[1:]]))
    return out

def hdr(d):
    n, wins, ident = None, [], None
    for l in open(os.path.join(d, "hdr.txt")):
        f = l.split()
        if not f: continue
        if f[0] == "n": n = int(f[1])
        if f[0] == "id": ident = f[1]
        if f[0] == "win":
            j, a, b = int(f[1]), int(f[2]), int(f[3])
            assert (a - 1) % 8 == 0 and b == a + 6, l
            wins.append((j, (a - 1) // 8))
    return ident, n, wins

def stmts(root):
    rows = [("U", "real9_U", "RiffordN6.Ck.stU", "U", 0), ("P1", "real9_P1", "RiffordN6.Ck.stP1", "P1", 0),
            ("P2a", "real9_P2a", "RiffordN6.Ck.stP2a", "P2a", 0)]
    cand = ["L1a", "L1b", "L1c", "L1d", "L2_0", "L2_1", "L2_2", "L2_3"] + \
           ["lists9/" + x for x in sorted(os.listdir(os.path.join(root, "lists9")))]
    found = {}
    for c in cand:
        ident, n, wins = hdr(os.path.join(root, c))
        for k, (f, l) in enumerate(table()):
            if f == n and l == wins and k not in found:
                found[k] = c; break
        else:
            sys.exit("no unused table entry for %s" % c)
    assert sorted(found) == list(range(50)), "table not covered"
    for k in range(50):
        f, l = table()[k]
        sexpr = "RiffordN6.Ck.stList %d [%s]" % (f, ", ".join("(%d,%d)" % e for e in l))
        rows.append(("T%02d" % k, found[k], sexpr, "list", f))
    return rows

def final(out, ns="RiffordN6.E"):
    tab = table()
    L = []
    L.append("module\n")
    L.append("public import LRSpectrumFull.RiffordN6C.AsmCover")
    L.append("public import LRSpectrumFull.RiffordN6.Final")
    for s in ["U", "P1", "P2a"] + ["T%02d" % k for k in range(50)]:
        L.append("import LRSpectrumFull.RiffordN6C.E.%s.Asm" % s)
    L.append("\n/-! Generated (seat N6L-E): `N₆ = 2` from the 53 certified statements and the soundness of the checker. -/\n")
    L.append("@[expose] public section\n\nnamespace RiffordN6.Ck\nopen RiffordN6\n")
    def cov(s, tab_pf):
        return ("cover_all (S := %s.%s.S) (%s) _ %s.%s.G.len %s.%s.parts 0 (nthC %s.%s.G 0) rfl" % (ns, s, tab_pf, ns, s, ns, s, ns, s))
    four = [k for k in range(50) if tab[k][0] == 4]
    five = [k for k in range(50) if tab[k][0] == 5]
    for k in four:
        L.append("theorem T%02d_ok : StSearch 3 %s :=\n  list_of_cov (f := 4) (by decide) (by decide) (%s)\n"
                 % (k, lst(tab[k][1]), cov("T%02d" % k, "tabOK_small _ (by decide)")))
    pat = "|".join(["rfl"] * 50)
    L.append("theorem four_ok : ∀ L ∈ table, L.1 = 4 → StSearch (L.1 - 1) L.2 := by\n  intro L hL h\n"
             "  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hL\n  rcases hL with %s\n" % pat)
    L.append("  all_goals first | (exact absurd h (by decide)) | " + " | ".join("exact T%02d_ok" % k for k in four) + "\n")
    for k in five:
        L.append("theorem T%02d_ok : StSearch 4 %s :=\n  list_of_cov (f := 5) (by decide) (by decide) (%s)\n"
                 % (k, lst(tab[k][1]), cov("T%02d" % k, "tabOK_five four_ok _ (by decide)")))
    L.append("theorem lists_ok : ∀ L ∈ table, StSearch (L.1 - 1) L.2 := by\n  intro L hL\n"
             "  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hL\n  rcases hL with %s\n" % pat)
    L.append("  exacts [" + ", ".join("T%02d_ok" % k for k in range(50)) + "]\n")
    L.append("theorem U_ok : U_stmt := U_of_cov (by decide) (%s)\n" % cov("U", "tabOK_of lists_ok _"))
    L.append("theorem P1_ok : P1_stmt := P1_of_cov (by decide) (%s)\n" % cov("P1", "tabOK_of lists_ok _"))
    L.append("theorem P2a_ok : P2a_stmt := P2a_of_cov (by decide) (%s)\n" % cov("P2a", "tabOK_of lists_ok _"))
    L.append("/-- **`N₆ = 2`**, Rifford's covering problem with six runners. -/\n"
             "theorem riffordN_six : CoveringAtInfinity.riffordN 6 = 2 :=\n"
             "  riffordN_six_of_search (lists_of lists_ok) U_ok P1_ok P2a_ok\n")
    L.append("end RiffordN6.Ck\n\nend\n")
    open(out, "w").write("\n".join(L))

def lst(l):
    return "[" + ", ".join("(%d,%d)" % e for e in l) + "]"

if __name__ == "__main__":
    if sys.argv[1] == "tsv":
        for r in stmts(sys.argv[2]):
            print("\t".join(str(x) for x in r))
    elif sys.argv[1] == "final":
        final(sys.argv[2])
