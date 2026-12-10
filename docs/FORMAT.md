# FORMAT.md -- certificate format and facet definitions (both n6c and n6check are written against THIS file)

Level delta = 1/8 everywhere. All forms are integer vectors at scale 8 (the integer is 8 x the true coefficient).
A form F = [c0, c1..cnv] means the affine function c0 + sum c_v x_v; a fact "F >= 0 on a cell" is about that function.

## 1. Variables

Runners 1..n: runner 1 is the base (speed 1); runner i >= 2 has speed w_i (>= 1), rho_i = 1/w_i.
* phase mode: nv = 2(n-1); variable index (rho_i) = i-2, (y_i) = (n-1) + (i-2), i = 2..n.  y_i = X_i rho_i.
* unit mode (zero phase): nv = n-1; variable (rho_i) = i-2; there are no y variables, and "j y_i" terms are absent.
Time-window list: `win j A8 B8` = window of dilation j with ends A = A8/8, B = B8/8 (j = 0 in unit mode).

## 2. Witness record (after tag ENTER)

kind byte 0 (Lemma P) or 2 (Lemma ICW).

### kind 0 (Lemma P)
fields (varints; u = unsigned LEB128, i = zigzag LEB128): `bid`(u) `mask`(u) `w`(u) then, for every tracked runner i ascending, `m_i`(i).
* tracked set T = { i : bit (i-2) of mask }; it must be {2..k+1} with k = popcount(mask) (the k slowest runners), 0 <= k <= n-1.
* skipped set G = {2..n} \ T, ascending g_0 < g_1 < ...
* jump J (affine form) and validity rows VAL (ordered list):
  - bid > 0 (Lemma M): digits n_q = (bid >> 2q) & 3 must be in {1,2,3} for q < |G| and bid >> 2|G| = 0.
    J = sum_q n_q (2/8) rho_{g_q};  VAL_q = n_q rho_{g_q} - J   (q = 0..|G|-1 in this order).
  - bid = 0 (nested cascade): L := 0; for q = |G|-1 down to 0: if q+1 < |G| then append VAL: (6/8) rho_{g_q} - L;  then L := 2 L + (2/8) rho_{g_q}.  J := L.
    (G empty: J = 0, VAL empty.)
* lows = [A (constant form)] ++ [ (m_i + 1/8) rho_i - j y_i : i in T ascending ],  ups = [B] ++ [ (m_i + 7/8) rho_i - j y_i ],  where (j, A, B) = window w.
* FACETS (canonical order): VAL in order; then for ia in 0..len(lows), for ib in 0..len(ups): skip when ia == ib and J is the zero form; otherwise  ups[ib] - lows[ia] - J.
* Lemma P: if every facet is >= 0 at a point (rho, y) with all rho_i > 0 for i in T, then there is a time s in [A, B] with || j X_i + s w_i || >= 1/8 for all runners i = 2..n.
  (unit mode: j = 0, no y: the same with X_i = 0 and "|| s z_i || >= 1/8".)  Lemma M (n_q) and the cascade are the jump forms of FABLE_N6D/FABLE_SHRINK.
* A facet whose linear part is zero is "constant": it must have c0 >= 0 (else the witness is invalid); it counts in the index numbering but needs no proof.

### kind 2 (Lemma ICW)
fields: `lid`(u) `mask`(u) `pw`(u) then for every entry e of list lid in order, for t = 0..k-1: `m_{e,t+2}`(i).
* the list lid = (f, entries (j_e, kappa_e)) comes from the header menu; it must be in the checker's certified-list table with the same size f and entries.
* k = n-1-f; mask must equal 2^k - 1; T = {2..k+1} (tracked), c = k+2 (cluster base), F = {c..n} (|F| = f).
* entry e uses window index (pw >> 6e) & 63; in phase mode that window must have dilation j_e (in unit mode: any window).
* for entry e with window (j, A, B): (j = j_e in phase mode)
    lo_{e,0} = A - (kappa_e + 1/8) rho_c;           up_{e,0} = B - (kappa_e + 7/8) rho_c
    lo_{e,i} = (m_{e,i} + 1/8) rho_i - j_e y_i - (kappa_e + 1/8) rho_c;   up_{e,i} = (m_{e,i} + 7/8) rho_i - j_e y_i - (kappa_e + 7/8) rho_c   (i in T ascending)
  LO = list over e (list order) over b in [0] ++ T of (j_e, lo_{e,b});  UP likewise.
* FACETS (canonical order): for (ju, up) in UP, for (jl, lo) in LO:  jl*up - ju*lo - ju*jl*rho_c   (all products exact integers).
* Lemma ICW (FABLE_N6F 1.1): if every facet is >= 0 at a point with rho_c > 0 then the conclusion of the statement holds there.

## 3. Stream grammar (byte tags)

    node  := ENTER(1) witness  { CHILD(2) idx node | DEAD(5) idx }*  CLOSE(3) flag [ node if flag == 2 ]
           | ITEM(4) id(8 bytes LE)           -- the node is the content of pieces/<id as 16 hex>.bin
           | UNRES(6) kind  |  BAD(7) nv*8 bytes    -- incomplete (a verdict "rejected: incomplete")
idx = one byte = position in the canonical FACETS list.  Let C be the cell of the node; g_1.. be the facets named by the CHILD/DEAD records in order.
* CHILD idx : the child cell is C ∩ {g_1..g_{q-1} >= 0} ∩ {g_q <= 0}; its node follows. After it the cut g_q >= 0 is added.
* DEAD idx  : obligation  g_q >= 0 on C ∩ {g_1..g_{q-1} >= 0}  (the child would have empty interior); then the cut g_q >= 0 is added.
* CLOSE 0   : the node is a leaf of the witness: obligation: every non-constant facet that is not one of the g_q is >= 0 on C ∩ {g_1..g_r >= 0}.
* CLOSE 1   : the inner cell C ∩ {g_1..g_r >= 0} has empty interior: obligation  -g_r >= 0 on C ∩ {g_1..g_{r-1} >= 0}  (r >= 1).
* CLOSE 2   : pure split: no facet obligation; one more node follows for the cell C ∩ {g_1..g_r >= 0}.
A cell is a conjunction of integer forms >= 0 (root rows of the header + cuts); a form g <= 0 is the form -g >= 0.
Soundness: the cells of CHILD records, together with the inner cell, cover C; the closed cells of leaves lie in witness polytopes; cells with empty interior
(DEAD / CLOSE 1) are null sets, so by closedness every point of the root is covered (the argument of FABLE_N6D section 1).

## 4. Files of a statement directory
hdr.txt (statement, windows, root rows, menu), seed.bin (seed tree, contains ITEM nodes), pieces/<id16>.bin, done.log (one line per closed item:
id status nodes leaves lps ncert nround nfail unproved bad unres bytes dmax hash secs nsub), items/<id>.item (pending cells; resume), queue.log, bad.txt.
Piece hash = FNV-1a 64 of the piece bytes (hash field in done.log).

## 5. hdr.txt
    N6CERT 1 / args ... / id NAME / mode phase|unit / n N / nv NV / scale 8 / win j A8 B8 (xW) / root c0..cnv (xR, each an integer form at scale 8) /
    list lid f j:kappa ... (menu) / icl mask

## Amendments 2026-12-10
- Record 8 (SHIFTED CHILD) idx, inside a node: child cell = cell + row (2^-19 - f_idx) >= 0, followed by its subtree; afterwards the continuation gets row f_idx - 2^-19 >= 0 and idx counts as peeled. At scale 8 (facet integers F): child row = -65536 F + e0, continuation 65536 F - e0 (e0 = unit constant).
- CLOSE 1 proves the negation of the LAST pushed continuation row (shifted or not) on the cell without it.
- Any fact may also be proved by an exact emptiness certificate of the cell (integer mu >= 0 with sum mu_i row_i <= -d < 0 on the box).
- Engine-internal row scale is 8*2^16 (headers stay at scale 8). Queue paths: cut c >= 256 = shifted cut of facet c-256; fin >= 1000 = shifted child of facet fin-1000.
- Record 11 (SHIFTED CHILD, replaces 8): `11 idx e(u, LEB128)`. h = 65536 F_idx - e at scale 8; child row = -h, continuation row = h (record 8 reads as e = 1). Queue path: cut c >= 256 is followed by e(u); fin >= 1000 is followed by e(u).
- The unres column of done.log ($11) counts UNRES records plus engine anomalies; the checker decides only from the stream (UNRES = incomplete). resfix (n6r8) reports the exact count of UNRES records it writes (`unres=`).

## Amendment 2026-12-10 (b): witness kind 3 (Lemma CW, integer form of the cluster witness; FABLE_SHRINK 2.1, 2.2)
fields: `lid`(u) `mask`(u) `pw`(u) `N`(i) then for every entry e of list lid in order, for t = 0..k-1: `m_{e,t+2}`(i).
* lid, f, k = n-1-f, mask = 2^k - 1, T = {2..k+1}, c = k+2, window index of entry e = (pw >> 6e) & 63 (phase mode: dilation j_e), all as kind 2;
  the list must be in the certified table; pw has no bits above entry count * 6. N is any integer (no rule).
* M_e = j_e N + kappa_e.  lo_e = (M_e + 1/8) rho_c - j_e y_c,  hi_e = (M_e + 7/8) rho_c - j_e y_c  (y absent in unit mode);
  L_{e,i} = (m_{e,i} + 1/8) rho_i - j_e y_i,  U_{e,i} = (m_{e,i} + 7/8) rho_i - j_e y_i.
* FACETS (canonical order, scale 8): for e in list order: lo_e - A_e ; B_e - hi_e ; then for i in T ascending: lo_e - L_{e,i} ; U_{e,i} - hi_e.
* Lemma CW: if every facet is >= 0 at a point with rho_c > 0 then the conclusion of the statement holds there.
- Generic list statement id `LS_<f>_<j>:<k>_..._<j>:<k>`: St(f; l) in the phase frame, windows [k+1/8, k+7/8] of dilation j, base root, no extra rows
  (used to certify the menu-2 lists; table line `L f j:k ... hash`).
