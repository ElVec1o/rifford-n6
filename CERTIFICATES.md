# Certificates: verdicts, hashes, counts

All three search statements were checked by `n6check6` (source `rust/checker/`, written from `docs/FORMAT.md` only,
no shared code with the engine), 8 threads, `refute=1`, against the list table `data/certified2.tab`.
Verbatim checker output: `build-record/check_U.txt`, `check_P1.txt`, `check_P2a.txt`; driver logs
`build-record/res9.out` (U) and `build-record/pipe9.out` (P1, P2a). Run dates 2026-12-10/11 (local time).

## Verdict lines (verbatim, local path shortened to `.../cert/`)

    VERDICT PASS .../cert/real9_U id=U hash=caea18d221673f79
    VERDICT PASS .../cert/real9_P1 id=P1 hash=fec8502f87e76d03
    VERDICT PASS .../cert/real9_P2a id=P2a hash=99827bca47b216a4

The hash is the checker's statement hash: FNV-1a 64 chained over the `done.log` entries sorted by item id
(item id, piece hash). Each piece hash is FNV-1a 64 of the piece file bytes, and the checker recomputes it and the
size of every piece before use. The checker also requires that the set of items referenced in the tree equals the set of
items closed in `done.log` (full mode).

## Checker statistics

| Statement | nodes | leaves | items | facts | by rounding | small denominator | exact basis | exact LP | empty cells | shifted cuts | max den | failures |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| U   | 6,964,182  | 6,964,117  | 58 | 233,719,218 | 233,645,967 | 72,767  | 177   | 307 | 0 | 2 | 4888 | 0 |
| P1  | 10,248,169 | 10,248,113 | 54 | 248,891,925 | 248,533,212 | 354,918 | 3,324 | 466 | 5 | 5 | 5040 | 0 |
| P2a | 11,165,370 | 11,165,309 | 58 | 271,087,725 | 270,706,816 | 376,829 | 3,583 | 497 | 0 | 6 | 5040 | 0 |

All three: `dead=0`, `close_empty=0`; close_split 65 / 56 / 61. Each line ends `statement ... matches the
checker's table (windows, root rows)`: the checker compares the header with its own built-in statement definition.

## Repaired items (engine residuals, before the checker run)

The engine `n6c9` left a few items with unresolved records; these were rebuilt exactly by `n6r9 resfix` (same source
tree, exact-node mode), originals kept on the development machine only (not released). Every repair line reports `badpts=0 unres=0`.

| Statement | items repaired | ids |
|---|---|---|
| U   | 4 | fb02b5bc048356e6, 2ffc5261f4662a36, 810abac1d6b45b86, 1d247a9255d0b1b2 (`build-record/res9.out`) |
| P1  | 3 | cc1e07e63a43af95, a0a07f20a8dc765a, 5d966f7e7219056d |
| P2a | 3 | edb796f76d8e1556, cc1e07e63a43af95, d273e18f95572b59 |

The checker verdict is on the repaired streams. The repair is not part of the trust base: the checker reads only the
final stream.

## The 50 lists (`data/certified2.tab`)

Each line `L f j:kappa ... hash` is a list statement St(f; l) (f runners including the base runner, entries
(dilation j, window [kappa + 1/8, kappa + 7/8])). A line enters the table only on a `VERDICT PASS` of `n6check6` on its
own certificate (`scripts/lists9.sh`; log `build-record/lists9.out`, 42 new lines, all PASS) or of the earlier
checker run on the 8 base lists (`certified.tab`, verdicts L1a..L2_3). Total 50 lines.

Known wart: the line `L 4 1:0 2:0 3:0` carries the hash e943ed8d6d8d8478 of the line `L 4 1:0 2:0` (the same
certificate, inherited in `certified.tab`). This is sound because a list containing a certified list satisfies the
statement trivially, but the table does not say so explicitly. `L 5 2:0 3:0 4:0 5:0` (hash 1508d49ff259bb09) is
the list L2.3 used by Lemma U.

## Binaries used

| Binary | role | SHA-256 |
|---|---|---|
| `n6c9` | engine (search, certificate stream) | 14a5df92c4a5c321407259d5d5a21dc34d5c8595cf22fa1dad78200dbb5f80b8 |
| `n6r9` | exact repair (`resfix=`) | b13e512bfd3b9ecd8339c3c4e4c4f6b40b151540a14614040d6764cfcb447417 |
| `n6check6` | independent checker | f78eb16e90e6acfb749fdcf53ab4d28cfcb0927ae4c58449a9081365e1ea9968 |

Provenance note: `rust/engine/src/main.rs` is the source state of the `n6r9` build (2026-12-11 00:04). `n6c9` was built
from the same file on 2026-12-10 21:02, before the `resfix` additions; that earlier state was not saved separately.
A rebuild therefore reproduces `n6r9`, not byte-identical `n6c9`. This does not affect the verdicts, which depend only
on the checker and the streams; it affects the reproducibility of the search itself.
`rust/checker/src/` is the source of `n6check6` (last modified 2026-12-10 21:03, binary built 21:03).
