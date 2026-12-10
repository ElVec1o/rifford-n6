# Plan for the Zenodo data bundle (not built; nothing copied)

The certificate streams are too large for the git repository (about 390 MB of final pieces). Plan: one Zenodo data
record linked to the repository release, one `tar.zst` per statement plus the lists, each with a SHA-256 in the record
description and in `data/STREAMS.sha256` of the repository (to be generated when the bundle is built).

Source directory: `programme/private/INVENTION_2026_12/LP_CHAINS/n6_exact/cert/` (sizes in bytes, measured 2026-12-11).

| Archive | contents | size |
|---|---|---|
| `n6_U.tar.zst`   | `real9_U/hdr.txt` (2,233), `seed.bin` (270,961), `done.log` (5,130), `pieces/*.bin` (58 files, 102,547,595) | ~103 MB raw |
| `n6_P1.tar.zst`  | `real9_P1/hdr.txt` (2,559), `seed.bin` (275,855), `done.log` (5,098), `pieces/*.bin` (54 files, 136,546,473) | ~137 MB raw |
| `n6_P2a.tar.zst` | `real9_P2a/hdr.txt` (2,640), `seed.bin` (273,831), `done.log` (5,432), `pieces/*.bin` (58 files, 148,738,493) | ~149 MB raw |
| `n6_lists.tar.zst` | `lists9/` (42 list certificate dirs, 1.1 MB) and `L1a..L2_3/` + `.verdict` (8 base lists) | ~1.5 MB raw |

Exclude: `items/` (pending-cell resume data, ~230 KB each, not read by the checker), `STOP`, `queue.log`,
`done.log.orig`, `seed.done`. Also excluded: the pre-repair pieces `pieces/*.bin.orig`; they are
not needed to reproduce the verdicts (user decision 2026-12-11: no pre-repair copies in the bundle).

Verification recipe for the bundle: unpack, build `rust/checker`, run
`target/release/n6check2 <dir> table=data/certified2.tab thr=8 refute=1` (the binary called `n6check6` elsewhere) and compare the `VERDICT PASS ... hash=` line with
`CERTIFICATES.md`. Wall time of the original checker runs (8 threads, shared machine): U about 37 min, P1 about 60 min,
P2a about 73 min.

Status: bundle upload pending. Per-file SHA-256 of the streams: `data/STREAMS.sha256`.
