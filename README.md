# N_6 = 2 in Rifford's covering problem: fully verified in Lean 4, end to end

Version 1.1.0 (2026-12-12). Earlier: 1.0.1 (2026-12-11, DOI 10.5281/zenodo.25073908, metadata-only re-release of 1.0.0, then Lean-pending). Author: Vico Bonfioli. Licence: CC-BY-4.0. Not peer reviewed.
Repository: https://github.com/ElVec1o/rifford-n6. All versions: 10.5281/zenodo.25073907 (the DOI of this version is minted by Zenodo on release). The certificate streams are the pre-release asset `streams-v1` of this repository (hash-pinned in `data/STREAMS.sha256`).

## Status (read this first)

**`N_6 = 2` is verified in Lean 4 end to end, including the certificate data, and was rebuilt from scratch on public CI.**
GitHub Actions run [48797468137](https://github.com/ElVec1o/rifford-n6/actions/runs/48797468137) (workflow `n6-kernel-check`, commit `6af2394`, 2026-12-11/12, 122 jobs, all successful) kernel-checked all 4,542 certificate parts and the 50 lists and assembled the theorem. Final job output (verbatim; full lines in `build-record/ci_run_48797468137_final.txt`):

    ledger: all 4542 parts kernel-checked in this run; sources and oleans match their ledger hashes
    CONTROLS PASS: 12 corrupted slices rejected by the kernel, 3 untouched slices accepted
    BUILD PASS asm
    'RiffordN6.Ck.riffordN_six' depends on axioms: [propext, Classical.choice, Quot.sound]
    FINAL PASS: riffordN 6 = 2, standard axioms only

| Component | Status |
|---|---|
| Reduction of `riffordN 6 = 2` to four search statements (lists, U, P1, P2a) | Lean-verified: `RiffordN6.riffordN_six_of_search` |
| Lean checker for the certificate data (packed forms, box rule, leaf kinds, soundness `SoundA`-`SoundF`) | Lean-verified: `RiffordN6.Ck.*`; the checker is a Lean program run by the kernel (`decide`-style), proved sound |
| The data itself (U, P1, P2a, 50 lists; 316M facts; about 140-150 core-hours) | **Kernel-checked from scratch on GitHub Actions** (base job, 120 chunk jobs, final job) |
| Final theorem `RiffordN6.Ck.riffordN_six : riffordN 6 = 2` | standard axioms only; no `sorry`, no `native_decide` |
| Independent exact Rust checker (`n6check2`) | still PASS for all streams (second, independent check; see `CERTIFICATES.md`) |

Scope of the claim: the Lean statement is `CoveringAtInfinity.riffordN 6 = 2` as defined in our covering-at-infinity release; that this statement is the intended mathematical problem is a reading of the definitions, not something Lean checks. The axiom print is taken from the module-form `#print axioms`: the final job's public oleans carry the axiom lists computed when each part was compiled, and those oleans are hash-ledgered. The 12 corrupted-slice controls (multiplier, row index, leaf row, domain, local/global indices, fact tag, split, out-of-range and backward references) are all rejected by the kernel.

## Statement

L. Rifford (*On the time for a runner to get lonely*, arXiv:2111.13688) defines, for `δ ∈ (0, 1/2)`,
`K(δ) = ⋃_{k ∈ ℕ} (k + [δ, 1 - δ])` and `K_{⟦0,N-1⟧}(δ)` the union over `k < N`, and `N_d` as the least `N ≥ 1`
such that every `z ∈ [1, ∞)^d` admits a time `t ∈ K_{⟦0,N-1⟧}(δ_d)` with `t z_i ∈ K(δ_d)` for all `i`, where
`δ_d = 1/(d + 2)` (and `N_d = ∞` if no `N` works). In Lean this is `CoveringAtInfinity.riffordN`
(`CoveringAtInfinity.lean`, from our covering-at-infinity release, DOI 10.5281/zenodo.24953580).

Result:

    N_6 = 2,   i.e. with δ_6 = 1/8 every z ∈ [1,∞)^6 is covered within the first two rounds, and one round is not enough.

The lower bound `2 ≤ N_d` is `two_le_riffordN` (`CoveringEffective.lean`). The case `N_5 = 2` is our earlier release
(github.com/ElVec1o/rifford-n5-lean, DOI 10.5281/zenodo.25022471), fully Lean-verified including its certificates.

## Proof structure

Level `1/8` throughout. Speeds are sorted, `1 ≤ z_1 ≤ ... ≤ z_6` (no loss, `covered_perm`).

1. **Search statement U** (unit frame, `U_stmt`): every sorted `z` with `z_1 ∈ [1, 47/7]` is covered in two rounds
   (some `s ∈ [k + 1/8, k + 7/8]`, `k ∈ {0,1}`, with `‖s z_i‖ ≥ 1/8` for all `i`).
2. **Lemma U** (`lemma_U`): `z_1 ≥ 47/7` and `z_2 ≥ (89/9) z_1` gives coverage in two rounds, using the list
   statement `St(5; {2,3,4,5} × {0})` (list L2.3).
3. **Search statements P1, P2a** (phase frame, `PhaseStmt W`): for sorted speeds `1 ≤ w_1 ≤ ... ≤ w_5` with
   `w_1 ≤ 89/9` and all phases `X_i ∈ [0,1]` there is an entry `(j, κ) ∈ W` and `τ ∈ [κ + 1/8, κ + 7/8]` with
   `‖j X_i + τ w_i‖ ≥ 1/8` for all `i`; `P1` uses the 12-entry list `W_3`, `P2a` the 17-entry list `W_2` (both in
   `Main.lean`).
4. **Lemma W′** (`lemma_W'`, integer origin `p`) links P1/P2a to `z` when `z_1 ≥ 1` and `z_2 ≤ (89/9) z_1`
   (speeds relative to `z_1`): if every entry `(j, κ)` of `W` has its window `j p + κ + [1/8, 7/8]` inside the
   rescaled round `k + [1/8, 7/8]` (times `z_1`) for some `k < 2`, then `z` is covered in two rounds.
5. **Coverage arithmetic** (`Main.lean`): `W_3` with `p = 1` covers `z_1 ∈ [47/7, 9]`; `W_2` with `p = 2` covers
   `z_1 ∈ [9, 79/7]` (rounds 0 and 1); `W_3` with `p ≥ 2` covers `z_1 ∈ [(40p - 1)/7, 8p + 1]`, which tile `[79/7, ∞)`.
   Every time used lies in the first two rounds.
6. **Lemmas CW and ICW** (`Cluster.lean`, kinds 3 and 2 of the certificate format): cluster witnesses that use a
   certified list statement `St(f; l)` for the fastest runners. **Lemma P** (`Rules.lean`, kind 0) with the jump
   forms of **Lemma M** and the nested cascade: the witness polytopes at the tree leaves.
7. **The 50 lists** (`data/certified2.tab`, `listTable` in `Main.lean`, `Lists_stmt`): list statements used as menus
   by the cluster witnesses; L2.3 also feeds Lemma U.

The Lean assembly: `riffordN_six_of (hL : St 4 L23) (hU : U_stmt) (hP1 : P1_stmt) (hP2 : P2a_stmt) : riffordN 6 = 2`
and `riffordN_six_of_search (hLs : Lists_stmt) (hU) (hP1) (hP2) : riffordN 6 = 2` (`Final.lean`), where
`st_of_search` reduces a list statement to the sorted, phase-in-`[0,1]` form that the certificates check.

## Certificates

A certificate is a tree over a polytope subdivision of the parameter space (variables `ρ_i = 1/w_i`, `y_i = X_i ρ_i`),
scaled integer forms at scale 8; format in `docs/FORMAT.md`. Every leaf names a witness (Lemma P / ICW / CW) whose
facets must be `≥ 0` on the cell; each such fact is proved in exact arithmetic by the checker (rounding to an integer
Farkas certificate, small denominator, exact basis solve, exact LP), and empty cells need an exact emptiness
certificate. Counts:

| Statement | nodes | facts | checker verdict hash |
|---|---|---|---|
| U   | 6,964,182  | 233,719,218 | caea18d221673f79 |
| P1  | 10,248,169 | 248,891,925 | fec8502f87e76d03 |
| P2a | 11,165,370 | 271,087,725 | 99827bca47b216a4 |

`failures=0` in all three. Full statistics, repair records, binary hashes and one known wart of the list table:
`CERTIFICATES.md`.

The engine (`n6c9`, search in f64, proofs exact) and the checker (`n6check6`) share no code; the checker was written
from `docs/FORMAT.md` only and recomputes every facet, every fact and every file hash itself. Controls run during
development: corrupted certificates (20+ kinds) rejected, 4,139 mutated certificates on one list with 0
disagreements between two exact methods, false statements end in bad cells. The Rust checker is not formally verified.

## Contents

| Path | |
|---|---|
| `lean/LRSpectrumFull/RiffordN6/` | `Cluster.lean`, `Main.lean`, `Final.lean`, `Rules.lean`; build note `lean/BUILD.md` |
| `rust/engine/` | engine and exact repair (`n6c9`, `n6r9`), Cargo project |
| `rust/checker/` | independent checker `n6check6`, Cargo project |
| `scripts/` | statement definitions (`stmts.sh`), list menu (`IL2.txt`, `CCL2.txt`), pipelines `lists9.sh`, `res9.sh`, `runall9.sh`, `pipe9.sh` (absolute paths of the development machine, to be edited) |
| `data/certified2.tab` | the 50 certified lists with hashes |
| `data/headers/` | `hdr_*.txt` (statement headers) and `done_*.log` (item ledgers) of U, P1, P2a |
| `docs/FORMAT.md` | certificate format, facet definitions |
| `build-record/` | checker outputs, driver logs, Lean axiom output |
| `CERTIFICATES.md`, `ZENODO_BUNDLE_PLAN.md` | verdicts and hashes; plan for the stream bundle |

The certificate streams themselves (about 390 MB, final repaired versions only) will be in a separate Zenodo data
bundle (pending); their per-file SHA-256 sums are in `data/STREAMS.sha256`.

## How to reproduce

Checker (recommended; needs only the data bundle):

    cd rust/checker && cargo build --release
    ./target/release/n6check2 <bundle>/real9_U   table=../../data/certified2.tab thr=8 refute=1
    ./target/release/n6check2 <bundle>/real9_P1  table=../../data/certified2.tab thr=8 refute=1
    ./target/release/n6check2 <bundle>/real9_P2a table=../../data/certified2.tab thr=8 refute=1

The Cargo package `n6check2` builds the binary `target/release/n6check2`; this is the binary referred to as `n6check6`
throughout `CERTIFICATES.md` and `build-record/` (it was installed under that name). Expect the three `VERDICT PASS` lines
of `CERTIFICATES.md`. Original wall times on a shared 10-core machine: 37, 60 and 73 minutes.

Search (optional): `cd rust/engine && cargo build --release` (package `n6c7`), then the statement arguments of
`scripts/stmts.sh` and the pipeline `scripts/pipe9.sh`. The search is multithreaded and the item split depends on
timing, so a rerun gives a different but equally checkable stream; see the provenance note in `CERTIFICATES.md`.

Lean: `lean/BUILD.md`. Public from-scratch kernel rebuild: workflow `.github/workflows/n6-kernel-check.yml` (mode `full`).

## What is NOT claimed

- Not a formally verified bridge between the Lean definition of `riffordN` and the original paper formulation beyond the definitions in our covering-at-infinity release.
- No claim beyond `N_6 = 2` (no `N_7`, no lonely-runner statement for seven runners in general).
- No priority claim was checked exhaustively; whether `N_6` was determined elsewhere was not exhaustively searched.
- No human referee has read the proofs or code.

## Prior art and related work

- L. Rifford, arXiv:2111.13688: the covering problem and the numbers `N_d`; the question is his.
- Our covering-at-infinity release (DOI 10.5281/zenodo.24953580): `riffordN`, the reduction, `2 ≤ N_d`.
- Our `N_5 = 2` release (DOI 10.5281/zenodo.25022471): Lemma M and the cascade jump (`RiffordN5.Multi`), the base
  lemmas imported here, the certificate scheme this work extends.

## AI disclosure

Claude models (Anthropic) were used for the search design, the Rust engine and checker, the computations, the Lean
proofs and this text; the questions and research directions came from the author. The author, Vico Bonfioli,
is responsible for the content and for the decision to publish.

## Licence

CC-BY-4.0, see `LICENSE.md`.

## Citation and licence

CC-BY-4.0, author Vico Bonfioli. Any reuse of this repository or of part of it, including the Lean code and
adaptations or ports of it, requires attribution in the form given in [`NOTICE.md`](NOTICE.md):

> Vico Bonfioli, *N_6 = 2 in Rifford's covering problem: reduction in Lean 4, certificates checked in exact arithmetic*, Zenodo, https://doi.org/10.5281/zenodo.25073907. Source: https://github.com/ElVec1o/rifford-n6.

Anyone who uses or reproves a result stated here is asked to cite it in the same form.
