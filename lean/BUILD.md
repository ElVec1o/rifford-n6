# Building the Lean layer

Toolchain `leanprover/lean4:v4.30.0` (`lean-toolchain`), Mathlib rev `c5ea00351c28e24afc9f0f84379aa41082b1188f`
(`lake-manifest.json`, tag v4.30.0). Library name `LRSpectrumFull`.

The four files `LRSpectrumFull/RiffordN6/{Cluster,Main,Final,Rules}.lean` import modules that are NOT in this
directory; they are in the N_5 release (github.com/ElVec1o/rifford-n5-lean, DOI 10.5281/zenodo.25022471):
`LRSpectrumFull.CoveringAtInfinity`, `LRSpectrumFull.CoveringEffective`, `LRSpectrumFull.RiffordN5.Rules`,
`LRSpectrumFull.RiffordN5.Multi`. Place them under `LRSpectrumFull/` beside `RiffordN6/`.

Import graph: Cluster, Rules <- RiffordN5.Multi <- RiffordN5.Rules <- CoveringAtInfinity; Main <- Cluster;
Final <- Main, CoveringEffective. `Rules.lean` (Lemma P, jump forms) is not imported by `Final`; it is the lemma layer
for the certificate side (later version).

Build named modules one at a time, in order (never a bare `lake build`; one `lean` worker can take several GB):

    lake exe cache get
    lake build LRSpectrumFull.RiffordN6.Cluster
    lake build LRSpectrumFull.RiffordN6.Main
    lake build LRSpectrumFull.RiffordN6.Final
    lake build LRSpectrumFull.RiffordN6.Rules

Each file ends with `#print axioms` lines; the expected output (recorded 2026-12-11 in the development tree,
`../build-record/lean_axioms.txt`) is `[propext, Classical.choice, Quot.sound]` for every theorem listed.
No `sorry`, no `native_decide`. This build has NOT yet been repeated in a clean CI environment.
