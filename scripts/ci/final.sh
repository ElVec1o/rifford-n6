#!/bin/bash
# Final job: every part has exactly one ledger line from this run, and the P<g> source and public olean on disk are the
# ones the chunk job hashed; negative controls; compile the assembly modules and Final6; print the axioms.
# usage: final.sh [asm|noasm]   (noasm: local dry run, skip Asm/Final6)
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
MODE=${1:-asm}
cat out/in/ledger-chunk*.tsv > out/ledger-chunks.tsv
python3 -I - "$ROOT" <<'PY'
import hashlib, os, sys
root = sys.argv[1]
def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""): h.update(b)
    return h.hexdigest()
want = set()
for line in open(os.path.join(root, "out/stmts.tsv")):
    s = line.split("\t")[0]
    for l in open(os.path.join(root, "out/plans/%s/plan.txt" % s)):
        if l.startswith("P "): want.add((s, int(l.split()[1])))
got = {}
run = os.environ.get("GITHUB_RUN_ID")
for l in open(os.path.join(root, "out/ledger-chunks.tsv")):
    f = l.rstrip("\n").split("\t"); k = (f[0], int(f[1]))
    assert len(f) == 11, "bad ledger line %r" % l
    assert k not in got, "duplicate ledger line %s" % (k,); got[k] = f
    assert run is None or f[9] == run, "ledger line from another run: %s" % (k,)
    rel = f[2]; assert rel == "LRSpectrumFull/RiffordN6C/E/%s/P%s" % k, rel
    assert sha(os.path.join(root, "lean", rel + ".lean")) == f[3], "source changed after the check: %s" % rel
    assert sha(os.path.join(root, "lean/.lake/build/lib/lean", rel + ".olean")) == f[5], "olean differs from the checked one: %s" % rel
miss = want - set(got); extra = set(got) - want
if os.environ.get("N6_PARTIAL") == "1":      # local dry run on a share: only the ledgered parts must be consistent
    assert not extra, "extra %d" % len(extra)
    print("ledger (partial dry run): %d of %d parts present, all hashes match" % (len(got), len(want)))
else:
    assert not miss and not extra, "missing %d (e.g. %s), extra %d" % (len(miss), sorted(miss)[:3], len(extra))
    print("ledger: all %d parts kernel-checked in this run; sources and oleans match their ledger hashes" % len(want))
PY
scripts/ci/ctl.sh
[ "$MODE" = asm ] || { echo "FINAL DRY RUN PASS (ledger + controls; assembly skipped)"; exit 0; }
bash scripts/ci/lists.sh asm > out/asm.txt
scripts/ci/build.sh out/asm.txt asm
# The axiom file must be a `module`: a non-module importer needs every transitive .olean.private ("missing data file"),
# which the chunk jobs delete by design. In Lean 4.30 each module's olean carries, for every exported declaration, the
# axiom list computed at export time over the FULL private bodies (Lean/Util/CollectAxioms.lean, exportedAxiomsExt), and
# collectAxioms uses those entries for imported constants. So p<g>'s axioms were fixed by the kernel-checked compile in
# its chunk job, inside the public olean whose sha256 is ledgered and re-checked above; a sorry or extra axiom in any
# private body propagates to riffordN_six (control tested locally: private sorry -> [sorryAx] with .olean.private gone).
{ echo "module"; echo "import LRSpectrumFull.RiffordN6C.E.Final6"; echo "#print axioms RiffordN6.Ck.riffordN_six"; } > out/Axioms.lean
cd lean
LEAN_PATH="$PWD/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)" "$(lake env which lean)" ../out/Axioms.lean | tee ../out/axioms.txt
grep -q "'RiffordN6.Ck.riffordN_six' depends on axioms: \[propext, Classical.choice, Quot.sound\]" ../out/axioms.txt
! grep -qi "sorry" ../out/axioms.txt
echo "FINAL PASS: riffordN 6 = 2, standard axioms only"
