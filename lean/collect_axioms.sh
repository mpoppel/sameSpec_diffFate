#!/usr/bin/env bash
# Re-elaborates every module of the project and collects the output of all `#print axioms` lines.
# Usage (from the project folder, after `lake build`):  bash collect_axioms.sh > axioms_output.txt
set -u
mods=$(python3 -c "
import tomllib
libs = tomllib.load(open('lakefile.toml', 'rb'))['lean_lib']
print(' '.join(m for l in libs for m in l.get('roots', l.get('globs', []))))")
for f in $mods Axioms AxiomsRigid AxiomsExtra; do
  echo "== $f.lean"
  lake env lean "$f.lean" 2>&1 | grep -E "depends on axioms|does not depend on any axioms|sorryAx|error"
done
