#!/bin/bash
# Lokal CI för post 38 på hela lokus (X.C38pqK). Kräver Lean 4.37.0-rc1 och byggd Mathlib.
# Kärnkontrollerna ligger i 273 moduler LeanResidy/X/C38/*.lean; de byggs EN I TAGET (adjunktmodulerna tar
# ~12 GB var), därefter sammanställningen Case38pqK och Sanity38pqK.
set -e
cd "$(dirname "$0")/.."
FILES="LeanResidy/X/Data38pqK.lean LeanResidy/X/Case38pqK.lean LeanResidy/X/Sanity38pqK.lean LeanResidy/X/SanityD38pqK.lean LeanResidy/X/C38/*.lean"
if grep -nwE "sorry|native_decide|admit" $FILES; then echo "FEL: sorry/native_decide/admit"; exit 1; fi
for m in $(cat LeanResidy/X/C38/queue_adj.txt LeanResidy/X/C38/queue_rest.txt); do lake build $m --log-level=error; done
# En i taget: parallellt bygge av de tre tog slut på minnet i GitHubs CI (runner shutdown).
# Större stack: Sanity38pqK gav "Stack overflow detected" i GitHubs CI med standardgränsen 8 MB.
# (glibc ger även Leans arbetstrådar denna storlek.)
ulimit -s 1048576
for m in LeanResidy.X.Case38pqK LeanResidy.X.Sanity38pqK LeanResidy.X.SanityD38pqK; do lake build $m --log-level=error; done
lake env lean AxiomsNya38.lean > axioms_nya38.log
tot=$(grep -c '^#print' AxiomsNya38.lean)
okc=$(grep -cE "depends on axioms: \[propext, Classical.choice, Quot.sound\]|does not depend on any axioms" axioms_nya38.log)
echo "axiom: $okc av $tot satser bara standardaxiom"
[ "$okc" = "$tot" ] || { echo "FEL: icke-standardaxiom"; cat axioms_nya38.log; exit 1; }
python3 scripts/check_statements_new.py
python3 scripts/check_data_38pqK.py
echo "CI_38 OK"
