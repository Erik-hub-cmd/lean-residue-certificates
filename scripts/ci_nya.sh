#!/bin/bash
# Lokal CI för de nya k-uniforma fallen (samma steg som CI:n i lean-residue-certificates):
# bygg varje modul för sig (minnet), sorry/native_decide-sökning, axiomkontroll, STATEMENTS_nya ordagrant,
# datakontroller mot artikeln. Kräver Lean 4.37.0-rc1 i PATH och byggd Mathlib (lake build LeanResidy.Points).
set -e
cd "$(dirname "$0")/.."
L="k17b k17c u38 g17_0 g17_1 g17_2 g17_3 g17_4 g17_5 g17_6 g17_7 g17_8 g17_11 g17_12 g17_13"
FILES="$(for n in $L; do echo LeanResidy/Data$n.lean LeanResidy/Case$n.lean LeanResidy/Sanity$n.lean; done) LeanResidy/X/Data17pqK.lean LeanResidy/X/Case17pqK.lean LeanResidy/X/Sanity17pqK.lean LeanResidy/X/SanityD17pqK.lean"
if grep -nwE "sorry|native_decide|admit" $FILES; then echo "FEL: sorry/native_decide/admit"; exit 1; fi
for n in $L; do lake build LeanResidy.Case$n LeanResidy.Sanity$n --log-level=error; done
lake build LeanResidy.X.Case17pqK LeanResidy.X.Sanity17pqK LeanResidy.X.SanityD17pqK --log-level=error
lake env lean AxiomsNya.lean > axioms_nya.log
lake env lean AxiomsNyaK.lean > axioms_nyaK.log
tot=$(( $(grep -c '^#print' AxiomsNya.lean) + $(grep -c '^#print' AxiomsNyaK.lean) ))
okc=$(cat axioms_nya.log axioms_nyaK.log | grep -cE "depends on axioms: \[propext, Classical.choice, Quot.sound\]|does not depend on any axioms")
echo "axiom: $okc av $tot satser bara standardaxiom"
[ "$okc" = "$tot" ] || { echo "FEL: icke-standardaxiom"; cat axioms_nya.log axioms_nyaK.log | grep -vE "propext, Classical.choice, Quot.sound|does not depend"; exit 1; }
python3 scripts/check_statements_new.py
python3 scripts/check_data_nya.py
python3 scripts/check_data_17pqK.py
echo "CI_NYA OK"
