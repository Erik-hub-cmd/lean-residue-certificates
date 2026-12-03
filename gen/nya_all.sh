#!/bin/bash
# Genererar Case/Sanity-filer för de nya k-uniforma fallen (post 17 och post 38)
export PATH=/root/lean-4.37.0-rc1-linux/bin:$PATH
cd /root/lr
for N in "$@"; do
  d=$(bash gen/degeval.sh $N 2>&1 | tail -n 1)
  echo "$N dmax=$d"
  case $N in
    u38) T="den fyruniforma [3².6²; 3.6.3.6; 6³] (post 38), vikter (8,2,2,1,12)";;
    k17b) T="den treuniforma [3².6²; 3.6.3.6; 6³] (post 17), vikter (2,1,12,2)";;
    k17c) T="den treuniforma [3².6²; 3.6.3.6; 6³] (post 17), vikter (3,1,9,8)";;
    *) T="den treuniforma [3².6²; 3.6.3.6; 6³] (post 17), lokuspunkten $N";;
  esac
  python3 gen/make_case.py $N "$T" $d
  sed "s/Case488/Case$N/; s/fallet 488/fallet $N/; s/namespace C488/namespace C$N/; s/end C488/end C$N/" LeanResidy/Sanity488.lean > LeanResidy/Sanity$N.lean
  python3 - LeanResidy/Sanity$N.lean <<'PY'
import sys; p=sys.argv[1]; s=open(p).read()
s=s.replace("(granskning 2026-11-24)","(mall från granskningen 2026-11-24, tillämpad 2026-11-29)")
s=s.replace("Skrivna i granskningen, inte av den som skrev resten av koden.","Satserna är samma som de som skrevs i granskningen 2026-11-24 för de första åtta fallen; för de nya\nfallen är de kopierade av samma session som genererade data (ej oberoende granskade).")
open(p,'w').write(s)
PY
done
