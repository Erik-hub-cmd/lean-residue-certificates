"""Fallfilen för post 38 uppdelad i många moduler (en kärnkontroll per fil eller få), eftersom en enda
fil tar slut på minnet (15 GB). Innehållet är detsamma som kron/mkcase.py ger; bara uppdelat.
python3 mksplit.py  (skriver LeanResidy/X/C38/*.lean och LeanResidy/X/Case38pqK.lean)"""
import os
V, DMAX, DMAXC = 7, 28, 20
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'LeanResidy', 'X')
os.makedirs(os.path.join(D, 'C38'), exist_ok=True)
HEAD = "import LeanResidy.X.C38.Base\n\nset_option Elab.async false\n\nnamespace LeanResidy.X\nnamespace C38pqK\nopen LeanResidy.Comp\n\n"
TAIL = "\nend C38pqK\nend LeanResidy.X\n"
mods = []
def w(name, body, head=HEAD):
    open(os.path.join(D, 'C38', name + '.lean'), 'w').write(head + body + TAIL); mods.append('LeanResidy.X.C38.' + name)
w('Base', "/-! Förkortningar för kontrollerna (samma som i kron/mkcase.py). -/\n"
  "def CP (j : ℕ) : Bool := data.curveAt ((j : ℚ) + 2)\n"
  "def OK (j : ℕ) : Bool := data.okAt ((j : ℚ) + 2)\n"
  "def EA (j k l : ℕ) : Bool := data.entryAt ((j : ℚ) + 2) k l\n",
  head="import LeanResidy.X.Data38pqK\nimport LeanResidy.X.KronSanity\n\nnamespace LeanResidy.X\nnamespace C38pqK\nopen LeanResidy.Comp\n\n")
mods.pop()
ADJ = []
for i in range(V):
    for k in range(V):
        w(f'A_{i}_{k}', f"theorem adj_{i}_{k} : data.adjEnt {i} {k} = true := by decide +kernel\n"); ADJ.append(mods[-1])
CUR = []
w('Cdeg', "theorem curveDeg_ok : data.curveDeg = true := by decide +kernel\n"
  "theorem idx_ok : data.idxCheck = true := by decide +kernel\n" +
  "".join(f"theorem deg_{i} : data.degRow {i} = true := by decide +kernel\n" for i in range(V))); CUR.append(mods[-1])
for j in range(DMAXC + 1):
    w(f'Cp_{j}', f"theorem cp_{j} : CP {j} = true := by decide +kernel\n"); CUR.append(mods[-1])
PTS = []
for j in range(DMAX + 1):
    for k in range(V):
        body = (f"theorem ok_{j} : OK {j} = true := by decide +kernel\n" if k == 0 else "")
        body += "".join(f"theorem e_{j}_{k}_{l} : EA {j} {k} {l} = true := by decide +kernel\n" for l in range(V))
        w(f'P_{j}_{k}', body); PTS.append(mods[-1])
open(os.path.join(D, 'C38', 'queue_adj.txt'), 'w').write("\n".join(ADJ) + "\n")
open(os.path.join(D, 'C38', 'queue_rest.txt'), 'w').write("\n".join(CUR + PTS) + "\n")
# sammanställningen
L = ["".join(f"import {m}\n" for m in mods),
     "\n/-!\n# Maskinkontrollerade identiteter för post 38 på hela lokus, Kroneckerpackade modellen\n\n"
     "Satserna följer ur `adjugate_gen`, `curve_gen_pts` och `partial_fractions_gen` i `X/Case.lean`\n"
     "med koefficientmodellen `K = FrG (PK A B Kb S) Dl` (`X/Kron.lean`, `X/FrG.lean`). Kärnans räkningar\n"
     "ligger i `X/C38/*.lean` (en eller några kontroller per fil, för minnets skull); här sätts de ihop.\n-/\n",
     "set_option linter.unusedSectionVars false\nset_option Elab.async false\n",
     "namespace LeanResidy.X\nnamespace C38pqK\nopen LeanResidy.Comp\n"]
for i in range(V):
    L.append(f"theorem adj_{i} : data.adjRow {i} = true := data.adjRow_of {i} (by\n"
             "  intro k hk; simp only [show data.V = " + str(V) + " from rfl] at hk; interval_cases k\n" +
             "".join(f"  · exact adj_{i}_{k}\n" for k in range(V)) + "  )")
L.append("theorem adj_all : ∀ i < data.V, data.adjRow i = true := by\n"
         "  intro i hi; simp only [show data.V = " + str(V) + " from rfl] at hi; interval_cases i\n" + "".join(f"  · exact adj_{i}\n" for i in range(V)))
L.append("theorem cp_all : ∀ j < data.dmaxC + 1, data.curveAt ((j : ℚ) + 2) = true := by\n"
         "  intro j hj; simp only [show data.dmaxC = " + str(DMAXC) + " from rfl] at hj\n  show CP j = true\n  interval_cases j\n" +
         "".join(f"  · exact cp_{j}\n" for j in range(DMAXC + 1)))
L.append("theorem deg_all : ∀ i < data.V, data.degRow i = true := by\n"
         "  intro i hi; simp only [show data.V = " + str(V) + " from rfl] at hi; interval_cases i\n" + "".join(f"  · exact deg_{i}\n" for i in range(V)))
for j in range(DMAX + 1):
    s = (f"theorem pt_{j} : data.pointOK ((({j} : ℕ) : ℚ) + 2) = true := data.pointOK_of _ ok_{j} (by\n"
         "  intro k hk l hl; simp only [show data.V = " + str(V) + " from rfl] at hk hl\n  show EA " + str(j) + " k l = true\n  interval_cases k\n")
    for k in range(V):
        s += "  · interval_cases l\n" + "".join(f"    · exact e_{j}_{k}_{l}\n" for l in range(V))
    L.append(s + "  )")
L.append("theorem pt_all : ∀ j < data.dmax + 1, data.pointOK ((j : ℚ) + 2) = true := by\n"
         "  intro j hj; simp only [show data.dmax = " + str(DMAX) + " from rfl] at hj\n  interval_cases j\n" +
         "".join(f"  · exact pt_{j}\n" for j in range(DMAX + 1)))
# satserna: samma text som kron/mkcase.py ger (svansen kopieras ur en mkcase-körning)
import subprocess, tempfile
tmp = tempfile.mktemp(suffix='.lean')
subprocess.run(['python3', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'kron', 'mkcase.py'),
                'C38pqK', 'LeanResidy.X.Data38pqK', str(V), str(DMAX), str(DMAXC), '-1', '-6', tmp], check=True)
tail = open(tmp).read().split('\n/-! ## Satserna', 1)[1]
tail = tail.replace("(t.ex. i ℂ: `r = i`, `s = i√2` när `r² = -1`, `s² = -2`)", "(t.ex. i ℂ: `r = i`, `s = i√6`)")
L.append('\n/-! ## Satserna' + tail)
open(os.path.join(D, 'Case38pqK.lean'), 'w').write("\n".join(L))
print(len(mods), 'moduler')
