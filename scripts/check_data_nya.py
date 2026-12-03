#!/usr/bin/env python3
"""Kontroll av datafilerna för de nya k-uniforma fallen MOT ARTIKELN (residy_nya_kuniforma/artikel/main_v3),
direkt ur .lean-källan, utan pipelinekoden (run.py, nyfall.py, gen17pq.py):

1. kantlistan E = cellen i Table tab:cell (post 17) resp. tab:cell4 (post 38), med vikterna i Table tab:points
   resp. (8,2,2,1,12) på rätt banor;
2. D = det M(x) och A = adj M(x) i slumpvisa rationella punkter (exakt, sympy), med M som i Lap.lean;
3. punkteringarna = ±1, ±e^{±iβ}, ±e^{±iγ} (u38: ±1 dubbel räknas en gång) med cos β, cos γ ur tabellen,
   i inbäddningen r = i√|KA|, s = i√|KB|, parvis olika, på enhetscirkeln; den sista är 0;
4. exponenterna: x = v^T, T ∈ SL₂(ℤ) (kontrolleras även i Lean), och spårklasserna i artikeln.
python3 scripts/check_data_nya.py
"""
import re, sys, random, cmath, math, pathlib
from fractions import Fraction as Q
import sympy as sp
root = pathlib.Path(__file__).resolve().parent.parent / 'LeanResidy'
random.seed(7)

def lit(s):
    """Lean-literal -> Python (listor/tupler/⟨⟩ som tupler, (p/q : ℚ) som Fraction)"""
    s = re.sub(r'\(⟨', '⟨', s)
    s = re.sub(r'⟩ : Z4 \(-?\d+\) \(-?\d+\)\)', '⟩', s)
    s = re.sub(r'\((-?\d+)/(\d+) : ℚ\)', r'Q(\1,\2)', s)
    s = re.sub(r'\((-?\d+) : ℚ\)', r'Q(\1)', s)
    s = s.replace('⟨', '(').replace('⟩', ')')
    return eval(s, {'Q': Q})
def get(src, name):
    m = re.search(r'^def ' + name + r' : [^\n]*?:= ', src, re.M)
    j = m.end(); d = 0; k = j
    while True:
        c = src[k]
        if c in '[(⟨': d += 1
        elif c in '])⟩': d -= 1
        k += 1
        if d == 0 and (src[k] == '\n'): break
    return lit(src[j:k])
def getint(src, name):
    return int(re.search(r'^def ' + name + r' : ℤ := (-?\d+)', src, re.M).group(1))

# Table tab:cell (post 17): (i, j, n, bana) ; banor a, b, c, d = 0, 1, 2, 3
CELL17 = [(0, 1, (0, 0), 0), (0, 1, (1, 0), 0), (0, 4, (1, 1), 2), (1, 3, (0, 0), 2), (3, 4, (0, 0), 3),
          (2, 3, (0, 0), 1), (2, 3, (1, 0), 1), (2, 4, (0, 0), 1), (2, 4, (1, 0), 1)]
# Table tab:cell4 (post 38): banor a0..a4
CELL38 = [(0, 3, (0, 0), 3), (0, 3, (1, 0), 3), (0, 6, (1, 1), 3), (0, 6, (0, 1), 3), (1, 2, (0, 0), 0),
          (1, 4, (1, 0), 1), (1, 4, (0, 0), 1), (2, 5, (0, 0), 1), (2, 5, (1, 0), 1), (3, 4, (0, 0), 4),
          (3, 6, (0, 1), 2), (5, 6, (0, 0), 4)]
# Table tab:points: namn -> (cos β, cos γ, (a, b, c, d))
PTS17 = {'k17b': (Q(3, 5), Q(1, 5), (2, 1, 12, 2)), 'k17c': (Q(3, 7), Q(2, 7), (3, 1, 9, 8)),
         'g17_0': (Q(2, 3), Q(1, 3), (6, 3, 16, 5)), 'g17_1': (Q(16, 21), Q(2, 3), (105, 48, 56, 148)),
         'g17_2': (Q(13, 20), Q(2, 5), (140, 65, 260, 143)), 'g17_3': (Q(1, 6), Q(1, 8), (27, 4, 216, 320)),
         'g17_4': (Q(7, 27), Q(1, 9), (30, 7, 336, 119)), 'g17_5': (Q(11, 24), Q(1, 6), (84, 33, 616, 143)),
         'g17_6': (Q(13, 48), Q(1, 6), (168, 39, 1040, 793)), 'g17_7': (Q(13, 28), Q(1, 4), (280, 104, 1092, 533)),
         'g17_8': (Q(19, 40), Q(2, 5), (280, 95, 456, 1121)), 'g17_11': (Q(32, 33), Q(2, 3), (1485, 864, 880, 104)),
         'g17_12': (Q(13, 33), Q(1, 3), (264, 78, 572, 1495)), 'g17_13': (Q(8, 35), Q(1, 5), (105, 20, 448, 1548))}

def canon(E):
    out = []
    for i, j, n1, n2, w in E:
        if (i, j) > (j, i) or False: pass
        out.append((min(i, j), max(i, j), (n1, n2) if i <= j else (-n1, -n2), w))
    return sorted(out)

bad = 0
def ok(c, msg):
    global bad
    if not c: bad += 1; print('  FEL:', msg)

def check(name, cell, W, u, v, nexpect):
    global bad
    src = (root / f'Data{name}.lean').read_text()
    V = int(re.search(r'^def V : ℕ := (\d+)', src, re.M).group(1))
    KA = int(re.search(r'abbrev KA : ℤ := (-?\d+)', src).group(1)); KB = int(re.search(r'abbrev KB : ℤ := (-?\d+)', src).group(1))
    E = get(src, 'E'); D = get(src, 'D'); AL = get(src, 'AL'); pts = get(src, 'pts')
    ex1, ex2, ev1, ev2 = (get(src, n) for n in ('ex1', 'ex2', 'ev1', 'ev2'))
    t = [getint(src, n) for n in ('t00', 't01', 't10', 't11')]
    # 1. cellen
    want = canon([(i, j, n[0], n[1], Q(W[c])) for i, j, n, c in cell])
    ok(canon(E) == want, f'{name}: kantlistan stämmer inte med tabellen')
    # 2. det och adj
    x1, x2 = sp.symbols('x1 x2')
    M = sp.zeros(V, V)
    for i, j, n1, n2, w in E:
        w = sp.Rational(w.numerator, w.denominator); ph = x1 ** n1 * x2 ** n2
        M[i, i] += w; M[j, j] += w; M[i, j] -= w * ph; M[j, i] -= w / ph
    lp = lambda L, a, b: sum((sp.Rational(c.numerator, c.denominator) * a ** i * b ** j for (i, j), c in L), sp.Integer(0))
    for _ in range(3):
        a = sp.Rational(random.randint(-30, 30) or 1, random.randint(1, 13)); b = sp.Rational(random.randint(-30, 30) or 2, random.randint(1, 13))
        Mn = M.subs({x1: a, x2: b})
        ok(Mn.det() == lp(D, a, b), f'{name}: D ≠ det M')
        Ad = Mn.adjugate()
        ok(all(Ad[i, j] == lp(AL[i * V + j], a, b) for i in range(V) for j in range(V)), f'{name}: A ≠ adj M')
    # 3. punkteringarna
    r, s = 1j * math.sqrt(-KA), 1j * math.sqrt(-KB)
    cz = [float(z[0]) + float(z[1]) * r + float(z[2]) * s + float(z[3]) * r * s for z in pts]
    ok(abs(cz[-1]) == 0, f'{name}: sista punkten ≠ 0')
    eb, eg = cmath.exp(1j * math.acos(u)), cmath.exp(1j * math.acos(v))
    expect = [1, -1, eb, -eb, 1 / eb, -1 / eb, eg, -eg, 1 / eg, -1 / eg]
    ok(len(cz) - 1 == nexpect, f'{name}: {len(cz) - 1} punkteringar, väntat {nexpect}')
    for z in cz[:-1]:
        ok(abs(abs(z) - 1) < 1e-12, f'{name}: punktering ej på enhetscirkeln')
        ok(min(abs(z - e) for e in expect) < 1e-12, f'{name}: oväntad punktering {z}')
    for e in expect:
        ok(min(abs(z - e) for z in cz[:-1]) < 1e-12, f'{name}: punkteringen {e} saknas')
    ok(all(abs(cz[i] - cz[j]) > 1e-9 for i in range(len(cz)) for j in range(i)), f'{name}: punkter sammanfaller')
    # 4. exponenter: x = v^T
    ok(t[0] * t[3] - t[1] * t[2] == 1, f'{name}: det T ≠ 1')
    ok(ex1 == [t[0] * a + t[2] * b for a, b in zip(ev1, ev2)] and ex2 == [t[1] * a + t[3] * b for a, b in zip(ev1, ev2)], f'{name}: x ≠ v^T')
    # spårklasser: x_k = Π ((z+α)/(z−α))^{e_k}, (e1, e2) = (−h2, h1): punkt −α har exponent +e, α har −e
    cls = {}
    for z, e1, e2 in zip(cz[:-1], ex1, ex2):
        cls[complex(round(z.real, 9), round(z.imag, 9))] = (e1, e2)
    def h_of(al):
        e = cls[complex(round((-al).real, 9), round((-al).imag, 9))]
        e_ = cls[complex(round(al.real, 9), round(al.imag, 9))]
        ok(e == (-e_[0], -e_[1]), f'{name}: ±α har inte motsatta exponenter')
        return (e[1], -e[0])
    if name == 'u38':
        # spår (1,0) vid 1 (dubbelt), p, 1/p; (1,−1) vid q; (1,1) vid 1/q
        ok(h_of(1) == (2, 0), f'{name}: spår vid 1'); ok(h_of(eb) == (1, 0) and h_of(1 / eb) == (1, 0), f'{name}: spår vid p^±1')
        ok(h_of(eg) == (1, -1) and h_of(1 / eg) == (1, 1), f'{name}: spår vid q^±1')
    else:
        # spår (1,0) vid 1, p, 1/p; (1,1) vid 1/q; (0,1) vid −q
        ok(h_of(1) == (1, 0) and h_of(eb) == (1, 0) and h_of(1 / eb) == (1, 0), f'{name}: spår (1,0)')
        ok(h_of(1 / eg) == (1, 1) and h_of(-eg) == (0, 1), f'{name}: spår (1,1), (0,1)')
    print(f'{name}: V={V}, {len(E)} kanter, K = Q(√{KA}, √{KB}), {len(cz) - 1} punkteringar — kontrollerat')

for nm, (u, v, w) in PTS17.items():
    check(nm, CELL17, w, u, v, 10)
check('u38', CELL38, (8, 2, 2, 1, 12), Q(3, 5), Q(1, 5), 10)
print('FEL:', bad)
sys.exit(1 if bad else 0)
