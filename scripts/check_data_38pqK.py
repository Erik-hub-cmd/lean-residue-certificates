#!/usr/bin/env python3
"""Kontroll av det symboliska datapaketet LeanResidy/X/Data38pqK.lean (post 38 på hela lokus) direkt ur
.lean-källan, oberoende av gen38pq.py (anpassning av check_data_17pqK.py):

1. vikterna i E är lokusvikterna i artikeln (Theorem thm:four: (a1, a3, a4, a2) = de skalade vikterna
   (eq:scaled) och a0 ur lokusformeln) på cellen i Table tab:cell4, i slumpvisa (β, γ);
2. punkteringarna är −1, 1, −p, p, −1/p, 1/p, −1/q, 1/q, q, −q, 0;
3. D = det M och A = adj M numeriskt i slumpvisa (β, γ, x);
4. i punkten k_b (cos β = 3/5, cos γ = 1/5) är vikterna (8,2,2,1,12)/30, och partialbråkskoefficienterna är
   30 gånger dem i Datau38.lean (som räknades med en annan kod, run.py, i talkroppen Q(i, √−6));
   punktordningen i Datau38 är en permutation av den här (index 6, 7, 8, 9 ↔ 9, 8, 6, 7).
python3 scripts/check_data_38pqK.py
"""
import re, sys, cmath, math, random, pathlib
import numpy as np
root = pathlib.Path(__file__).resolve().parent.parent / 'LeanResidy'
src = (root / 'X' / 'Data38pqK.lean').read_text()
random.seed(3)

def parse(s):
    s = re.sub(r'\(⟨mk ', '(⟨', s)
    s = re.sub(r'⟩ : K\)', '⟩', s)
    s = s.replace('⟨', '(').replace('⟩', ')')
    return eval(s)
def block(name, top=False):
    if top:
        m = re.search(r'^def ' + name + r' : [^\n]*?:= ', src, re.M)
    else:
        m = re.search(r'\n  ' + name + r' := ', src)
    j = m.end(); d = 0; k = j
    while True:
        c = src[k]
        if c in '[(⟨': d += 1
        elif c in '])⟩': d -= 1
        k += 1
        if d == 0 and src[k] == '\n': break
    return src[j:k]
# Dl: "mk [((i, j), ⟨c, 0, 0, 0⟩), ...] 1"
def mkpoly(s):
    m = re.match(r'\s*mk (\[.*\]) (\d+)\s*$', s, re.S)
    terms = eval(m.group(1).replace('⟨', '(').replace('⟩', ')')); return terms, int(m.group(2))
Dl_src = block('Dl', top=True)
Dl = [mkpoly('mk ' + t) for t in re.split(r',\s*\n\s*mk ', Dl_src.strip()[1:-1].strip()[3:])]
def gpval(terms, den, a, b):
    return sum(c[0] * a ** i * b ** j for (i, j), c in terms) / den
def kval(el, a, b):
    """el = ((terms, den), kvec) i parsad form: ⟨mk P den, [k...]⟩"""
    (P, den), kv = el
    v = gpval(P, den, a, b)
    for ix, e in enumerate(kv):
        if e: v /= gpval(*Dl[ix], a, b) ** e
    return v
def kparse(s):
    """parsa ett K-element-litteral '(⟨mk [...] den, [..]⟩ : K)' till ((P, den), kv)"""
    m = re.match(r'\(⟨mk (\[.*?\]) (\d+), (\[[\d, ]*\])⟩ : K\)$', s.strip(), re.S)
    P = eval(m.group(1).replace('⟨', '(').replace('⟩', ')')); return (P, int(m.group(2))), eval(m.group(3))
KEL = r'\(⟨mk \[.*?\] \d+, \[[\d, ]*\]⟩ : K\)'
def klist(s): return [kparse(x) for x in re.findall(KEL, s, re.S)]
bad = 0
def ok(c, msg):
    global bad
    if not c: bad += 1; print('  FEL:', msg)

V = int(re.search(r'\n  V := (\d+)', src).group(1))
Es = block('E'); Eitems = re.findall(r'\((\d+), (\d+), (-?\d+), (-?\d+), (' + KEL + r')\)', Es, re.S)
E = [(int(i), int(j), int(n1), int(n2), kparse(w)) for i, j, n1, n2, w in Eitems]
# Table tab:cell4: kant, cell n, klass (a0..a4)
CELL17 = [(0, 3, (0, 0), 3), (0, 3, (1, 0), 3), (0, 6, (1, 1), 3), (0, 6, (0, 1), 3), (1, 2, (0, 0), 0),
          (1, 4, (1, 0), 1), (1, 4, (0, 0), 1), (2, 5, (0, 0), 1), (2, 5, (1, 0), 1), (3, 4, (0, 0), 4),
          (3, 6, (0, 1), 2), (5, 6, (0, 0), 4)]
def scaled(u, v):
    B = v * (u * u - v * v) / (2 * (1 - v * v))
    a1, a3, a4, a2 = (1 + v) * B / u, B, u - v, v / 2 - B
    S = a2 + a3; T = 2 * S + a4
    a0 = a1 * a4 * (a1 * T + a3 * a4) / (2 * a3 * (a1 * T + a4 * S))
    return [a0, a1, a2, a3, a4]
def lpl(s):
    """LPK-lista '[((a, b), K), ...]'"""
    out = []
    for a, b, el in re.findall(r'\(\((-?\d+), (-?\d+)\), (' + KEL + r')\)', s, re.S):
        out.append(((int(a), int(b)), kparse(el)))
    return out
D = lpl(block('D'))
ALs = block('AL'); rows = re.split(r'\],\s*\n\s*\[', ALs.strip()[1:-1])
AL = [lpl(r) for r in rows]
ok(len(AL) == V * V, 'AL har fel längd')
pts = klist(block('pts'))
for trial in range(4):
    be = random.uniform(0.05, 1.4); ga = random.uniform(be + 0.01, 1.55)
    p, q = cmath.exp(1j * be), cmath.exp(1j * ga); u, v = math.cos(be), math.cos(ga)
    W = scaled(u, v)
    # 1. cellen och vikterna
    got = sorted((i, j, n1, n2, round(kval(w, p, q).real, 10), round(kval(w, p, q).imag, 10)) for i, j, n1, n2, w in E)
    want = sorted((i, j, n[0], n[1], round(W[c], 10), 0.0) for i, j, n, c in CELL17)
    ok(got == want, f'vikterna/cellen stämmer inte i β={be}, γ={ga}')
    # 2. punkteringarna
    exp_ = [-1, 1, -p, p, -1 / p, 1 / p, -1 / q, 1 / q, q, -q, 0]
    ok(all(abs(kval(z, p, q) - e) < 1e-12 for z, e in zip(pts, exp_)) and len(pts) == 11, 'punkteringarna')
    # 3. det och adj numeriskt
    x1, x2 = cmath.exp(0.3j) * 1.7, cmath.exp(-1.1j) * 0.6
    M = np.zeros((V, V), complex)
    for i, j, n1, n2, w in E:
        ww = kval(w, p, q); ph = x1 ** n1 * x2 ** n2
        M[i, i] += ww; M[j, j] += ww; M[i, j] -= ww * ph; M[j, i] -= ww / ph
    lev = lambda L: sum(kval(c, p, q) * x1 ** a * x2 ** b for (a, b), c in L)
    d = np.linalg.det(M); ok(abs(d - lev(D)) < 1e-9 * max(1, abs(d)), 'D ≠ det M')
    adj = d * np.linalg.inv(M)
    ok(max(abs(adj[i, j] - lev(AL[i * V + j])) for i in range(V) for j in range(V)) < 1e-9 * max(1, abs(d)), 'A ≠ adj M')

# 4. jämförelse med Datak17b i k_b
kb = (root / 'Datau38.lean').read_text()
def kb_pf():
    m = re.search(r'^def PFfinL : [^\n]*?:= ', kb, re.M); j = m.end(); d = 0; k = j
    while True:
        c = kb[k]
        if c in '[(⟨': d += 1
        elif c in '])⟩': d -= 1
        k += 1
        if d == 0 and kb[k] == '\n': break
    s = kb[j:k]
    s = re.sub(r'\(⟨', '(', s); s = re.sub(r'⟩ : Z4 \(-?\d+\) \(-?\d+\)\)', ')', s)
    s = re.sub(r'\((-?\d+)/(\d+) : ℚ\)', r'(\1/\2)', s); s = re.sub(r'\((-?\d+) : ℚ\)', r'(\1)', s)
    return eval(s)
PFkb = kb_pf()
r, s_ = 1j, 1j * math.sqrt(6)
p, q = (3 + 4j) / 5, complex(1 / 5, 2 / 5 * math.sqrt(6))
ok(abs(abs(p) - 1) < 1e-15 and abs(abs(q) - 1) < 1e-15, 'k_b-punkten')
ok(all(abs(kval(w, p, q) - Wk / 30) < 1e-13 for (i, j, n1, n2, w), Wk in
       zip(E, [dict(((a, b, n), [8, 2, 2, 1, 12][c]) for a, b, n, c in CELL17)[(i, j, (n1, n2))] for i, j, n1, n2, w in E])), 'vikterna i k_b ≠ (8,2,2,1,12)/30')
# punktordningen i Datau38 (−1, 1, −p, p, −1/p, 1/p, −q, q, −1/q, 1/q, 0) -> här
PERM = {0: 0, 1: 1, 2: 2, 3: 3, 4: 4, 5: 5, 6: 9, 7: 8, 8: 6, 9: 7, 10: 10}
kbpts = [-1, 1, -p, p, -1 / p, 1 / p, -q, q, -1 / q, 1 / q, 0]
mypts = [-1, 1, -p, p, -1 / p, 1 / p, -1 / q, 1 / q, q, -q, 0]
ok(all(abs(kbpts[i] - mypts[PERM[i]]) < 1e-14 for i in range(11)), 'permutationen')
PFs = block('PFfinL'); prow = re.split(r'\],\s*\n\s*\[', PFs.strip()[1:-1])
nmax = 0
for idx, row in enumerate(prow):
    sym = {(int(n), int(m)): kval(kparse(el), p, q) for n, m, el in re.findall(r'\((\d+), (\d+), (' + KEL + r')\)', row, re.S)}
    num = {(PERM[n], m): complex(c[0] + c[1] * r + c[2] * s_ + c[3] * r * s_) for n, m, c in PFkb[idx]}
    keys = set(sym) | set(num)
    for k in keys:
        a, b = sym.get(k, 0), 30 * num.get(k, 0)
        ok(abs(a - b) < 1e-9 * max(1, abs(b)), f'post {divmod(idx, V)}, pol {k}: symboliskt {a} ≠ 30·k_b {b}')
        nmax += 1
print(f'Data38pqK: V={V}, {len(E)} kanter, {len(Dl)} nämnarfaktorer, {len(pts)} punkter; {nmax} partialbråkskoefficienter jämförda med Datau38')
print('FEL:', bad)
sys.exit(1 if bad else 0)
