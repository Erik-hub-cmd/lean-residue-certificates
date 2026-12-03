"""Symboliskt datapaket för post 38 (fyruniform, [3².6²; 3.6.3.6; 6³], V = 7) på HELA genus 0-lokus,
i den Kroneckerpackade modellen FrG (PK A B Kb S) Dl med parametrarna a = p, b = q.
Anpassning av kron17/gen17pq.py; ändrade rader markerade [u38].

Vikterna (artikeln residy_nya_kuniforma/artikel/main_v3, Theorem thm:four, och asymptotik/kod/symb38_bas.py):
  (a1, a3, a4, a2) = (a', b', c', d') = ((1+v)B/u, B, u − v, v/2 − B),  B = v(u²−v²)/(2(1−v²)),
  a0 = a1 a4 (a1 T + a3 a4) / (2 a3 (a1 T + a4 S)),  S = a2 + a3, T = 2S + a4,
  u = (p + 1/p)/2, v = (q + 1/q)/2.
Spår (h, α): ((1,0),1) två gånger, ((1,0),p), ((1,0),1/p), ((1,−1),q), ((1,1),1/q)  (samma som symb38_bas.py).
Koordinatbyte T = [[0,1],[−1,0]]: v1 = x2, v2 = 1/x1.

Allt räknas exakt i Q(p, q)(z) med flint (fr.py, kopia ur residy_nya_kuniforma/kod/symb/):
det/adjunkt, kurvidentiteten, partialbråken för alla 25 poster (med kontroll att ρ_kl ≡ Σ principaldelar).
Lean litar inte på detta: ett fel ger en misslyckad kontroll.

python3 gen38pq.py UT.lean NS Kb S QMAX DMAX DMAXC
"""
import sys, os, json
from fractions import Fraction as Q
from math import lcm
import sympy as sp
from sympy import QQ
from sympy.polys.matrices import DomainMatrix
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from fr import Fr, p, q, zz, ctx

out_path, ns = sys.argv[1], sys.argv[2]
Kb, S, QMAX, DMAX, DMAXC = map(int, sys.argv[3:8])
A_, B_ = -1, -6        # r² = −1, s² = −6 (talkroppen i k_b); koefficienterna ligger i Q(p, q) och använder inte r, s
K = Fr.c
u = (p + 1 / p) / 2; v = (q + 1 / q) / 2
b2 = v * (u * u - v * v) / (2 * (1 - v * v))
_a1, _a3, _a4, _a2 = (1 + v) * b2 / u, b2, u - v, v / 2 - b2   # [u38]
_S = _a2 + _a3; _T = 2 * _S + _a4
_a0 = _a1 * _a4 * (_a1 * _T + _a3 * _a4) / (2 * _a3 * (_a1 * _T + _a4 * _S))   # [u38] thm:four
W = [_a0, _a1, _a2, _a3, _a4]
G = json.load(open(os.path.join(HERE, 'nya_grafer.json')))['u38']   # [u38]
V, E = G['V'], G['E']

# ---- det och adjunkt (som symb17.py)
X1, X2 = sp.symbols('x1 x2'); ws = sp.symbols('w0:5')   # [u38]
M = sp.zeros(V, V)
for i, j, (n1, n2), c in E:
    ph = X1 ** n1 * X2 ** n2; w = ws[c]
    M[i, i] += w; M[j, j] += w; M[i, j] -= w * ph; M[j, i] -= w / ph
s2 = X1 ** 2 * X2 ** 2
Mp = (M * s2).applyfunc(sp.expand)
dM = DomainMatrix.from_Matrix(Mp).convert_to(QQ[ws + (X1, X2)])
adj, det = dM.adj_det()
def ldict(e, sh):
    P = sp.Poly(e.as_expr() if hasattr(e, 'as_expr') else e, *ws, X1, X2)
    out = {}
    for mon, c in P.terms():
        cw = K(Q(int(sp.Rational(c).p), int(sp.Rational(c).q)))
        for k in range(5): cw = cw * W[k] ** mon[k]   # [u38]
        key = (mon[5] - 2 * sh, mon[6] - 2 * sh)
        out[key] = out.get(key, K(0)) + cw
    return {k: c for k, c in out.items() if not c.iszero()}
Dx = ldict(det, V)
adjM = adj.to_Matrix()
Ax = {(k, l): ldict(adjM[k, l], V - 1) for k in range(V) for l in range(V)}
print('det/adj klara', len(Dx), flush=True)

# ---- punkteringar i samma ordning som Datak17b.lean: −1, 1, −p, p, −1/p, 1/p, −1/q, 1/q, q, −q, 0
PTS = [K(-1), K(1), -p, p, -1 / p, 1 / p, -1 / q, 1 / q, q, -q]
tracks = [((1, 0), K(1)), ((1, 0), K(1)), ((1, 0), p), ((1, 0), 1 / p), ((1, -1), q), ((1, 1), 1 / q)]   # [u38]
fac = [{}, {}]
def idx(pt):
    for n, x in enumerate(PTS):
        if x == pt: return n
    raise ValueError(pt)
for (h1, h2), a in tracks:
    ex = (-h2, h1)
    for pt, sg in ((-a, 1), (a, -1)):
        for k in range(2):
            if ex[k]: fac[k][idx(pt)] = fac[k].get(idx(pt), 0) + sg * ex[k]
ex1 = [fac[0].get(n, 0) for n in range(10)] + [0]
ex2 = [fac[1].get(n, 0) for n in range(10)] + [0]
T = [[0, 1], [-1, 0]]   # [u38]
# v = x^{T⁻¹}: x1 = v1^t00 v2^t10, x2 = v1^t01 v2^t11  ⇒  med T = [[0,1],[-1,0]]: x1 = v2^{-1}, x2 = v1
ev2 = [-e for e in ex1]   # [u38]
ev1 = list(ex2)           # [u38]
assert ex1 == [T[0][0] * a + T[1][0] * b for a, b in zip(ev1, ev2)]
assert ex2 == [T[0][1] * a + T[1][1] * b for a, b in zip(ev1, ev2)]
print('ex1', ex1, 'ex2', ex2, 'ev1', ev1, 'ev2', ev2)
# DT som i Lean: trL t00 t01 t10 t11 D: monom x1^a x2^b = v1^(t00 a + t01 b) v2^(t10 a + t11 b)
trm = lambda d: {(T[0][0] * a + T[0][1] * b, T[1][0] * a + T[1][1] * b): c for (a, b), c in d.items()}
DT = trm(Dx)
eulDT = {(a, b): c * b for (a, b), c in DT.items() if b}

def xz(es):
    r = K(1)
    for n, e in enumerate(es[:10]):
        if e: r = r * (zz - PTS[n]) ** e
    return r
def lev(d, x1, x2):
    r = K(0)
    for (a, b), c in d.items(): r = r + c * x1 ** a * x2 ** b
    return r
x1z, x2z, v1z, v2z = xz(ex1), xz(ex2), xz(ev1), xz(ev2)
assert lev(Dx, x1z, x2z).iszero(), 'kurvidentiteten'
print('kurvan OK', flush=True)
dl = K(0)
for n, e in enumerate(ev1[:10]):
    if e: dl = dl + K(e) / (zz - PTS[n])
den = lev(eulDT, v1z, v2z)
ALLP = PTS + [K(0)]

def zdeg(P): return P.degrees()[2] if not P.is_zero() else -1
def coeffs_z(P):
    """polynom i z med koefficienter i Q(p,q) (Fr), lista efter z-grad"""
    dct = P.to_dict(); n = zdeg(P); out = [ctx.from_dict({}) for _ in range(n + 1)]
    for m, c in dct.items():
        out[m[2]] = out[m[2]] + ctx.from_dict({(m[0], m[1], 0): c})
    return out

def principal(f, z0, m):
    """principaldel av f i z0 av ordning ≤ m: lista (k, c) för c/(z − z0)^k"""
    g = f * (zz - z0) ** m        # reguljär i z0
    # Taylor: g(z0 + e) = Σ g_j e^j, j < m;  g_j = (1/j!) g^{(j)}(z0)
    out = []
    cur = g
    import math
    for j in range(m):
        val = subs_z(cur, z0)
        if not val.iszero(): out.append((m - j, val / math.factorial(j)))
        cur = dz(cur)
    return out
def subs_z(f, z0):
    def ev(P):
        r = K(0)
        for jj, c in enumerate(coeffs_z(P)):
            if not c.is_zero(): r = r + Fr(c) * z0 ** jj
        return r
    dd = ev(f.d); assert not dd.iszero(), 'nämnaren 0 i punkten'
    return ev(f.n) / dd
def dpoly(P):
    dct = P.to_dict()
    return ctx.from_dict({(m[0], m[1], m[2] - 1): c * m[2] for m, c in dct.items() if m[2] > 0})
def dz(f):
    return Fr(dpoly(f.n) * f.d - f.n * dpoly(f.d), f.d * f.d)

def pole_order(f, z0):
    """ordningen av polen i z0 (0 om ingen)"""
    m = 0; d = f.d
    lin = (zz - z0)
    # z0 ∈ Q(p,q): räkna hur många gånger (z − z0) delar nämnaren, via utvärdering av derivator
    cur = Fr(d)
    while subs_z(cur, z0).iszero():
        m += 1; cur = dz(cur)
    k = 0; cur = Fr(f.n)
    while subs_z(cur, z0).iszero():
        k += 1; cur = dz(cur)
    return max(m - k, 0)

PF = {}
for (k, l), d in Ax.items():
    if not d: PF[(k, l)] = []; continue
    f = lev(d, x1z, x2z) * dl / den
    assert zdeg(f.n) < zdeg(f.d), f'polynomdel i ∞ för post {(k, l)}'
    lst = []; tot = K(0)
    for n, z0 in enumerate(ALLP):
        m = pole_order(f, z0)
        if m == 0: continue
        for mm, c in principal(f, z0, m):
            lst.append((n, mm, c)); tot = tot + c / (zz - z0) ** mm
    assert f == tot, f'partialbråket ofullständigt för post {(k, l)}'
    PF[(k, l)] = lst
    print('post', (k, l), 'ordningar', sorted({(n, mm) for n, mm, c in lst}), flush=True)

# ---- till Kroneckermodellen
Dl = []; Dkey = {}
def poly_of(P):
    """fmpz_mpoly i (p, q, z) med z-grad 0 -> dict (i, j) -> heltal"""
    return {(m[0], m[1]): int(c) for m, c in P.to_dict().items()}
def norm_fac(P):
    d = poly_of(P)
    lead = d[max(d)]
    if lead < 0: d = {k: -c for k, c in d.items()}
    return d
def dl_index(dpol, name):
    key = tuple(sorted(dpol.items()))
    if key not in Dkey: Dkey[key] = len(Dl); Dl.append((dpol, name))
    return Dkey[key]
def elem(x):
    """Fr i Q(p, q) -> (P: dict (i,j) -> Fraction, kvec: dict index -> e)"""
    if x.iszero(): return {}, {}
    c, fl = x.d.factor()
    kv = {}; sign = 1
    for g, e in fl:
        assert g.degrees()[2] == 0
        dd = poly_of(g)
        if dd[max(dd)] < 0: sign = -sign if e % 2 else sign
        kv[dl_index(norm_fac(g), str(g))] = kv.get(dl_index(norm_fac(g), str(g)), 0) + e
    cc = Q(int(c.numerator), int(c.denominator)) if hasattr(c, 'numerator') else Q(int(c))
    num = {k: Q(v) / (cc * sign) for k, v in poly_of(x.n).items()}
    # kontroll
    chk = Fr(ctx.from_dict({(i, j, 0): int(v.numerator * (lcm(*[w.denominator for w in num.values()]) // v.denominator)) for (i, j), v in num.items()}))
    return num, kv
def poly_lean(P):
    d = 1
    for c in P.values(): d = lcm(d, c.denominator)
    terms = [f"(({i}, {j}), ⟨{int(c * d)}, 0, 0, 0⟩)" for (i, j), c in sorted(P.items())]
    return f"mk [{', '.join(terms)}] {d}"
def Kel(x):
    P, kv = elem(x)
    # rekonstruktionskontroll i Q(p, q)
    rec = K(0)
    for (i, j), c in P.items(): rec = rec + K(c) * p ** i * q ** j
    for ix, e in kv.items():
        g = K(0)
        for (i, j), c in Dl[ix][0].items(): g = g + K(c) * p ** i * q ** j
        rec = rec / g ** e
    assert rec == x, 'elem-rekonstruktion'
    kvs = "[" + ", ".join(str(kv.get(i, 0)) for i in range(max(kv, default=-1) + 1)) + "]"
    return f"(⟨{poly_lean(P)}, {kvs}⟩ : K)"

E_ = "[" + ", ".join(f"({i}, {j}, {n1}, {n2}, {Kel(W[c])})" for i, j, (n1, n2), c in E) + "]"
D_ = "[" + ", ".join(f"(({a}, {b}), {Kel(c)})" for (a, b), c in sorted(Dx.items())) + "]"
AL = ["[" + ", ".join(f"(({a}, {b}), {Kel(c)})" for (a, b), c in sorted(Ax[(k, l)].items())) + "]" for k in range(V) for l in range(V)]
pts_ = "[" + ", ".join(Kel(z0) if not z0.iszero() else "(⟨mk [] 1, []⟩ : K)" for z0 in ALLP) + "]"
fins = ["[" + ", ".join(f"({n}, {mm}, {Kel(c)})" for n, mm, c in PF[(k, l)]) + "]" for k in range(V) for l in range(V)]
infs = ["[]" for _ in range(V * V)]
# kontrollpunkternas faktorer: täljaren i c − pt, exakt som FrG räknar den (c·∏ Dl^k − N_pt)
for z0 in PTS:
    P, kv = elem(z0)
    assert all(c.denominator == 1 for c in P.values())
    for c in range(2, QMAX + 1):
        base = {(0, 0): 1}
        poly = K(c)
        for ix, e in kv.items():
            g = K(0)
            for (i, j), cc in Dl[ix][0].items(): g = g + K(cc) * p ** i * q ** j
            poly = poly * g ** e
        for (i, j), cc in P.items(): poly = poly - K(cc) * p ** i * q ** j
        assert poly.d == ctx.from_dict({(0, 0, 0): 1})
        dpol = poly_of(poly.n)
        if len(dpol) == 1 and (0, 0) in dpol: continue
        key = tuple(sorted(dpol.items()))
        if key not in Dkey: Dkey[key] = len(Dl); Dl.append((dpol, f"{c}-pt"))
# ---- gradgränser som i Lean (Case.degOK / curveDeg): sdeg av monomlistan, utan förkortning   [u38]
NPT = len(ALLP)
def vadd(*vs):
    return [sum(v[i] for v in vs) for i in range(NPT)]
def vsc(c, v): return [c * x for x in v]
def unit(i, e): return [e if j == i else 0 for j in range(NPT)]
def sdeg(vecs):
    km = [min(0, min(v[i] for v in vecs)) for i in range(NPT)]
    return max(sum(v[i] - km[i] for i in range(NPT)) for v in vecs)
dmax_need = 0
for k in range(V):
    for l in range(V):
        vecs = []
        for (a, b) in Ax[(k, l)]:
            base = vadd(vsc(a, ex1), vsc(b, ex2))
            for i in range(len(ev1)): vecs.append(vadd(base, unit(i, -1)))
        for (a, b) in DT:
            base = vadd(vsc(a, ev1), vsc(b, ev2))
            for n, mm, c in PF[(k, l)]: vecs.append(vadd(base, unit(n, -mm)))
        if vecs: dmax_need = max(dmax_need, sdeg(vecs))
dmaxc_need = sdeg([vadd(vsc(a, ex1), vsc(b, ex2)) for (a, b) in Dx])
print('gradgränser: dmax', dmax_need, 'dmaxC', dmaxc_need, '(givna', DMAX, DMAXC, ')', flush=True)
assert DMAX >= dmax_need and DMAXC >= dmaxc_need and QMAX >= DMAX + 2, 'för små gradgränser'
def dl_lean(d):
    return "mk [" + ", ".join(f"(({i}, {j}), ⟨{c}, 0, 0, 0⟩)" for (i, j), c in sorted(d.items())) + "] 1"
L = ["import LeanResidy.X.Case\nimport LeanResidy.X.FrG\n",
     "/-! Genererad av kron38/gen38pq.py. Post 38 (fyruniform, V = 7) på hela genus 0-lokus,\n"
     "symboliskt i a = p, b = q (u = (p + 1/p)/2 = cos β, v = (q + 1/q)/2 = cos γ), med vikterna\n"
     "(a1, a3, a4, a2) = ((1+v)B/u, B, u − v, v/2 − B), B = v(u² − v²)/(2(1 − v²)),\n"
     "a0 = a1 a4 (a1 T + a3 a4)/(2 a3 (a1 T + a4 S)), S = a2 + a3, T = 2S + a4, i den Kroneckerpackade\n"
     "modellen. Koefficienterna är räknade exakt i Q(p, q)(z); Lean kontrollerar identiteterna själv. -/\n",
     "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n",
     f"namespace LeanResidy.X\nnamespace {ns}\n",
     f"abbrev PKf := PK ({A_}) ({B_}) {Kb} {S}",
     "/-- ett data-element `P / den` -/\nabbrev mk (P : GP) (den : ℕ) : PKf := PK.ofList' P den\n",
     "/-- nämnarfaktorerna (polynom i a = p, b = q) -/\ndef Dl : List PKf := [" + ",\n  ".join(dl_lean(d) for d, nm in Dl) + "]\n",
     "/-- vad faktorerna är (kommentar): " + "; ".join(f"{i}: {nm}" for i, (d, nm) in enumerate(Dl)) + " -/\n",
     "abbrev K := FrG PKf Dl\n",
     "def data : Case K where", f"  V := {V}", f"  E := {E_}",
     "  AL := [" + ",\n    ".join(AL) + "]", f"  D := {D_}",
     f"  pts := {pts_}",
     f"  ex1 := {ex1}", f"  ex2 := {ex2}",
     f"  t00 := {T[0][0]}", f"  t01 := {T[0][1]}", f"  t10 := {T[1][0]}", f"  t11 := {T[1][1]}",
     f"  ev1 := {ev1}", f"  ev2 := {ev2}",
     "  PFfinL := [" + ",\n    ".join(fins) + "]", "  PFinfL := [" + ",\n    ".join(infs) + "]",
     f"  dmax := {DMAX}", f"  dmaxC := {DMAXC}\n", f"end {ns}", "end LeanResidy.X\n"]
open(out_path, 'w').write("\n".join(L))
print('ok', len(Dl), 'nämnarfaktorer;', 'fil', out_path, os.path.getsize(out_path), 'byte')
