"""Skriver Lean-datat för D(1, −1) som produkt av faktorer i Dl (för Sanity38pqK.D_ne_zero)."""
import sys
sys.argv = ['gen38pq.py', '/dev/null', 'C38pqK', '1024', '64', '30', '28', '20']
exec(open('gen38pq.py').read())
val = K(0)
for (a, b), c in Dx.items(): val = val + c * K(1) ** a * K(-1) ** b
def facs(P):
    c, fl = P.factor(); out = {}; sg = 1
    for g, e in fl:
        d = poly_of(g)
        if d[max(d)] < 0: sg = sg * (-1) ** e
        key = tuple(sorted(norm_fac(g).items()))
        out[Dkey[key]] = out.get(Dkey[key], 0) + e
    return Q(int(c.numerator), int(c.denominator)) * sg if hasattr(c, 'numerator') else Q(int(c)) * sg, out
cn, fn = facs(val.n); cd, fd = facs(val.d)
const = cn / cd
n = max(list(fn) + list(fd)) + 1
NE = [fn.get(i, 0) for i in range(n)]; DE = [fd.get(i, 0) for i in range(n)]
# kontroll
rec = K(const)
for i, e in fn.items():
    g = K(0)
    for (ii, jj), cc in Dl[i][0].items(): g = g + K(cc) * p ** ii * q ** jj
    rec = rec * g ** e
for i, e in fd.items():
    g = K(0)
    for (ii, jj), cc in Dl[i][0].items(): g = g + K(cc) * p ** ii * q ** jj
    rec = rec / g ** e
assert rec == val
print('KONST', const); print('NUM', NE); print('DEN', DE)
print('faktorer:', {Dl[i][1]: e for i, e in fn.items()}, '/', {Dl[i][1]: e for i, e in fd.items()})
