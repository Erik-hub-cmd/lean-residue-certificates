"""Rationella funktioner i Q(p, q) som par av fmpz_mpoly (snabb gcd i flint)."""
import flint
from fractions import Fraction
ctx = flint.fmpz_mpoly_ctx.get(('p', 'q', 'z'), 'degrevlex')
_P, _Q, _Z = ctx.gens()
ONEp = ctx.from_dict({(0, 0, 0): 1}); ZEROp = ctx.from_dict({})
class Fr:
    __slots__ = ('n', 'd')
    def __init__(s, n, d=None, red=True):
        if d is None: d = ONEp
        if red:
            if n.is_zero(): d = ONEp
            else:
                g = n.gcd(d)
                if not g.is_one(): n = n // g; d = d // g
            if d.leading_coefficient() < 0: n = -n; d = -d
        s.n, s.d = n, d
    @staticmethod
    def c(x):
        x = Fraction(x)
        return Fr(ctx.from_dict({(0, 0, 0): x.numerator}) if x else ZEROp, ctx.from_dict({(0, 0, 0): x.denominator}))
    def _co(o): return o if isinstance(o, Fr) else Fr.c(o)
    def __add__(s, o):
        o = Fr._co(o)
        if s.d == o.d: return Fr(s.n + o.n, s.d)
        return Fr(s.n * o.d + o.n * s.d, s.d * o.d)
    __radd__ = __add__
    def __neg__(s): return Fr(-s.n, s.d, red=False)
    def __sub__(s, o): return s + (-Fr._co(o))
    def __rsub__(s, o): return Fr._co(o) - s
    def __mul__(s, o):
        o = Fr._co(o)
        if s.n.is_zero() or o.n.is_zero(): return Fr(ZEROp)
        g1 = s.n.gcd(o.d); g2 = o.n.gcd(s.d)
        n = (s.n // g1) * (o.n // g2); d = (s.d // g2) * (o.d // g1)
        if d.leading_coefficient() < 0: n, d = -n, -d
        return Fr(n, d, red=False)
    __rmul__ = __mul__
    def inv(s):
        assert not s.n.is_zero(), 'division med 0'
        return Fr(s.d, s.n, red=False) if s.n.leading_coefficient() > 0 else Fr(-s.d, -s.n, red=False)
    def __truediv__(s, o): return s * Fr._co(o).inv()
    def __rtruediv__(s, o): return Fr._co(o) * s.inv()
    def __pow__(s, k):
        if k < 0: return s.inv() ** (-k)
        return Fr(s.n ** k, s.d ** k, red=False)
    def __eq__(s, o):
        o = Fr._co(o); return (s.n * o.d - o.n * s.d).is_zero()
    def __ne__(s, o): return not s.__eq__(o)
    def __hash__(s): return hash((str(s.n), str(s.d)))
    def iszero(s): return s.n.is_zero()
    def __repr__(s): return f'({s.n})/({s.d})'
p = Fr(_P); q = Fr(_Q); zz = Fr(_Z)
