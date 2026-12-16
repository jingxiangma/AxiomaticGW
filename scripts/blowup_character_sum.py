"""Homogeneous two-character arithmetic for a finite toric localization sum.

Every coefficient list is in descending powers of x. Its length retains
the total degree even for a pure y power. Only tangent characters and
linear combinations of flag weights can occur as nonconstant denominators.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, lcm

from check_gkm_inputs import RationalFunction, require


@lru_cache(maxsize=4096)
def convolution(a, b):
    if len(a) == 1:
        return b if a[0] == 1 else tuple(a[0]*x for x in b)
    if len(b) == 1:
        return convolution(b, a)
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i+j] += x*y
    return tuple(out)


@lru_cache(maxsize=1024)
def expand(linears):
    coeffs = (1,)
    for h in linears:
        coeffs = convolution(coeffs, h)
    return coeffs


@lru_cache(maxsize=4096)
def align(left, right):
    # Multiset maximum prevents exponential growth of the common denominator.
    a, b = Counter(left), Counter(right)
    return (tuple(sorted((a | b).elements())), tuple((b-a).elements()), tuple((a-b).elements()))


def poly_dict(a):
    return {(len(a)-1-i, i): Q(x) for i, x in enumerate(a) if x}


class Homogeneous:
    """An integer binary form divided by a scalar and primitive linear factors."""
    __slots__ = ("coeff", "scale", "poles")

    def __init__(self, coeff, scale=1, poles=()):
        require(scale > 0, "Nonpositive scalar denominator")
        if not any(coeff):
            self.coeff, self.scale, self.poles = (), 1, ()
            return
        g = gcd(scale, *coeff)
        self.coeff = coeff if g == 1 else tuple(x//g for x in coeff)
        self.scale = scale//g
        self.poles = poles

    @staticmethod
    def scalar(c):
        c = Q(c)
        return Homogeneous((c.numerator,), c.denominator)

    @staticmethod
    def restriction(encoded):
        value = RationalFunction.from_json(encoded)
        require(value.denominator == {(0, 0): Q(1)}, "Expected a polynomial lift")
        degrees = {i+j for i, j in value.numerator}
        if not degrees:
            return ZERO
        degree, = degrees
        coefficients = [value.numerator.get((degree-i, i), Q(0)) for i in range(degree+1)]
        scale = lcm(*(x.denominator for x in coefficients))
        return Homogeneous(tuple(int(c*scale) for c in coefficients), scale)

    def __bool__(self):
        return bool(self.coeff)

    def __add__(self, other):
        if not other:
            return self
        if not self:
            return other
        poles, m, n = align(self.poles, other.poles)
        a, b = convolution(self.coeff, expand(m)), convolution(other.coeff, expand(n))
        require(len(a) == len(b), "Inhomogeneous sum")
        d = lcm(self.scale, other.scale)
        s, t = d//self.scale, d//other.scale
        return Homogeneous(tuple(x*s + y*t for x, y in zip(a, b)), d, poles)

    def __mul__(self, other):
        if not self or not other:
            return ZERO
        return Homogeneous(convolution(self.coeff, other.coeff), self.scale*other.scale,
                           tuple(sorted(self.poles + other.poles)))

    def fraction(self):
        return RationalFunction(poly_dict(self.coeff),
                                poly_dict(tuple(self.scale*x for x in expand(self.poles))))

    def constant(self):
        if not self:
            return Q(0)
        d = expand(self.poles)
        require(len(self.coeff) == len(d), "Wrong total degree")
        j = next(i for i, c in enumerate(d) if c)
        q = Q(self.coeff[j], self.scale*d[j])
        require(self.fraction() == q, "Residual character dependence after complete summation")
        return q


ZERO, ONE = map(Homogeneous.scalar, (0, 1))


@lru_cache(maxsize=2048)
def power(weight, exponent):
    if exponent == 0:
        return ONE
    a, b = map(Q, weight)
    d = lcm(a.denominator, b.denominator)
    x, y = int(a*d), int(b*d)
    g = gcd(x, y)
    require(g != 0, "Zero character")
    if x < 0 or (x == 0 and y < 0):
        g = -g
    h = (x//g, y//g)
    scale = Q(g, d)**exponent
    return Homogeneous(convolution((scale.numerator,), expand((h,)*max(0, exponent))),
                       scale.denominator, (h,)*max(0, -exponent))
