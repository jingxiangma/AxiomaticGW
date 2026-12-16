"""Unmarked fixed-point vertices for the genus-two canonical search.

The genus marker is shifted by one for each flag. With n flags a single
vertex has exponent n+g-1. At a fixed point we sum over all partitions of
the numbered flags, keeping additive genus markers. Repeated tangent
directions and equal covers retain their full partition multiplicity.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, gcd, lcm, prod

from blowup_localization_check import hodge, require


def submultisets(seq):
    """Choose the retained entries of a sorted tuple, including labelled multiplicity."""
    items = Counter(seq)
    for chosen in product(*(range(n+1) for n in items.values())):
        keep, rest, weight = (), (), 1
        for (v, n), k in zip(items.items(), chosen):
            keep += (v,)*k
            rest += (v,)*(n-k)
            weight *= comb(n, k)
        yield keep, rest, weight


def normalized(v, d):
    if not v or not any(v):
        return (), 1
    k = len(v)
    while not v[k-1]:
        k -= 1
    v = v[:k]
    g = gcd(d, *v)
    if g == 1:
        return tuple(v), d
    return tuple(x//g for x in v), d//g


def polynomial(data):
    d = lcm(*(x.denominator for x in data))
    return normalized([x.numerator*(d//x.denominator) for x in data], d)


ZERO = ((), 1)
ONE = ((1,), 1)


def add(p, q):
    a, b = p[0], q[0]
    if not a:
        return q
    if not b:
        return p
    d = lcm(p[1], q[1])
    x, y = d//p[1], d//q[1]
    if len(a) < len(b):
        a, b, x, y = b, a, y, x
    out = [c*x for c in a]
    for i, c in enumerate(b):
        out[i] += c*y
    return normalized(out, d)


def mul(p, q, bound):
    a, b = p[0], q[0]
    if not a or not b:
        return ZERO
    out = [0]*min(bound+1, len(a)+len(b)-1)
    for i, x in enumerate(a[:bound+1]):
        if x:
            for j, y in enumerate(b[:bound+1-i]):
                if y:
                    out[i+j] += x*y
    return normalized(out, p[1]*q[1])


def scale(p, c):
    if not p[0] or not c:
        return ZERO
    return normalized([v*c.numerator for v in p[0]], p[1]*c.denominator)


def at(p, i):
    return Q(p[0][i], p[1]) if 0 <= i < len(p[0]) else Q(0)


def vertex_functions(local, direction, bound):
    def character(ab):
        return ab[0]*direction[0] + ab[1]*direction[1]

    @lru_cache(None)
    def intersection(g, ls, xs):
        """Sum all flag psi monomials at fixed lambda indices.

        String removes specified zero exponents. Inclusion-exclusion over
        nonempty sets of such positions accounts for each monomial with
        at least one zero once. For all-positive powers, after factoring
        the product, only partitions of excess 0 through 3 can remain.
        """
        n, s = len(xs), sum(xs)
        if not n:
            return Q(0)
        if g == 1 and n == 1 and sum(ls) == 1:
            # The string map to unmarked genus one would be unstable.
            return hodge(1, ls, (0,), local.genus_two)
        total = sum(((-1)**(len(drop)+1)*count*sum(rest)**len(drop)*
                     intersection(g, ls, rest)
                     for rest, drop, count in submultisets(xs) if drop and rest), Q(0))
        excess = 3*g-3-sum(ls)
        if excess < 0:
            return total

        def seed(*larger):
            if len(larger) > n:
                return Q(0)
            return hodge(g, ls, larger+(1,)*(n-len(larger)), local.genus_two)

        if excess == 0:
            extra = seed()
        elif excess == 1:
            extra = s*seed(2)
        elif excess == 2:
            s2 = sum(x*x for x in xs)
            extra = s2*seed(3)+(s*s-s2)/2*seed(2,2)
        else:
            s2, s3 = sum(x*x for x in xs), sum(x**3 for x in xs)
            extra = (s3*seed(4)+(s*s2-s3)*seed(3,2)
                     +(s**3-3*s*s2+2*s3)/6*seed(2,2,2))
        return total+prod(xs)*extra

    @lru_cache(None)
    def vertex(p, xs):
        n = len(xs)
        a, b = (Q(character(w)) for w in local.tangent[p])
        # The same expression gives the one-flag and two-flag conventions.
        factor = (a*b)**(n-1)*prod(xs)
        require(n >= 3 or sum(xs), "Singular unstable denominator")
        weights = [factor*sum(xs)**(n-3)]
        for g in (1,2):
            value = Q(0)
            for i in range(g+1):
                for j in range(i, g+1):
                    k = intersection(g, (i,j), xs)
                    value += (-1)**(i+j)*k*(a**(g-i)*b**(g-j) +
                               (a**(g-j)*b**(g-i) if i != j else 0))
            weights.append(factor*value)
        return polynomial([Q(0)]*(n-1)+weights)

    @lru_cache(None)
    def partitions(p, xs):
        if not xs:
            return ONE
        result = ZERO
        # Specify the block of the first occurrence. Each labelled partition
        # has exactly one such block, even with identical weights.
        for others, rest, count in submultisets(xs[1:]):
            term = mul(vertex(p, xs[:1]+others), partitions(p, rest), bound)
            result = add(result, scale(term, count))
        return result

    return vertex, partitions
