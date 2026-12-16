"""Explore genus-two canonical values through energy twelve by localization.

Evaluate at one nonsingular rational direction. This is candidate generation.
It does not prove regularity, identify a geometric integral or check Lean.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import factorial, prod

from blowup_localization_check import Localization, require
from blowup_stationary_vertices import vertex_functions, ZERO, ONE, normalized, at, add, mul, scale


def evaluate(h, direction):
    x, y = direction
    a = sum(c*x**(len(h.coeff)-1-i)*y**i for i, c in enumerate(h.coeff))
    b = h.scale*prod(x*i+y*j for i, j in h.poles)
    require(b, "Singular weight direction")
    return Q(a, b)


@lru_cache(None)
def covers(n, start=1):
    if n == 0:
        return [()]
    return [(i,)+tail for i in range(start, n+1) for tail in covers(n-i, i)]


def degrees(costs, bound):
    if not costs:
        yield ()
        return
    for n in range(bound//costs[0]+1):
        for r in degrees(costs[1:], bound-n*costs[0]):
            yield (n,)+r


def exponent(p, n):
    # u = sum (g_v - 1 + val_v), hence 2u - n is the total dilaton factor.
    return normalized([(2*i-n)*x for i, x in enumerate(p[0])], p[1])


class Series:
    def __init__(self, tag, direction, bound, point=0):
        require(type(bound) is int and 1 <= bound <= 12, "Invalid energy bound")
        require(len(direction)==2 and all(type(x) is int for x in direction), "Expected integers")
        self.local = local = Localization(tag)
        self.bound = bound
        self.limit = bound+1
        self.frame = [(uv,b) for uv,d,b in local.edges if d == 1]
        self.costs = [sum(i*j for i,j in zip(b, local.energy)) for uv,b in self.frame]
        self.direction = direction
        self.flags = {(u,v): Q(1, a*direction[0]+b*direction[1])
                      for (u,v),(a,b) in local.weight.items()}
        self.labels = [x for x in local.restrict[0] if x != "unit"]
        self.lifts = [{a: evaluate(r[a],direction) for a in self.labels}
                      for r in local.restrict]
        require(all(not r["pt"] for r in self.lifts[1:]), "Expected the point lift at color zero")
        require(type(point) is int and point in range(len(self.lifts)), "Invalid point lift")
        self.point = point
        euler = prod(u*direction[0]+v*direction[1] for u,v in local.tangent[point])
        if not point:
            require(self.lifts[0]["pt"] == euler, "Bad point restriction")
        else:
            # A different fixed point represents the same ordinary point.
            # Shift the divisor lifts by characters as an additional control.
            self.lifts[0]["pt"] = Q(0)
            self.lifts[point]["pt"] = Q(euler)
            for r in self.lifts:
                for j, label in enumerate(self.labels):
                    if label != "pt":
                        r[label] += direction[0]+j*direction[1]
        self.vertex, self.blocks = vertex_functions(local, direction, self.limit)
        self.options = {}
        for j, (uv,b) in enumerate(self.frame):
            u,v = uv
            max_d = bound//self.costs[j]
            coeff = {d: evaluate(local.edge(uv,d,b),direction)/d for d in range(1,max_d+1)}
            for degree in range(max_d+1):
                choices = []
                for part in covers(degree):
                    edge = prod((coeff[d] for d in part), start=Q(1))
                    edge /= prod(factorial(part.count(d)) for d in set(part))
                    choices.append((part, edge))
                self.options[j,degree] = choices
        self.empty = (ZERO,)*(len(self.labels)+1)

    def energy(self, ds):
        return sum(x*w for x,w in zip(ds,self.costs))

    def disconnected(self, ds):
        """Sum labelled vertex partitions at each color before enforcing connectivity."""
        energy = self.energy(ds)
        total = list(self.empty)
        for choices in product(*(self.options[i,d] for i,d in enumerate(ds))):
            offsets = [[] for r in self.lifts]
            edge = Q(1)
            n = 0
            for ((u,v),_), (part, z) in zip(self.frame, choices):
                edge *= z
                n += len(part)
                for d in part:
                    offsets[u].append(self.flags[u,v]*d)
                    offsets[v].append(self.flags[v,u]*d)
            shift = energy-n
            cap = self.limit-shift
            # Carry the first derivative for a distinguished tau_1 insertion.
            unmarked, marked = ONE, [ZERO]*len(self.labels)
            for p, flags in enumerate(offsets):
                if not flags:
                    continue
                f = self.blocks(p, tuple(sorted(flags)))
                correction = mul(unmarked, exponent(f,len(flags)), cap)
                for j, label in enumerate(self.labels):
                    marked[j] = add(mul(marked[j],f,cap),
                                    scale(correction,self.lifts[p][label]))
                unmarked = mul(unmarked,f,cap)
            for j, f in enumerate([unmarked]+marked):
                total[j] = add(total[j], scale(((0,)*shift+f[0], f[1]), edge))
        return tuple(total)

    def connected(self):
        """Compute F = log Z by energy differentiation, and dF = dZ/Z.

        At degree ds retain u^(energy+g-1) for a connected component.
        Every nonempty component has nonnegative shifted exponent. At
        positive energy Z has no isolated vertices. The only empty term
        is one, so all recursions here refer to strictly smaller energies.
        """
        raw, log = {}, {}
        for ds in sorted(degrees(self.costs,self.bound), key=self.energy):
            e = self.energy(ds)
            if not e:
                continue
            raw[ds] = self.disconnected(ds)
            block = list(raw[ds])
            block[0] = scale(block[0],e)
            for part in product(*(range(k+1) for k in ds)):
                if not any(part) or part == ds:
                    continue
                rest = tuple(x-y for x,y in zip(ds,part))
                previous = log[part]
                base = raw[rest][0]
                for j, z in enumerate(previous):
                    block[j] = add(block[j], scale(mul(z,base,self.limit),-1))
            log[ds] = tuple(block)
            yield ds, (scale(block[0],Q(1,e)), *block[1:])

    def totals(self, selected):
        rows = defaultdict(lambda: defaultdict(Q))
        for ds, data in self.connected():
            e = self.energy(ds)
            beta = tuple(sum(n*b[k] for n,(_,b) in zip(ds,self.frame))
                         for k in range(len(self.local.energy)))
            # By string, one primary point on a vertex contributes the
            # sum of inverse flag weights times the point restriction.
            p = self.point
            a = sum((n*self.flags[p,v if u==p else u]*self.lifts[p]["pt"]
                     for n,((u,v),_) in zip(ds,self.frame) if p in (u,v)), Q(0))
            target = rows[beta]
            for g in ((0,1,2) if (beta,"N") in selected else (0,1)):
                target[("N",g)] += at(data[0],e+g-1)*a**(e+g-1)
            for j, label in enumerate(self.labels,1):
                if (beta,label) not in selected:
                    continue
                m = e-(label == "pt")
                # The m extra points in the dilaton factor all have color p.
                target[label,2] += (at(data[j],e+1) +
                    m*self.lifts[p][label]*at(data[0],e+1))*a**m
        return rows
