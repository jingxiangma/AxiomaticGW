"""Prepare the 20 signed BP columns for canonical blowup rows.

Coefficients are computed before reading any genus-two candidates. A key
(beta, sector) names a formal genus-two variable, None the constant term.
Primary point placements use exponential generating functions. These are
arithmetic witnesses for checking against Lean, not proofs of the equations.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import permutations, product
import json
from math import factorial, prod

from blowup_pair_graphs import Contractions, codim, primary_table
from check_gkm_inputs import require
from explore_normalized_surface_bp import descendant, primary
from explore_surface_bp import SOURCE, SOURCE_SHA256
from explore_surface_degree_zero import constant_value
from export_surface_genus_zero_tables import bounded, energy, table as rational
from export_surface_genus_one_tables import table as elliptic


@cache
def paper():
    raw = SOURCE.read_bytes()
    require(sha256(raw).hexdigest() == SOURCE_SHA256, "Changed BP data")
    terms = json.loads(raw)["published_terms"]
    require(len(terms) == 20, "Wrong BP paper range")
    return [(t["graph"], Q(*t["coefficient"]) / t["automorphism"]) for t in terms]


def canonical(monomial):
    (kind, g, b, ins), = monomial
    require((kind, g) == ("descendant", 2), "Unexpected BP output")
    special = [x for x, k in ins if k]
    require(all((x, k) == (2, 0) or (x and k == 1) for x, k in ins),
            "Unexpected canonical insertions")
    if not special:
        return b, "N"
    x, = special
    return b, ("H" if x == 1 else "pt" if x == 2 else "E" + str(x-2))


class Columns(Contractions):
    def __init__(self, tag, bound=13):
        super().__init__(tag)
        self.bound = bound
        self.r = len(self.labels)-3
        self.curves = bounded(self.target, bound)
        self.zero = self.curves[0]
        self.deg = {b: energy(self.target, b) for b in self.curves}
        self.inputs = []
        for g, extend in enumerate([rational, elliptic]):
            pinned = primary_table(self.target, g)
            values = extend(self.target, bound) if bound > 12 else pinned
            require(all(values[b] == pinned[b] for b in self.curves if 0 < self.deg[b] <= 12),
                    "Lower genus recurrence disagrees with archive")
            self.inputs.append({b: values[b] for b in self.curves if any(b) and values[b]})

    @cache
    def factors(self, g, flags):
        """Primary factor including k unordered additional point insertions.

        In a psi correction the genus-zero tail has just two fixed marks.
        At k=0 only positive-degree calibration contributes. At k>0
        the tail is stable and comes from pullback through forgetful maps.
        """
        require(g in (0, 1) and len(flags)+2*g >= 2, "Invalid component")
        offset = g-1+len(flags)-sum(map(codim, flags))
        out = []
        if offset >= 0 and len(flags)+offset+2*g > 2:
            marks = tuple((x, 0) for x in flags+(2,)*offset)
            weight = constant_value(("ancestor", g, self.zero, marks), Q)
            if weight:
                out.append((self.zero, weight/factorial(offset)))
        if 0 not in flags:
            for b, value in self.inputs[g].items():
                k = self.deg[b]+offset
                if k >= 0:
                    terms = primary(self.r, g, b, flags+(2,)*k)
                    if terms:
                        c, = terms.values()
                        out.append((b, c*value/factorial(k)))
        return out

    @cache
    def main(self, flags):
        """Direct formal primary or first descendant on a genus-two vertex."""
        offset = 1+len(flags)-sum(codim(x)+k for x, k in flags)
        plain = tuple(x for x, k in flags if not k)
        powers = [x for x, k in flags if k]
        result = []
        for b in self.curves:
            k = self.deg[b]+offset
            if k < 0:
                continue
            labels = plain+(2,)*k
            if powers:
                x, = powers
                terms = descendant(self.r, 2, b, x, labels)
            else:
                terms = primary(self.r, 2, b, labels)
            for m, value in terms.items():
                if value:
                    result.append((canonical(m), value/factorial(k)))
        return result

    @cache
    def lower(self, vertices):
        if not vertices:
            return [(self.zero, Q(1))]
        first, *rest = vertices
        if not rest:
            return self.factors(*first)
        out = defaultdict(Q)
        for a, x in self.factors(*first):
            for b, y in self.lower(tuple(rest)):
                if self.deg[a]+self.deg[b] > self.bound:
                    break
                out[tuple(i+j for i, j in zip(a, b))] += x*y
        return sorted(((b, x) for b, x in out.items() if x), key=lambda p: self.deg[p[0]])

    def pieces(self, graph, labels):
        """Retain all six labelled assignments even with repeated divisors."""
        for order, count in Counter(permutations(labels)).items():
            fixed = [[] for _ in graph["genus"]]
            for x, v, k in zip(order, graph["leg_vertices"], graph["leg_psi"]):
                fixed[v].append((x, k))
            for states in product(self.states, repeat=len(graph["endpoints"])):
                items = [v.copy() for v in fixed]
                for (u, v, _), (a, b), (k, j) in zip(
                        states, graph["endpoints"], graph["half_psi"]):
                    items[a].append((u, k))
                    items[b].append((v, j))
                weight = count*prod(sign for _, _, sign in states)
                main, lower = (), []
                for g, flags in zip(graph["genus"], items):
                    if g == 2:
                        require(not main and sum(k for _, k in flags) <= 1, "Unexpected psi")
                        main = tuple(sorted(flags))
                    else:
                        require(not any(k for _, k in flags), "Lower vertex psi")
                        lower.append((g, tuple(sorted(x for x, _ in flags))))
                yield main, tuple(sorted(lower)), weight
                for x, k in main:
                    if not k:
                        continue
                    rest = tuple(m for m in main if not m[1])
                    for u, v, sign in self.states:
                        tail = (0, tuple(sorted((x, v))))
                        yield (tuple(sorted(rest+((u, 0),))),
                               tuple(sorted(lower+[tail])), -sign*weight)

    def column(self, i, labels):
        graph, scale = paper()[i]
        groups = Counter()
        for main, lower, weight in self.pieces(graph, labels):
            groups[main, lower] += weight
        return self.contract(groups, scale, 1)

    def contract(self, groups, scale, shift):
        """Undo the exponential weights at k = energy(source) - shift."""
        out = defaultdict(lambda: defaultdict(Q))
        for (main, lower), weight in groups.items():
            if not weight:
                continue
            terms = self.lower(lower)
            if not main:
                for b, value in terms:
                    out[b][None] += weight*value
            elif terms:
                for var, x in self.main(main):
                    a = var[0]
                    for b, y in terms:
                        if self.deg[a]+self.deg[b] > self.bound:
                            break
                        out[tuple(i+j for i, j in zip(a, b))][var] += weight*x*y
        return {b: {key: scale*factorial(self.deg[b]-shift)*v
                    for key, v in row.items() if v} for b, row in out.items()
                if self.deg[b] >= shift}
