"""Prepare H equations in the original order of the 815 L24 frame positions."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import product
import json
from math import prod
from pathlib import Path
import sys

from blowup_bp_columns import Columns
from blowup_canonical_requests import rows
from check_gkm_inputs import require
from explore_surface_l24 import SOURCE, SOURCE_SHA256
from export_l24_corrections import FRAME_IDS
from prepare_blowup_bp import finish, save


FRAME = "f846b464d9535d478523b9c9a5c6cde3e0c5b5d40d11a18798a530448a185f96"


@cache
def frame():
    raw = SOURCE.read_bytes()
    require(sha256(raw).hexdigest() == SOURCE_SHA256, "Changed L24 relation")
    require(sha256(str(FRAME_IDS).encode()).hexdigest() == FRAME, "Changed Lean column order")
    data = json.loads(raw)
    weights = {i: Q(*pair) for i, pair in data["full"]}
    require(len(weights) == 721 and set(weights) <= set(FRAME_IDS), "Wrong L24 support")
    return [(data["graphs"][i], weights.get(i, Q(0))) for i in FRAME_IDS]


class Hyperplane(Columns):
    @cache
    def expansion(self, g, flags):
        """Expand the original vertex psi before distributing additional points.

        The pullback of the boundary on the original markings distributes
        forgotten points freely. No further tail correction belongs here.
        """
        plain = tuple(x for x, k in flags if k == 0)
        if len(plain) == len(flags):
            return [(((g, plain),), Q(1))]
        x, = [x for x, k in flags if k == 1]
        # In genus zero reserve two fixed occurrences on the opposite side.
        movable = len(plain) if g else len(plain)-2
        terms = Counter()
        for u, v, sign in self.states:
            if g == 1:
                loop = (0, tuple(sorted(plain+(x, u, v))))
                terms[(loop,)] += Q(sign, 24)
            for mask in range(1, 1 << movable):
                a = tuple(y for j, y in enumerate(plain) if mask & (1 << j))
                b = tuple(y for j, y in enumerate(plain) if not mask & (1 << j))
                left = (0, tuple(sorted(a+(x, u))))
                right = (g, tuple(sorted(b+(v,))))
                terms[tuple(sorted((left, right)))] += sign
        return [(t, w) for t, w in terms.items() if w]

    def graph_groups(self, graph):
        require(not any(any(k) for k in graph["kappa"]), "Unexpected kappa")
        # The HEEE labelling is ordered. The relation already carries its
        # marking multiplicities, so there is no extra permutation sum.
        fixed = [[] for _ in graph["genus"]]
        for x, v, p in zip((1, 3, 3, 3), graph["leg_vertices"], graph["leg_psi"]):
            fixed[v].append((x, p))
        groups = Counter()
        for states in product(self.states, repeat=len(graph["endpoints"])):
            slots = [v.copy() for v in fixed]
            for (u, v, _), (a, b), (p, q) in zip(
                    states, graph["endpoints"], graph["half_psi"]):
                slots[a].append((u, p))
                slots[b].append((v, q))
            weight = prod(s for _, _, s in states)
            main, factors = (), []
            for g, flags in zip(graph["genus"], slots):
                flags = tuple(sorted(flags))
                if g == 2:
                    main = flags
                else:
                    factors.append(self.expansion(g, flags))
            for parts in product(*factors):
                lower = tuple(sorted(t for terms, _ in parts for t in terms))
                if any(not self.factors(*t) for t in lower):
                    continue
                sign = weight*prod(w for _, w in parts)
                groups[main, lower] += sign
                # If the lone psi is on the genus-two vertex, normalize
                # its descendant and subtract all corresponding tails.
                for x, p in main:
                    if not p:
                        continue
                    rest = tuple(m for m in main if not m[1])
                    for u, v, s in self.states:
                        tail = (0, tuple(sorted((x, v))))
                        groups[tuple(sorted(rest+((u, 0),))), tuple(sorted(lower+(tail,)))] -= s*sign
        return groups

    def position(self, j):
        graph, scale = frame()[j]
        if not scale:
            return {}
        return self.contract(self.graph_groups(graph), scale, 2)


def requests(tag):
    for i, r in enumerate(rows(tag)):
        if r["route"] == "new" and r["sector"] == "H":
            b = tuple(r["query"]["class"])
            yield i, r["query"], (b, "H"), (b[0]+1, *b[1:]), {"HEEE": Q(1)}, Q(-1)


def packet(tag, folder):
    plan = list(requests(tag))
    require(len(plan) == {"X1": 34, "X2": 360}[tag], "Wrong L24 assignment")
    c = Hyperplane(tag)
    equations = {r[0]: defaultdict(dict) for r in plan}
    for j in range(len(frame())):
        column = c.position(j)
        for i, _, _, source, _, _ in plan:
            for key, coeff in column.get(source, {}).items():
                equations[i][key][j] = coeff
    result = finish(c, folder, plan, equations, len(frame()), "l24", SOURCE_SHA256)
    result["frame_sha256"] = FRAME
    return result


if __name__ == "__main__":
    folder = Path(sys.argv[2])
    save(packet(sys.argv[1], folder), folder, "l24")
