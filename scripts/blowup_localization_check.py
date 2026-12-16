"""Explore the two blowup windows via exact localization, with no ancestor inputs.

Use the v1 archived GKM frames and admcycles Hodge seeds. This is a
supplementary check of graph sums and does not establish Lean acceptance.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json
from math import factorial, prod
from pathlib import Path

from blowup_character_sum import Homogeneous, ONE, ZERO, power
from check_gkm_inputs import check_target, require, unique_object
from gkm_hodge_reduction import SEEDS, reduction

ENV = Path(__file__).resolve().parents[1] / "environments"
PINS = {
    "gkm-inputs-osx-arm64": "062a32a9919fa5ddf806c353f5bb56256ca5dca31d170c246b9bfa39c3b11376",
    "gkm-hodge-reduction-exceptional-pair":
        "a87dc2c8713ddaec0962794010b4c0fe42a3d8a8c038144852e248235d3761e4",
}
TARGET = {"X1": (1, [1, 2], [[0, 1], [1, -1]]),
          "X2": (2, [1, 1, 1], [[0, 0, 1], [1, 0, -1], [0, 1, -1]])}


def pinned(name):
    data = (ENV / (name+".json")).read_bytes()
    require(sha256(data).hexdigest() == PINS[name], "Changed input " + name)
    return json.loads(data, object_pairs_hook=unique_object)


def allocations(total, slots):
    if slots == 1:
        yield (total,)
    else:
        for a in range(total+1):
            for rest in allocations(total-a, slots-1):
                yield (a,) + rest


def partitions(items):
    """Each nonempty block is a vertex over this fixed point."""
    if not items:
        yield ()
        return
    for part in partitions(items[1:]):
        yield ((items[0],),) + part
        for i, block in enumerate(part):
            yield part[:i] + ((items[0],)+block,) + part[i+1:]


def edge_sets(edges, beta, start=0):
    if not any(beta):
        yield ()
        return
    for i in range(start, len(edges)):
        e = edges[i]
        if e[1] > min(n//k for n, k in zip(beta, e[2]) if k):
            continue
        rest = tuple(n-e[1]*k for n, k in zip(beta, e[2]))
        for more in edge_sets(edges, rest, i):
            yield (e,)+more


def profiles(edges):
    """Sum over partitions of temporarily numbered edge occurrences.

    The endpoints have distinct target colors. Once edges are numbered, a
    connected positive-class graph has no additional vertex stabilizer.
    Quotient equal edges by factorials, including the parallel-edge action.
    Group profiles only after connectivity and genus have been checked.
    """
    ends = defaultdict(list)
    for i, ((u, v), d, _) in enumerate(edges):
        ends[u].append((i, v, d))
        ends[v].append((i, u, d))
    groups = Counter()
    for blocks in product(*(partitions(items) for items in ends.values())):
        vertices = [(p, block) for p, sub in zip(ends, blocks) for block in sub]
        genus = 2 - (len(edges) - len(vertices) + 1)
        if not 0 <= genus <= 2:
            continue
        # Reachability on edge indices via vertices with a common endpoint.
        connected = {0}
        for _ in vertices:
            for _, block in vertices:
                ids = {t[0] for t in block}
                if ids & connected:
                    connected.update(ids)
        if len(connected) != len(edges):
            continue
        for gs in allocations(genus, len(vertices)):
            signature = tuple(sorted((p, g, tuple(sorted((v, d) for _, v, d in block)))
                                     for g, (p, block) in zip(gs, vertices)))
            groups[signature] += 1
    order = prod(factorial(n) for n in Counter(edges).values()) * prod(e[1] for e in edges)
    for signature, count in groups.items():
        yield signature, Q(count, order)


@lru_cache(maxsize=512)
def genus_one(lambdas, psi):
    if sum(lambdas) + sum(psi) != len(psi) or sum(lambdas) > 1:
        return Q(0)
    if len(psi) == 1:
        return Q(1, 24)
    if psi[0] == 0:
        return sum((genus_one(lambdas, tuple(sorted(psi[1:i] + (a-1,) + psi[i+1:])))
                    for i, a in enumerate(psi) if i and a), Q(0))
    return Q(factorial(len(psi)-1), 24)


def hodge(g, lambdas, psi, genus_two):
    if g == 0:
        return Q(factorial(len(psi)-3), prod(factorial(a) for a in psi))
    if g == 1:
        return genus_one(tuple(sorted(lambdas)), tuple(sorted(psi)))
    return genus_two(lambdas, psi)


def plus(u, v, c=1):
    return (u[0]+c*v[0], u[1]+c*v[1])


class Localization:
    def __init__(self, tag):
        i, self.energy, lattice = TARGET[tag]
        packet = pinned("gkm-inputs-osx-arm64")
        frame = packet["targets"][i]
        check_target(frame, tag, i, self.energy, lattice)
        ledger = pinned("gkm-hodge-reduction-exceptional-pair")
        require(ledger["source"] == packet["source"] and ledger["environment"] == packet["environment"],
                "Different seed provenance")
        seeds = {(tuple(r["lambda"]), tuple(r["psi"])): Q(*r["value"]) for r in ledger["seeds"]}
        require(set(seeds) == set(SEEDS), "Missing Hodge input")
        self.genus_two = reduction(seeds)
        self.tag = tag
        self.tangent = [tuple(map(tuple, x)) for x in frame["tangent_characters"]]
        self.restrict = [dict(zip(frame["basis"], map(Homogeneous.restriction, row)))
                         for row in frame["basis_to_fixedpoint"]]
        self.weight, self.normal, self.edges = {}, {}, []
        for e in frame["edges"]:
            u, v = e["source"], e["target"]
            self.weight[u, v] = tuple(e["weight"])
            self.weight[v, u] = tuple(-x for x in e["weight"])
            (normal,) = e["normal_bundles"]
            self.normal[u, v] = (normal[0], normal[2])
            cls = tuple(e["class"])
            energy = sum(w*x for w, x in zip(self.energy, cls))
            for d in range(1, 4//energy + 1):
                self.edges.append(((u, v), d, cls))
        self.edge = lru_cache(maxsize=64)(self._edge)
        self.vertex = lru_cache(maxsize=2048)(self._vertex)

    def flag(self, u, v, d):
        return tuple(Q(a, d) for a in self.weight[u, v])

    def _edge(self, uv, d, cls):
        u, v = uv
        neighbor, normal = self.normal[uv]
        tangent = self.flag(u, v, d)
        w = self.weight[u, neighbor]
        e = power(tangent, -2*d)*Homogeneous.scalar(Q((-1)**d, factorial(d)**2))
        if normal >= 0:
            for j in range(d*normal+1):
                e = e*power(plus(w, tangent, -j), -1)
        else:
            for j in range(1, -d*normal):
                e = e*power(plus(w, tangent, j), 1)
        return e

    def _vertex(self, node, psi):
        p, g, incident = node
        flags = [self.flag(p, v, d) for v, d in incident]
        val, n = len(flags), len(flags)+len(psi)
        a, b = self.tangent[p]
        if g == 0 and n < 3:
            if n == 1:
                return power(flags[0], 1)
            if val == 1:
                return power(tuple(-x for x in flags[0]), psi[0])
            return power(a, 1)*power(b, 1)*power(plus(*flags), -1)
        remaining = 3*g-3+n-sum(psi)
        if remaining < 0:
            return ZERO
        result = ZERO
        for i, j in product(range(g+1), repeat=2):
            if i+j > remaining:
                continue
            # Combine tangent normalization with the two Hodge factors.
            base = power(a, val+g-1-i)*power(b, val+g-1-j)
            for indices in allocations(remaining-i-j, val):
                z = hodge(g, (i,j), psi+indices, self.genus_two)
                if not z:
                    continue
                term = base*Homogeneous.scalar((-1)**(i+j)*z)
                for weight, k in zip(flags, indices):
                    term = term*power(weight, -k-1)
                result = result+term
        return result

    def graphs(self, beta):
        require(len(beta) == len(self.energy) and all(type(x) is int and x >= 0 for x in beta)
                and 0 < sum(x*y for x, y in zip(beta, self.energy)) <= 4, "Outside the window")
        for edges in edge_sets(self.edges, beta):
            coefficient = prod((self.edge(*e) for e in edges), start=ONE)
            for nodes, mult in profiles(edges):
                yield nodes, coefficient*Homogeneous.scalar(mult)

    def evaluate(self, beta, requests):
        """Evaluate each ordered tuple of (basis, psi) by fixed-point summation."""
        requests = list(requests)
        require(requests and len(set(requests)) == len(requests), "Empty or duplicate request")
        by_power = defaultdict(list)
        for marks in requests:
            require(len(marks) in (1, 2), "Expected one or two marks")
            require(all(a in self.restrict[0] and type(k) is int and k >= 0 for a, k in marks),
                    "Invalid marked insertion")
            by_power[tuple(k for _, k in marks)].append(marks)
        totals = {marks: ZERO for marks in requests}
        graph_count = 0
        for nodes, edge in self.graphs(beta):
            graph_count += 1
            for powers, keys in by_power.items():
                for placement in product(range(len(nodes)), repeat=len(powers)):
                    values = edge
                    for j, node in enumerate(nodes):
                        psi = tuple(x for i, x in enumerate(powers) if placement[i] == j)
                        values = values*self.vertex(node, psi)
                        if not values:
                            break
                    if not values:
                        continue
                    for marks in keys:
                        term = values
                        for j, (a, _) in zip(placement, marks):
                            term = term*self.restrict[nodes[j][0]][a]
                            if not term:
                                break
                        if term:
                            totals[marks] = totals[marks]+term
        if not graph_count:
            # The pinned exceptional orbits are 1--2 and 3--4. When L = 0,
            # no other orbit can occur, so mixed exceptional support is disconnected.
            require(self.tag == "X2" and beta[2] == 0 and beta[0] and beta[1],
                    "Unexpected empty localization sum")
            orbits = {(e[0], e[2]) for e in self.edges if e[2][2] == 0}
            require(orbits == {((1, 2), (1, 0, 0)), ((3, 4), (0, 1, 0))},
                    "Unexpected exceptional support")
        return totals, graph_count
