#!/usr/bin/env python3
"""Check the raw top volumes used by the two quadratic GKM unit calculations.

Run with conda run -n axiomatic-gw-sage python -B scripts/check_gkm_quadratic_unit.py
"""
import os
import tempfile
from importlib.metadata import version
from itertools import combinations
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def smooth(ring, labels):
    """Smooth columns in the order kappa_2, kappa_1^2, mixed, squares, pairs."""
    yield "kappa_2", ring.kappa(2)
    yield "kappa_1^2", ring.kappa(1) ** 2
    for i in labels:
        yield f"kappa_1 psi_{i}", ring.kappa(1) * ring.psi(i)
    for i in labels:
        yield f"psi_{i}^2", ring.psi(i) ** 2
    for i, j in combinations(labels, 2):
        yield f"psi_{i} psi_{j}", ring.psi(i) * ring.psi(j)


def decorations(ring, slots):
    yield "kappa_1", ring.kappa(1)
    for i, label in enumerate(slots, 1):
        yield f"psi_{label}", ring.psi(i)


def bridge(graph, left, right, left_slots, right_slots):
    """Both sides include the attaching flag, listed first in local coordinates."""
    require(graph.automorphism_number() == 1, "Unexpected labelled bridge symmetry")
    for name, x in decorations(left, left_slots):
        yield f"main {name}", graph.boundary_pushforward([x, right.one()])
    for name, x in decorations(right, right_slots):
        yield f"tail {name}", graph.boundary_pushforward([left.one(), x])


def five_point(StableGraph, TautologicalRing):
    labels = range(1, 6)
    yield from smooth(TautologicalRing(0, 5), labels)
    main, tail = TautologicalRing(0, 4), TautologicalRing(0, 3)
    for pair in combinations(labels, 2):
        old = [i for i in labels if i not in pair]
        graph = StableGraph([0, 0], [[6, *old], [7, *pair]], [(6, 7)])
        for name, x in bridge(graph, main, tail, ["node", *old], ["node", *pair]):
            yield f"bridge {pair} {name}", x

    # Choose the centre, then the partner of the smallest remaining mark.
    # This enumerates unordered pairs of outer vertices once each.
    for centre in labels:
        first, *others = [i for i in labels if i != centre]
        for partner in others:
            rest = [i for i in others if i != partner]
            graph = StableGraph([0, 0, 0], [[centre, 6, 8], [first, partner, 7], [*rest, 9]],
                                [(6, 7), (8, 9)])
            require(graph.automorphism_number() == 1, "Unexpected labelled tree symmetry")
            yield f"tree {centre} ({first}, {partner})", graph.boundary_pushforward()


def elliptic_pair(StableGraph, TautologicalRing):
    """Follow EllipticPairTopFrame.columns with one orbit of loop flag decorations."""
    yield from smooth(TautologicalRing(1, 2), (1, 2))
    loop = StableGraph([0], [[1, 2, 3, 4]], [(3, 4)])
    require(loop.automorphism_number() == 2, "Unexpected ordered loop symmetry")
    four = TautologicalRing(0, 4)
    for name, x in decorations(four, [1, 2, "flag"]):
        pushed = loop.boundary_pushforward([x])
        if name == "psi_flag":
            other = loop.boundary_pushforward([four.psi(4)])
            require(pushed.vector(2) == other.vector(2), "Loop flags differ as raw strata")
        yield f"loop {name}", pushed

    split = StableGraph([1, 0], [[3], [4, 1, 2]], [(3, 4)])
    yield from bridge(split, TautologicalRing(1, 1), TautologicalRing(0, 3),
                      ["node"], ["node", 1, 2])
    for name, legs in (("loop on bridge", [[3, 4, 5], [1, 2, 6]]),
                       ("parallel edges", [[1, 3, 5], [2, 4, 6]])):
        graph = StableGraph([0, 0], legs, [(3, 4), (5, 6)])
        require(graph.automorphism_number() == 2, f"Unexpected symmetry of {name}")
        yield name, graph.boundary_pushforward()


def verify(space, rows, expected):
    """Evaluate every ambient class before any graph automorphism denominator."""
    seen = set()
    coordinates = set()
    zeros = 0
    dimension = len(expected) - expected.count(0)
    for (name, x), target in zip(rows, expected, strict=True):
        require(name not in seen, f"{space} duplicate {name}")
        seen.add(name)
        value = x.evaluate()
        require(value == target, f"{space} {name} evaluated to {value}, expected {target}")
        if not value:
            zeros += 1
            continue
        # admcycles drops decorations above vertex dimension from its raw frame.
        # Each surviving pushforward must give a different generator with weight one.
        raw = x.vector(2)
        require(len(raw) == dimension and list(raw.dict().values()) == [1],
                f"{space} {name} is not a single unscaled top stratum")
        coordinates.update(raw.dict())
    require(len(coordinates) == dimension, f"{space} incomplete raw stratum coverage")
    print(f"{space} verified {len(seen)} raw top volumes, including {zeros} zeros")


def check():
    from admcycles import StableGraph, TautologicalRing, admcycles
    from sage.all import QQ
    from sage.version import version as sage_version

    admcycles.set_online_lookup(False)
    admcycles.set_online_lookup_default(False)
    require(all(not f.go_online for f in (admcycles.generating_indices, admcycles.genstobasis,
                                          admcycles.FZ_conjecture_holds)), "Online lookup active")
    print(f"Sage {sage_version}, admcycles {version('admcycles')}")
    # GiventalFivePointTopIntegral.weight omits the four zero tail terms per split.
    smooth_volumes = [1, 5] + [3] * 5 + [1] * 5 + [2] * 10
    split_volumes = [1] * 5 + [0] * 4
    verify("Mbar_0,5", five_point(StableGraph, TautologicalRing),
           smooth_volumes + split_volumes * 10 + [1] * 15)
    # EllipticPairTopVolumes.volume, scaled by 24 for exact comparison.
    numerators = [1, 3, 2, 2, 1, 1, 1, 24, 24, 24, 24, 1, 1, 0, 0, 0, 0, 24, 24]
    verify("Mbar_1,2", elliptic_pair(StableGraph, TautologicalRing),
           [QQ(x) / 24 for x in numerators])

    # The primary class comparison needs an extra test beyond the two old cotangents.
    curve = TautologicalRing(1, 2)
    tail = StableGraph([1, 0], [[3], [4, 1, 2]], [(3, 4)]).boundary_pushforward()
    require(all((tail * curve.psi(i)).evaluate() == 0 for i in (1, 2)),
            "Unexpected marked cotangent on the trivalent rational tail")
    require((tail * tail).evaluate() == -QQ(1) / 24, "Incorrect rational tail self-intersection")
    print("Mbar_1,2 rational tail has zero cotangent moments and self-intersection -1/24")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="gw-quadratic-unit-") as directory:
        for key in ("DOT_SAGE", "ADMCYCLES_CACHE_DIR", "MPLCONFIGDIR", "XDG_CACHE_HOME"):
            cache = Path(directory) / key
            cache.mkdir()
            os.environ[key] = str(cache)
        (Path(os.environ["DOT_SAGE"]) / "admcycles").mkdir()
        check()
