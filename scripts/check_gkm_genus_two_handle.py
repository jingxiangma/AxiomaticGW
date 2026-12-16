#!/usr/bin/env python3
"""Compare the seven LoopSquareGysin correspondences on Mbar_1,3 in admcycles.

Run with conda run -n axiomatic-gw-sage python -B scripts/check_gkm_genus_two_handle.py
"""
import os
import tempfile
from importlib.metadata import version
from itertools import combinations
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def connected_pull(graph, value, source):
    return sum((term.to_tautological_class() for term, in graph.boundary_pullback(value).terms),
               source.zero())


def check():
    from admcycles import StableGraph, TautologicalRing, admcycles
    from sage.all import QQ
    from sage.version import version as sage_version

    admcycles.set_online_lookup(False)
    admcycles.set_online_lookup_default(False)
    require(all(not f.go_online for f in (admcycles.generating_indices, admcycles.genstobasis,
                                          admcycles.FZ_conjecture_holds)), "Online lookup active")

    source = TautologicalRing(1, 3)
    rational = TautologicalRing(0, 5)
    old, plus, minus = 1, 2, 3
    outer = StableGraph([1], [[old, plus, minus]], [(plus, minus)])
    double = StableGraph([0], [[old, plus, minus, 4, 5]], [(4, 5)])
    parallel = [StableGraph([0, 1], [[old, r, 4], [e, 5]], [(4, 5)])
                for r, e in ((plus, minus), (minus, plus))]
    normal = -(source.psi(plus) + source.psi(minus))

    def seven(value):
        # The shared component has both possible identifications of the held branches.
        swapped = value.rename_legs({plus: minus, minus: plus}, inplace=False)
        terms = [value * normal, swapped * normal]
        # In the second contraction, the node and retained branch pairs change places.
        double_cut = connected_pull(double, value, rational)
        double_input = double_cut.rename_legs({plus: 4, minus: 5, 4: plus, 5: minus}, inplace=False)
        terms.append(double.boundary_pushforward([double_input]))
        # On the rational component the local slot order is old, retained, gluing.
        # On the elliptic component the slots are retained, gluing. Exchange on each
        # component before the other contraction, for every pair of source placements.
        for right in parallel:
            factors = [(r.to_tautological_class().rename_legs({2: 3, 3: 2}, inplace=False),
                        e.to_tautological_class().rename_legs({1: 2, 2: 1}, inplace=False))
                       for r, e in right.boundary_pullback(value).terms]
            for left in parallel:
                terms.append(sum((left.boundary_pushforward([r, e]) for r, e in factors),
                                 source.zero()))
        return terms

    def direct(value):
        return connected_pull(outer, outer.boundary_pushforward([value]), source)

    print(f"Sage {sage_version}, admcycles {version('admcycles')}")
    for degree in range(3):
        generators = source.generators(degree)
        for index, value in enumerate(generators):
            expected = sum(seven(value), source.zero()).vector(degree + 1)
            actual = direct(value).vector(degree + 1)
            require(actual == expected,
                    f"Degree {degree}, generator {index}, raw discrepancy {actual - expected}")
        print(f"Degree {degree}: all {len(generators)} raw inputs agree coefficient by coefficient")

    # Sensitivity controls compare the individual correspondences, so a check
    # cannot be satisfied by simply forgetting the branch permutation. The plus
    # cotangent survives when its source branch lies on the elliptic component.
    psi = source.psi(plus)
    shared_id, shared_swap, double_other, *transverse = seven(psi)
    require(shared_id.vector(2) != shared_swap.vector(2), "Shared branch exchange invisible")
    double_same = double.boundary_pushforward([connected_pull(double, psi, rational)])
    require(double_other.vector(2) != double_same.vector(2), "Double pair exchange invisible")
    require(transverse[0].vector(2).is_zero() and transverse[1].vector(2).is_zero(),
            "A rational three-point cotangent should vanish")
    require(not transverse[2].vector(2).is_zero()
            and transverse[2].vector(2) != transverse[3].vector(2),
            "The two ordered output placements must distinguish the surviving elliptic insertion")
    parallel_same = sum((parallel[0].boundary_pushforward([r.to_tautological_class(),
                                                           e.to_tautological_class()])
                         for r, e in parallel[1].boundary_pullback(psi).terms), source.zero())
    require(transverse[2].vector(2) != parallel_same.vector(2), "Component branch exchange invisible")

    # The Picard relation is an equality after passing to the tautological quotient.
    # Pulling the elliptic separating term back from the two-branch base places
    # both flags on the rational component, with any subset of the original marks.
    for count in range(3):
        marks = tuple(range(1, count + 1))
        branches = (count + 1, count + 2)
        norm = TautologicalRing(1, count + 2)
        handle = StableGraph([1], [[*marks, *branches]], [branches])
        actual = connected_pull(handle, handle.boundary_pushforward(), norm)
        tails = sum((norm.separable_boundary_divisor(0, (*branches, *subset))
                     for k in range(count + 1) for subset in combinations(marks, k)), norm.zero())
        predicted = QQ(5)/6 * norm.irreducible_boundary_divisor() - 4 * tails
        reduced = actual.basis_vector(1)
        require(not reduced.is_zero() and predicted.basis_vector(1) == reduced,
                f"Picard pullback at {count} old marks disagreed with direct gluing")
        if count == 1:
            for test, value in ((norm.psi(old)**2, QQ(2)/3), (norm.psi(plus)**2, QQ(5)/6),
                                (norm.psi(plus)*norm.psi(minus), QQ(5)/3)):
                require((predicted * test).evaluate() == (actual * test).evaluate() == value,
                        "The elliptic Picard cotangent pairing changed")
        print(f"Picard reduction: {count} old markings, {2**count} separating terms")

    # Compare the two independent integrals in the top dimension of Mbar_2,1.
    # Degrees one and one on the source give degree four after both gluings.
    held = outer.boundary_pushforward([psi])
    restriction = sum(seven(psi), source.zero())
    pairings = (("old", source.psi(old), QQ(5)/3), ("plus", psi, QQ(7)/4),
                ("minus", source.psi(minus), QQ(7)/4), ("kappa_1", source.kappa(1), QQ(7)/3))
    for name, other, expected in pairings:
        ambient_product = held * outer.boundary_pushforward([other])
        restricted_product = restriction * other
        projected = outer.boundary_pushforward([restricted_product])
        require(ambient_product.vector(4) == projected.vector(4),
                f"Projected product with {name} disagreed in the raw strata algebra")
        ambient_degree = ambient_product.evaluate()
        source_degree = restricted_product.evaluate()
        require(ambient_degree == source_degree == expected, f"Cross-pairing with {name} disagreed")
        print(f"psi(plus) against {name}: {source_degree}")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="gw-genus-two-handle-") as directory:
        for key in ("DOT_SAGE", "ADMCYCLES_CACHE_DIR", "MPLCONFIGDIR", "XDG_CACHE_HOME"):
            cache = Path(directory) / key
            cache.mkdir()
            os.environ[key] = str(cache)
        (Path(os.environ["DOT_SAGE"]) / "admcycles").mkdir()
        check()
