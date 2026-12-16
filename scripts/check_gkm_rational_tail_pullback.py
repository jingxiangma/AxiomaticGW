#!/usr/bin/env python3
"""Check GKM separating and handle boundary restrictions in offline admcycles.

Run with conda run -n axiomatic-gw-sage python -B scripts/check_gkm_rational_tail_pullback.py
"""
import os
import tempfile
from collections import Counter
from importlib.metadata import version
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def raw_tensor(summands):
    """Coefficients in pairs of decorated-stratum generators, before tautological reduction."""
    coefficients = Counter()
    for left, right in summands:
        for d in left.degree_list():
            for e in right.degree_list():
                for i, a in left.vector(d).dict().items():
                    for j, b in right.vector(e).dict().items():
                        coefficients[d, i, e, j] += a * b
    return {key: value for key, value in coefficients.items() if value}


def check_dimension_two(StableGraph, TautologicalRing, QQ):
    """Compare each labelled column in the two dimension-two separating calculations."""
    for genus, old, tail in ((0, [3, 1, 2], [5, 4]), (1, [], [2, 1])):
        n = len(old) + 2
        ambient = TautologicalRing(genus, n)
        main = TautologicalRing(genus, len(old) + 1)
        twig = TautologicalRing(0, 3)
        # The flag on the main side comes first. On the trivalent side it comes last.
        cut = StableGraph([genus, 0], [[n + 1, *old], [*tail, n + 2]], [(n + 1, n + 2)])
        require(cut.automorphism_number() == 1, "Unexpected symmetry of the labelled split")
        degree = QQ(1) if genus == 0 else QQ(1) / 24
        rows = [
            ("fundamental", ambient.one(), [(main.one(), twig.one())], None),
            ("kappa_1", ambient.kappa(1),
             [(main.kappa(1), twig.one()), (main.one(), twig.kappa(1))], degree),
            ("self", cut.boundary_pushforward(),
             [(-main.psi(1), twig.one()), (main.one(), -twig.psi(3))], -degree),
        ]
        for slot, i in enumerate(old, start=2):
            rows.append((f"psi_{i}", ambient.psi(i), [(main.psi(slot), twig.one())], degree))
            nested = ambient.separable_boundary_divisor(0, (*tail, i))
            inner = main.separable_boundary_divisor(0, (1, slot))
            rows.append((f"nested_{i}", nested, [(inner, twig.one())], degree))
            for j in tail:
                crossed = ambient.separable_boundary_divisor(0, (i, j))
                rows.append((f"crossed_{i}_{j}", crossed, [], 0))
        for slot, j in enumerate(tail, start=1):
            rows.append((f"psi_{j}", ambient.psi(j), [(main.one(), twig.psi(slot))], 0))
        if genus == 1:
            # Compare the raw ordered loop, before the graph sum divides by two.
            rows.append(("raw loop", ambient.irreducible_boundary_divisor(),
                         [(main.irreducible_boundary_divisor(), twig.one())], 1))

        for name, source, expected, integral in rows:
            pull = cut.boundary_pullback(source)
            actual = [(x.to_tautological_class(), y.to_tautological_class()) for x, y in pull.terms]
            label = f"Mbar_{genus},{n} {name}"
            require(raw_tensor(actual) == raw_tensor(expected), f"{label}: wrong labelled pullback")
            if integral is not None:
                value = sum(x.evaluate() * y.evaluate() for x, y in actual)
                require(value == integral, f"{label}: integral {value}, expected {integral}")
        print(f"Mbar_{genus},{n}: checked all {len(rows)} columns through divisor degree")


def check():
    from admcycles import StableGraph, TautologicalRing, admcycles
    from sage.all import QQ
    from sage.version import version as sage_version

    admcycles.set_online_lookup(False)
    admcycles.set_online_lookup_default(False)
    require(all(not f.go_online for f in (admcycles.generating_indices, admcycles.genstobasis,
                                          admcycles.FZ_conjecture_holds)), "Online lookup active")
    print(f"Sage {sage_version}, admcycles {version('admcycles')}")

    check_dimension_two(StableGraph, TautologicalRing, QQ)

    def edge(genera, left, right):
        n = len(left) + len(right)
        return StableGraph(list(genera), [[n + 1, *left], [*right, n + 2]], [(n + 1, n + 2)])

    def restriction(genera, left, right, tail):
        graph = edge(genera, left, right)
        main = sorted(set(left + right) - set(tail))
        divisor = edge((sum(genera), 0), main, tail)
        require(graph.automorphism_number() == divisor.automorphism_number() == 1,
                "Labelled separating graph has unexpected automorphisms")
        return graph.boundary_pullback(divisor.boundary_pushforward())

    for name, genera, left, right, tail in (
        ("two trivalent rational sides", (0, 0), [1, 3], [4, 2], [2, 1]),
        ("rational/elliptic, no outside right mark", (0, 1), [1, 3], [2], [2, 1]),
        ("elliptic/rational, no outside left mark", (1, 0), [2], [1, 3], [2, 1]),
        ("two elliptic sides, all five marks in tail", (1, 1), [5, 1, 3], [4, 2], [3, 2, 5, 1, 4]),
    ):
        pulled = restriction(genera, left, right, tail)
        require(not pulled.terms, f"{name}: unexpected common refinement")
        print(f"{name}: no raw common refinements")

    # Both partitions meet in all four corners. A surviving ambient pairing
    # checks that the decorated source itself has not vanished.
    source = edge((0, 0), [3, 1, 2], [6, 4, 5])
    crossed = edge((0, 0), [5, 1, 4], [3, 6, 2])
    vertex = TautologicalRing(0, 4)
    decorated = source.boundary_pushforward([vertex.psi(1), vertex.one()])
    old_pairing = (decorated * TautologicalRing(0, 6).psi(4)).evaluate()
    require(old_pairing == 1, f"Crossed separating source paired to {old_pairing}")
    require(not crossed.boundary_pullback(decorated).terms, "Decorated crossed refinements survived")
    print(f"Mbar_0,6: decorated separating source pairs to {old_pairing}, crossed pullback has no terms")

    # A whole rational side lies inside the tail. On the other factor of Mbar_0,4,
    # the surviving boundary groups old marking 3 with the new node marking.
    for side in (0, 1):
        groups = [[1, 2], [5, 3, 4]]
        if side == 1:
            groups.reverse()
        pulled = restriction((0, 0), *groups, [2, 3, 1])
        factors = pulled.factors()
        other = 1 - side
        expected = [ring.one() for ring in factors]
        # edge() puts the gluing flag first on the left and last on the right.
        old, node = (3, 1) if other == 0 else (2, 4)
        expected[other] = factors[other].separable_boundary_divisor(0, (old, node))
        actual = [(x.to_tautological_class(), y.to_tautological_class()) for x, y in pulled.terms]
        require(raw_tensor(actual) == raw_tensor([expected]), "Incorrect nested refinement")
        require(sum(x.evaluate() * y.evaluate() for x, y in actual) == 1, "Wrong nested degree")
        print(f"nested rational side {side + 1}: one transverse divisor, integral +1")

    def self_intersection(name, genera, legs, flags, decorations, expected_degree):
        graph = StableGraph(genera, legs, [flags])
        require(graph.automorphism_number() == 1, f"{name}: separating multiplicity")
        divisor = graph.boundary_pushforward()
        pulled = graph.boundary_pullback(divisor)
        left, right = pulled.factors()
        i, j = (marks.index(flag) + 1 for marks, flag in zip(legs, flags))
        normal = [(-left.psi(i), right.one()), (left.one(), -right.psi(j))]
        actual = [(x.to_tautological_class(), y.to_tautological_class()) for x, y in pulled.terms]
        require(raw_tensor(actual) == raw_tensor(normal), f"{name}: wrong raw node coefficients")
        for a, b in decorations(left, right):
            decorated = graph.boundary_pushforward([a, b])
            pull = graph.boundary_pullback(decorated)
            actual = [(x.to_tautological_class(), y.to_tautological_class()) for x, y in pull.terms]
            expected_source = [(x * a, y * b) for x, y in normal]
            require(raw_tensor(actual) == raw_tensor(expected_source),
                    f"{name}: decorated pullback on the ordered source has incorrect coefficients")
            product = divisor * decorated
            expected = sum((graph.boundary_pushforward([x * a, y * b]) for x, y in normal),
                           product.parent().zero())
            require((product - expected).simplify().is_empty(), f"{name}: wrong raw decorated product")
            degree = product.evaluate()
            require(degree == expected_degree, f"{name}: signed degree {degree}")
        print(f"{name}: node slots ({i}, {j}), both coefficients -1, decorated degrees {expected_degree}")

    self_intersection("Mbar_0,6", [0, 0], [[5, 7, 1, 3], [4, 2, 8, 6]], (7, 8),
                      lambda l, r: [(l.psi(1), r.one()), (l.one(), r.psi(4)), (l.kappa(1), r.one())], -1)
    self_intersection("Mbar_1,4", [1, 0], [[5, 2], [3, 1, 6, 4]], (5, 6),
                      lambda l, r: [(l.psi(2) ** 2, r.one()), (l.psi(2), r.psi(1)),
                                    (l.psi(2), r.kappa(1))], -QQ(1) / 24)

    # Order the four old labels and both handle flags nonconsecutively. The
    # one-vertex normalization uses local slots in this list for all insertions.
    legs = [6, 1, 3, 5, 4, 2]
    plus, minus = 5, 6
    handle = StableGraph([0], [legs], [(plus, minus)])
    require(handle.automorphism_number() == 2, "Unexpected elliptic handle symmetry")
    normalized = TautologicalRing(0, 6)
    psi_plus = normalized.psi(legs.index(plus) + 1)
    decorated = handle.boundary_pushforward([psi_plus])
    pulled = handle.boundary_pullback(decorated)
    source_class = sum((term.to_tautological_class() for term, in pulled.terms), normalized.zero())
    for label, marking, expected in (("old 1", 1, 0), ("plus", plus, 4), ("minus", minus, 4)):
        pairing = (source_class * normalized.psi(legs.index(marking) + 1)).evaluate()
        require(pairing == expected, f"Decorated elliptic handle, {label} pairing {pairing}")
        print(f"Mbar_1,4: ordered handle decorated by psi_plus, pairing with psi({label}) = {pairing}")

    # Test the canonical smooth-vertex transfer before reduction, including a boundary
    # with two indistinguishable elliptic components and a repeated kappa index.
    for graph, genus, marks, psi_slots, expected_degree in (
        (StableGraph([0, 0], [[7, 8, 3, 1, 5], [6, 2, 9, 4]], [(8, 9)]), 0, 7, (1, 4), QQ(6)),
        (StableGraph([1, 1], [[1], [2]], [(1, 2)]), 2, 0, None, QQ(1) / 288),
    ):
        ring = TautologicalRing(genus, marks)
        source = ring.kappa(1) ** 2
        if psi_slots:
            source *= ring.psi(psi_slots[0])
        pull = graph.boundary_pullback(source)
        left, right = pull.factors()
        old_psi = left.psi(psi_slots[1]) if psi_slots else left.one()
        expected = [(old_psi * left.kappa(1) ** 2, right.one()),
                    (2 * old_psi * left.kappa(1), right.kappa(1)),
                    (old_psi, right.kappa(1) ** 2)]
        actual = [(x.to_tautological_class(), y.to_tautological_class()) for x, y in pull.terms]
        require(raw_tensor(actual) == raw_tensor(expected), "Incorrect smooth-vertex kappa coefficients")
        degree = sum(x.evaluate() * y.evaluate() for x, y in actual)
        require(degree == expected_degree, f"Incorrect smooth-vertex integral {degree}")
        print(f"Mbar_{genus},{marks}: ordered smooth-vertex terms have mixed coefficient 2, degree {degree}")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="gw-rational-tail-") as directory:
        for key in ("DOT_SAGE", "ADMCYCLES_CACHE_DIR", "MPLCONFIGDIR", "XDG_CACHE_HOME"):
            cache = Path(directory) / key
            cache.mkdir()
            os.environ[key] = str(cache)
        (Path(os.environ["DOT_SAGE"]) / "admcycles").mkdir()
        check()
