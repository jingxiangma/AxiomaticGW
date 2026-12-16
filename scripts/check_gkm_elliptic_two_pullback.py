#!/usr/bin/env python3
"""Check ordered elliptic handle pullbacks with two and three old markings in admcycles.

Run from the research checkout with
    conda run -n axiomatic-gw-sage python -B scripts/check_gkm_elliptic_two_pullback.py
"""
import os
import tempfile
from importlib.metadata import version as package_version
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)



def check_three_markings(StableGraph, TautologicalRing):
    """Pair the ordered elliptic handle with old and new cotangents on Mbar_0,5."""
    from itertools import combinations

    elliptic = TautologicalRing(1, 3)
    rational = TautologicalRing(0, 5)
    old = (1, 2, 3)
    plus, minus = 4, 5
    legs = (minus, 3, 1, plus, 2)
    handle = StableGraph([0], [list(legs)], [(plus, minus)])

    def slot(label):
        return legs.index(label) + 1

    def boundary(labels):
        return rational.separable_boundary_divisor(0, tuple(slot(i) for i in labels))

    def psi(label):
        return rational.psi(slot(label))

    def pull(source):
        return sum((c.to_tautological_class() for c, in handle.boundary_pullback(source).terms),
                   rational.zero())

    def pairings(value):
        return tuple((value * psi(label)).evaluate() for label in (1, 2, plus))

    # Each ordered refinement with split handles has a unique subset of old marks
    # on the plus side. Stability excludes the empty and full subsets.
    transverse = 2 * sum((boundary((plus, *subset)) for k in (1, 2)
                          for subset in combinations(old, k)), rational.zero())
    shared = -2 * (psi(plus) + psi(minus))
    raw_loop = handle.boundary_pushforward()
    require(handle.automorphism_number() == 2, "Incorrect unlabelled loop symmetry")
    require(transverse.vector(1) != 0 and shared.vector(1) != 0,
            "The raw transverse and shared loop terms must survive separately")

    # On the normalized two-mark tail, both new branches belong with old mark 2.
    # On the three-mark tail, the two branches are on a trivalent twig together.
    tail_two = elliptic.separable_boundary_divisor(0, (1, 3))
    tail_three = elliptic.separable_boundary_divisor(0, old)
    rows = (
        ("kappa_1", elliptic.kappa(1), rational.kappa(1), (3, 3, 3)),
        ("psi_1", elliptic.psi(1), psi(1), (1, 2, 2)),
        ("psi_2", elliptic.psi(2), psi(2), (2, 1, 2)),
        ("psi_3", elliptic.psi(3), psi(3), (2, 2, 2)),
        ("raw loop", raw_loop, transverse + shared, (0, 0, 0)),
        ("rational tail {1,3}", tail_two, boundary((1, 3)), (0, 1, 1)),
        ("rational tail {1,2,3}", tail_three, boundary(old), (1, 1, 0)),
    )
    print("Mbar_0,5 tests in order: psi(old 1), psi(old 2), psi(plus)")
    for name, source, expected_raw, expected_pairings in rows:
        actual = pull(source)
        require(actual.vector(1) == expected_raw.vector(1), f"Incorrect raw pullback of {name}")
        if name == "raw loop":
            require(actual.vector(1) != 0 and actual.basis_vector(1).is_zero(),
                    "The nonempty raw loop expansion must vanish in the tautological quotient")
        paired = pairings(actual)
        require(paired == expected_pairings, f"{name} paired to {paired}")
        print(f"{name}: {paired}")

    # A codimension-two input has a nonzero restriction, but its product with any
    # of the three complementary divisor tests is above dimension two.
    squared = pull(elliptic.psi(1) ** 2)
    require(squared.vector(2) == (psi(1) ** 2).vector(2) and squared.evaluate() == 1,
            "The old cotangent square must pull back to a point of degree one")
    paired = pairings(squared)
    require(paired == (0, 0, 0), f"Codimension-two input paired to {paired}")
    print(f"psi_1 squared: degree {squared.evaluate()}, divisor tests {paired}")


def check():
    from sage.version import version as sage_version
    from admcycles import StableGraph, TautologicalRing, admcycles

    admcycles.set_online_lookup(False)
    admcycles.set_online_lookup_default(False)
    require(all(not f.go_online for f in (admcycles.generating_indices, admcycles.genstobasis,
                                          admcycles.FZ_conjecture_holds)), "Online lookup active")

    elliptic = TautologicalRing(1, 2)
    rational = TautologicalRing(0, 4)
    # The old labels are 1 and 2. Gluing ordered branches 3 and 4 creates the loop.
    handle = StableGraph([0], [[1, 2, 3, 4]], [(3, 4)])
    tail = StableGraph([1, 0], [[3], [1, 2, 4]], [(3, 4)])
    raw_loop = handle.to_tautological_class()
    raw_tail = tail.to_tautological_class()
    require(raw_loop.vector(1) == elliptic.irreducible_boundary_divisor().vector(1),
            "Raw loop presentation changed")
    require(raw_tail.vector(1) == elliptic.separable_boundary_divisor(1, ()).vector(1),
            "Rational-tail presentation changed")
    require(handle.automorphism_number() == 2 and tail.automorphism_number() == 1,
            "Unexpected loop or tail automorphism order")

    # A vanishing pullback cannot detect a missing factor of two in the target.
    loop_vector = raw_loop.basis_vector(1)
    hodge_vector = elliptic.lambdaclass(1).basis_vector(1)
    require(hodge_vector != 0 and loop_vector == 24 * hodge_vector,
            "The raw loop is expected to be 24 times lambda_1")
    require(loop_vector / handle.automorphism_number() == 12 * hodge_vector,
            "The normalized irreducible boundary is expected to be 12 times lambda_1")

    # The shared node contributes two copies of its normal class. The two
    # transverse splittings each occur twice before taking the tautological quotient.
    loop_expansion = 2 * (rational.separable_boundary_divisor(0, (1, 3))
                          + rational.separable_boundary_divisor(0, (1, 4))
                          - rational.psi(3) - rational.psi(4))
    point = rational.kappa(1)
    require(point.evaluate() == 1, "Four-point kappa_1 must have degree one")
    rows = (
        ("fundamental", 0, elliptic.one(), rational.one(), rational.one()),
        ("kappa_1", 1, elliptic.kappa(1), rational.kappa(1), point),
        ("psi_1", 1, elliptic.psi(1), rational.psi(1), point),
        ("psi_2", 1, elliptic.psi(2), rational.psi(2), point),
        ("raw loop", 1, raw_loop, loop_expansion, rational.zero()),
        ("rational tail", 1, raw_tail, rational.separable_boundary_divisor(0, (1, 2)), point),
    )
    print(f"Sage {sage_version}, admcycles {package_version('admcycles')}")
    for name, codimension, old, expected_raw, expected_reduced in rows:
        pullback = handle.boundary_pullback(old)
        raw = sum((term.to_tautological_class() for (term,) in pullback.terms), rational.zero())
        require(raw.vector(codimension) == expected_raw.vector(codimension),
                f"{name} has incorrect formal stratum coefficients")
        reduced = pullback.totensorTautbasis(codimension)
        require(reduced == expected_reduced.basis_vector(codimension),
                f"{name} has incorrect reduced coordinates {reduced}")
        print(f"{name}: raw terms verified, R^{codimension}(Mbar_0,4) coordinates {reduced}")
    print(f"Raw loop {loop_vector}, normalized loop {loop_vector / 2}, lambda_1 {hodge_vector}")
    check_three_markings(StableGraph, TautologicalRing)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="gw-elliptic-handle-") as directory:
        for key in ("DOT_SAGE", "ADMCYCLES_CACHE_DIR", "MPLCONFIGDIR", "XDG_CACHE_HOME"):
            cache = Path(directory) / key
            cache.mkdir()
            os.environ[key] = str(cache)
        (Path(os.environ["DOT_SAGE"]) / "admcycles").mkdir()
        check()
