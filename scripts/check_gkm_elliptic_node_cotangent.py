#!/usr/bin/env python3
"""Compare the raw elliptic self-intersection with one powered internal branch in admcycles."""
import os
from importlib.metadata import version
from itertools import combinations
from pathlib import Path
import tempfile


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_arity(n, StableGraph, TautologicalRing):
    old = tuple(range(1, n + 1))
    plus, minus = n + 1, n + 2
    ring = TautologicalRing(0, n + 2)
    labels = (*old, plus, minus)
    handle = StableGraph([0], [list(labels)], [(plus, minus)])
    branch = ring.psi(plus)
    other = ring.psi(minus)
    source = handle.boundary_pushforward([branch])
    swapped = handle.boundary_pushforward([other])
    require(source.vector(2) == swapped.vector(2), "Unordered gluing distinguished the two source flags")
    actual = sum((term.to_tautological_class() for term, in handle.boundary_pullback(source).terms),
                 ring.zero())
    sums = {flag: ring.zero() for flag in (plus, minus)}
    shared = -(branch + other) ** 2
    transverse = ring.zero()
    for size in range(1, n):
        for same in combinations(old, size):
            opposite = tuple(i for i in old if i not in same)
            left, right = (*same, plus, minus + 1), (*opposite, minus, minus + 2)
            split = StableGraph([0, 0], [list(left), list(right)], [(minus + 1, minus + 2)])
            sums[minus if old[0] in same else plus] += split.boundary_pushforward()
            # The powers of the original edge sit at the gluing markings of the
            # transverse bridge. Both branch identifications contribute once.
            lring = TautologicalRing(0, len(left))
            rring = TautologicalRing(0, len(right))
            transverse += split.boundary_pushforward([lring.psi(len(left)), rring.one()])
            transverse += split.boundary_pushforward([lring.one(), rring.psi(len(right))])
    for flag, value in sums.items():
        require(value.basis_vector(1) == ring.psi(flag).basis_vector(1),
                f"Anchored cotangent expansion failed at {n} old marks, branch {flag}")
    require((transverse + shared).vector(2) == actual.vector(2),
            f"Raw excess formula failed at {n} old marks")
    if n == 3:
        require(actual.basis_vector(2).is_zero(), "Unexpected three-marked pullback")
    else:
        require(not actual.basis_vector(2).is_zero(), f"Lost internal branch decoration at {n} marks")
    powers = [(actual * ring.psi(i) ** (n - 3)).evaluate() for i in (old[0], plus, minus)]
    expected = {3: [0, 0, 0], 4: [0, 4, 4], 5: [0, 10, 10]}[n]
    require(powers == expected, f"Incorrect [old,+,−] cotangent pairings at {n} old marks: {powers}")
    if n == 4:
        groups = [(1, 2), (1, plus), (plus, minus), (1, 2, plus), (1, 2, 3)]
        values = [(actual * ring.separable_boundary_divisor(0, marks)).evaluate() for marks in groups]
        require(values == [0, 4, 0, -4, 0], f"Incorrect ordered boundary intersections: {values}")
        print(f"Four-marked boundary tests {groups}: {values}")
    print(f"{n} old marks: raw shared and transverse sum verified; [old,+,−] tests {powers}")


def check():
    from admcycles import StableGraph, TautologicalRing, admcycles
    from sage.version import version as sage_version

    admcycles.set_online_lookup(False)
    admcycles.set_online_lookup_default(False)
    require(all(not f.go_online for f in (admcycles.generating_indices, admcycles.genstobasis,
                                          admcycles.FZ_conjecture_holds)), "Online lookup active")
    print(f"Sage {sage_version}, admcycles {version('admcycles')}")
    for n in (3, 4, 5):
        check_arity(n, StableGraph, TautologicalRing)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="gw-elliptic-node-") as temp:
        for key in ("DOT_SAGE", "ADMCYCLES_CACHE_DIR", "MPLCONFIGDIR", "XDG_CACHE_HOME"):
            p = Path(temp) / key
            p.mkdir()
            os.environ[key] = str(p)
        (Path(os.environ["DOT_SAGE"]) / "admcycles").mkdir()
        check()
