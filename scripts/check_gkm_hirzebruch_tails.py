#!/usr/bin/env python3
"""Check the F1 genus-zero attaching integrals in class 2E, with powers (0,n).

Entries are paired in the ordered fixed-point projector basis. The first
mark attaches to the elliptic component. The second carries the descendant.
The closed formulas can also be evaluated without importing Sage.
"""

import argparse
from itertools import product
from pathlib import Path

from check_gkm_hirzebruch_first import native_target, positive
from check_gkm_inputs import RationalFunction as RF, character, integer, require
from export_gkm_inputs import digest
from gkm_hirzebruch_elliptic_export import TARGET
from gkm_locus_inventory import canonical_incidence
from gkm_semisimple_action import encode, power
from gkm_stable_locus_class import field_value


def _key(images, marks):
    """The first vertex joins every other vertex. Sort by fixed point and labels."""
    labels = [[k for k, vertex in enumerate(marks, 1) if vertex == i] for i in range(len(images))]
    order = sorted(range(len(images)), key=lambda i: (images[i], labels[i]))
    vertices = [{"genus": 0, "image": images[i], "marks": labels[i]} for i in order]
    degree = 2 if len(images) == 2 else 1
    edges = sorted([*sorted((order.index(0), order.index(i))), degree] for i in range(1, len(images)))
    return digest({"target": TARGET, "vertices": vertices, "edges": edges})


def predictions(n):
    """Return every signed graph contribution, retaining all vanishing placements."""
    require(integer(n) > 0, "Expected a positive power")
    rows = {}
    zero = RF.constant(0)
    for p, q in ((1, 3), (3, 1)):
        w = character([1, -1] if p == 1 else [-1, 1])
        t = character([0, 1] if p == 1 else [1, 0])
        e = w * t
        double = 4 * (t + w / 2) / power(w, 4)
        chain = e / power(w, 5)
        # Only the center bearing both labels has a surviving rational
        # cotangent integral on Mbar(0,4), and only in power one.
        for kind, images, marks, value in (
            ("split double", (p, q), (0, 1), double / 2 * power(w / 2, n)),
            ("same double", (p, q), (0, 0), zero),
            ("center to leaf", (p, q, q), (0, 1), (-1) * chain * power(w, n)),
            ("leaf to center", (p, q, q), (1, 0), zero),
            ("distinct leaves", (p, q, q), (1, 2), chain / 2 * power(w, n)),
            ("same leaf", (p, q, q), (1, 1), zero),
            ("same center", (p, q, q), (0, 0), e / (2 * power(w, 4)) if n == 1 else zero),
        ):
            key = _key(images, marks)
            require(key not in rows, "Two predictions have the same labelled graph")
            rows[key] = (kind, images[marks[0]], images[marks[1]], value)
    return rows


def totals(rows):
    """The paired matrix before raising an index by the inverse metric."""
    entries = {(i, j): RF.constant(0) for i, j in product(range(4), repeat=2)}
    for _, i, j, value in rows.values():
        entries[i, j] += value
    return entries


def _native(rows, n, frame, field, points, beta, maps, state):
    # Multiply delta_i by the Euler class to obtain a legitimate GKM
    # polynomial insertion. Divide both Euler factors out after integration.
    euler = [field_value(field, e) for e in frame["euler"]]
    states = [state([e if j == i else 0 for j in range(4)]) for i, e in enumerate(euler)]
    pending = rows.copy()
    for locus in maps.fixed_loci(0, 2, beta):
        require(locus.genus() == 0 and locus.marked_points() == 2 and locus.degree() == beta,
                "Changed genus, arity or attaching curve")
        vertices, edges = canonical_incidence(locus, points)
        key = digest({"target": TARGET, "vertices": vertices, "edges": edges})
        require(key in pending, f"Unexpected or repeated attaching locus {key}")
        kind, i, j, value = pending.pop(key)
        actual = field(locus.localization_contribution([(0, states[i]), (n, states[j])])) / (euler[i] * euler[j])
        expected = field_value(field, encode(value))
        require(actual == expected, f"Changed {kind} at {(i, j)} for n={n}: got {actual}, expected {expected}")
    require(not pending, "Incomplete native attaching inventory")
    for (i, j), value in totals(rows).items():
        actual = field(maps.integrate(0, 2, beta, [(0, states[i]), (n, states[j])])) / (euler[i] * euler[j])
        require(actual == field_value(field, encode(value)), f"Changed attaching entry {(i, j)} for n={n}")


def check(checkout, n):
    """Check the complete native graph inventory and the full four-by-four matrix."""
    rows = predictions(n)
    with native_target(checkout) as (frame, _, native):
        _native(rows, n, frame, *native)
    return len(rows), sum(v != 0 for _, _, _, v in rows.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--producer", required=True, type=Path)
    parser.add_argument("--power", type=positive, default=1)
    args = parser.parse_args()
    try:
        count, nonzero = check(args.producer, args.power)
    except (ValueError, TypeError, KeyError, OSError) as error:
        parser.exit(1, str(error) + "\n")
    print(f"Checked powers (0,{args.power}) on {count} loci ({nonzero} nonzero) and 16 fixed-basis entries")


if __name__ == "__main__":
    main()
