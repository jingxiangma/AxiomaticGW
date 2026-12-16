#!/usr/bin/env python3
"""Check ordered genus-one descendants of 2E on F1 with the pinned offline producer.

The primary archive identifies the 40 fixed loci. The descendant totals
below are separate exact regression values in the same equivariant basis.
With --all-loci, also insert both original powers in the archived source
monomials and check each unit/unit integral against native localization.
"""

import argparse
from itertools import product
from math import factorial
from pathlib import Path

from check_gkm_hirzebruch_first import native_target
from check_gkm_inputs import require
from export_gkm_inputs import digest
from gkm_hirzebruch_pair_validation import ordered_rows, validate
from gkm_locus_inventory import canonical_incidence
from gkm_novikov_action import request
from gkm_stable_locus_class import field_value


POWERS = (*product(range(5), repeat=2), (7, 5), (6, 0), (0, 6))


def _elliptic24(h, powers):
    """Genus-one moment in units of 1/24 by the string and dilaton equations."""
    if h not in (0, 1) or sum(powers) + h != len(powers):
        return 0
    if len(powers) == 1:
        return 1  # integral of either the cotangent or lambda_1
    if 0 not in powers:
        return factorial(len(powers) - 1)  # all cotangents have exponent one
    rest = list(powers)
    rest.remove(0)
    return sum(_elliptic24(h, rest[:i] + [k - 1] + rest[i+1:])
               for i, k in enumerate(rest) if k)


def _placement(field, reverse, slot, row):
    """Check the ordered powerTerm placements against the labelled archive."""
    x, y = field.gens()
    w = y - x if reverse else x - y
    elliptic, four = "elliptic", "four"
    expected = [
        (elliptic, elliptic), (elliptic, w/2), (w/2, elliptic), (0, 0),
        (elliptic, elliptic), (elliptic, 0), (elliptic, -w), (0, elliptic), (four, four),
        (0, -w), (-w, elliptic), (-w, 0), (0, 0),
        (elliptic, elliptic), (elliptic, w), (w, elliptic), (0, 0), (w, w),
        (four, four), (0, 0),
    ][slot]
    for mark, vertex in enumerate(row["marked_vertices"]):
        v = row["vertices"][vertex]
        weights = row["vertex_factors"][vertex]["incident_edge_weights"]
        n = len(weights) + len(v["marks"])
        if v["genus"]:
            actual = elliptic
        elif n == 2:
            actual = -field_value(field, weights[0])  # cotangent dual to the moving tangent
        else:
            actual = four if n == 4 else 0
        require(actual == expected[mark], f"Wrong power placement at {(reverse, slot, mark)}")
    return expected


def _predict(terms, reverse, slot, placement, powers):
    """Integrate the original powers on source vertices in canonical edge order."""
    scalar, old = 1, []
    for location, d in zip(placement, powers):
        if location == "elliptic":
            old.append(d)
        elif location != "four":
            scalar *= location**d
    value = 0
    for h, flags, c in terms:
        if slot < 18:  # elliptic vertex last in canonical order
            c *= _elliptic24(h, old + flags[-1])
            c /= 24
        if slot in (8, 18):
            # The rational four-point vertex is opposite the elliptic one
            # in the chain and at the first marked image in the cycle.
            i = int(reverse) if slot == 18 else int(not reverse)
            if sum(powers) + sum(flags[i]) != 1:
                continue
        value += c
    return scalar * value


def check(checkout, archive, *, all_loci=False):
    packet = validate(archive.read_bytes(), request("X1", 2, 2))
    with native_target(checkout) as (frame, source, native):
        require(source["producer"] == packet["source"] and source["state_bundle_sha256"] == packet["frame_sha256"],
                "Archive does not match the native checkout and fixed-point frame")
        field, points, beta, maps, state = native
        states = {label: state([field_value(field, row[i]) for row in frame["basis_to_fixedpoint"]])
                  for i, label in enumerate(frame["basis"])}
        loci = list(maps.fixed_loci(1, 2, beta))
        pending = {row["id"]: (r, i, row) for r, i, row in ordered_rows(packet)}
        for locus in loci:
            require(locus.genus() == 1 and locus.marked_points() == 2 and locus.degree() == beta,
                    "Changed genus, arity or full curve")
            vertices, edges = canonical_incidence(locus, points)
            key = digest({"target": "X1", "vertices": vertices, "edges": edges})
            require(key in pending, f"Unexpected or repeated locus at {key}")
            reverse, slot, row = pending.pop(key)
            require(row["automorphism_denominator"] == locus.automorphism_group_size(),
                    f"Changed symmetry at {key}")
            if all_loci:
                placement = _placement(field, reverse, slot, row)
                terms = [(t["hodge"], t["flags"], field_value(field, t["coefficient"])) for t in row["terms"]]
                for powers in POWERS:
                    expected = _predict(terms, reverse, slot, placement, powers)
                    actual = field(locus.localization_contribution([(d, states["unit"]) for d in powers]))
                    require(actual == expected, f"Mismatch at {(reverse, slot, powers)}: {actual} != {expected}")
        require(not pending, "Missing loci " + ", ".join(sorted(pending)))
        if all_loci:
            print(f"Checked {len(loci) * len(POWERS)} unit/unit integrals "
                  f"({len(loci)} ordered loci × {len(POWERS)} power pairs)")

        x, y = field.gens()
        cases = [
            ("E1", "E1", 1, 1, 20, field(5) / 24),
            ("E1", "E1", 1, 0, 28, field.zero()),
            ("E1", "E1", 2, 0, 24, field(1) / 8),
            ("E1", "E1", 0, 2, 24, field(1) / 8),
            ("E1", "E1", 2, 1, 20, -(x + y) / 6),
            ("unit", "E1", 2, 1, 20, field(1) / 24),
            ("unit", "E1", 3, 0, 18, field(1) / 12),
            ("E1", "unit", 3, 0, 18, field(-1) / 16),
        ]
        for first, second, r, s, count, expected in cases:
            label = f"({first}, {second}) powers ({r}, {s})"
            insertions = [(r, states[first]), (s, states[second])]
            values = [field(locus.localization_contribution(insertions)) for locus in loci]
            total = field(maps.integrate(1, 2, beta, insertions))
            require(sum(v != 0 for v in values) == count, f"Changed nonzero locus count for {label}")
            require(sum(values) == total, f"Native locus sum differs from integration for {label}")
            require(total == expected, f"{label} gave {total}, expected {expected}")
            print(f"{label} = {total} ({count}/{len(loci)} nonzero)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--producer", type=Path, required=True)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--all-loci", action="store_true",
                        help="Also compare all 40 ordered loci at 28 unit/unit power pairs")
    args = parser.parse_args()
    try:
        check(args.producer, args.archive, all_loci=args.all_loci)
    except (ValueError, OSError, TypeError, KeyError) as error:
        parser.exit(1, str(error) + "\n")


if __name__ == "__main__":
    main()
