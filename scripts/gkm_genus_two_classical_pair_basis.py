#!/usr/bin/env python3
"""Check all degree-zero genus-two toric basis pairs through total cotangent power five."""
import argparse
import json
from fractions import Fraction
from pathlib import Path

import check_gkm_inputs as codec
from gkm_genus_two_classical_pair_units import POWERS, ZERO_CLASSES
from gkm_report_cli import explore_report
from gkm_small_quantum_generators import BASIS
from gkm_three_point_descendants import INPUT, read_report

KIND = "genus_two_classical_pair_basis"
REQUESTS = {target: [(zero, p, (a, b)) for p in POWERS for a in BASIS[target] for b in BASIS[target]]
            for target, zero in ZERO_CLASSES.items()}

# The four nonzero moments in GenusTwoPairHodgeMoments, indexed by the smaller labelled power.
MOMENTS = {2: (2, 6), 3: (7, 21), 4: (12, 36, 50), 5: (5, 15, 29)}


def check(raw):
    """Compare every incoming full function with the independently held fixed-point frame."""
    _, grouped = read_report(raw, requests=REQUESTS, genus=2, kind=KIND)
    one = codec.RationalFunction.constant(1)
    for frame in json.loads(INPUT.read_bytes())["targets"]:
        basis = frame["basis"]
        restrictions = codec.matrix(frame["basis_to_fixedpoint"], len(basis))
        sectors = []
        for u, v in frame["tangent_characters"]:
            u, v = codec.character(u), codec.character(v)
            sectors.append({2: -1 * (one / u + one / v), 3: u / v + 2 + v / u,
                            4: -1 * (u + v), 5: u * v})
        for row in grouped[frame["target"]]:
            p, q = row["powers"]
            a, b = map(basis.index, row["labels"])
            degree = p + q
            expected = codec.RationalFunction.constant(0)
            if degree in MOMENTS:
                coefficient = Fraction(MOMENTS[degree][min(p, q)], 5760)
                expected = coefficient * sum(r[a] * r[b] * t[degree]
                                             for r, t in zip(restrictions, sectors))
            fraction = row["equivariant"]
            actual = codec.RationalFunction(codec.polynomial(fraction["numerator"]),
                                            codec.polynomial(fraction["denominator"]))
            codec.require(expected == actual, "Incorrect two-marked constant-map function at "
                          f"{row['target']} {row['labels']} {row['powers']}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    explore = commands.add_parser("explore", help="Run the pinned Sage producer and validate its report")
    explore.add_argument("--producer", type=Path, required=True)
    explore.add_argument("--output", type=Path, required=True)
    replay = commands.add_parser("check", help="Check the archived functions and ordinary specializations")
    replay.add_argument("report", type=Path)
    args = parser.parse_args()
    if args.command == "explore":
        raw = explore_report(args.producer, REQUESTS, 2, KIND)
        check(raw)
        args.output.write_bytes(raw)
    else:
        check(args.report.read_bytes())
