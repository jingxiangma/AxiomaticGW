#!/usr/bin/env python3
"""Extend the pinned primitive calibration through R_3 and T_4.

In the lowest positive energy window the product of any two positive
curve terms vanishes. Write R = (I + B) C, where C is the classical
Bernoulli loop and B is supported on positive curves. For each primitive
curve the normalized moving quantum differential equation would give
B_3,ij = B_1,ij / gap_ij^2 off the diagonal and zero on the diagonal.

This is candidate data. Applying that normalized equation to the moving
frame is a geometric input. Neither the native scalar evidence nor the
finite symplectic and unit equations alone fix the odd diagonal.
"""

import argparse
from pathlib import Path

import check_gkm_inputs as codec
import gkm_novikov_action as exchange
import gkm_primitive_quadratic as quadratic
import gkm_semisimple_action as jet
from gkm_plane_primitive_calibration import DIRECTORY, ZERO, encoded, reduced, serialized


ORDER = 3
ENERGY = quadratic.ENERGY


def _positive(row, chi, c1, c2, energy):
    """Append one matrix and one unit vector, retaining the full curve and lower data."""
    linear = codec.matrix(row["r_matrix"][1], len(chi))
    matrix, vector = [], []
    for i, entries in enumerate(linear):
        codec.require(entries[i] == 0, "Expected the primitive linear diagonal to vanish")
        cubic, translation = [], ZERO
        for j, b1 in enumerate(entries):
            b2 = b3 = ZERO
            if i != j:
                gap = (chi[i] + (-1)*chi[j]) / energy
                codec.require(gap != 0, "Coincident anticanonical eigenvalues")
                b2 = reduced(b1 / gap)
                b3 = reduced(b2 / gap)
            # R_3 uses right multiplication by C. The inverse in T uses
            # left multiplication by C(-z) and the opposite linear sign.
            cubic.append(b3 + b2*c1[j] + b1*c2[j])
            translation += b3 + (-1)*c1[i]*b2 + c2[i]*b1
        matrix.append(cubic)
        vector.append(translation)
    return {**row, "r_matrix": [*row["r_matrix"], encoded(matrix)],
            "translation": [*row["translation"], encoded(vector)]}


def calibration(target, directory=DIRECTORY, producer=None):
    """Rebuild the quadratic calibration from pinned evidence before extending it."""
    lower = quadratic.calibration(target, directory, producer)
    request = exchange.request(target, ORDER, ENERGY[target])
    codec.require(exchange.same({**lower["request"], "order": ORDER}, request),
                  "Changed primitive curve or state frame")
    frame, _ = jet.frame_request(target)
    tangent = frame["tangent_characters"]
    chi = [sum(map(codec.character, pair)) for pair in tangent]
    classical = jet.classical_jet(tangent, ORDER)
    c1, c2 = ([jet.RF.from_json(row[i]) for i, row in enumerate(matrix)]
              for matrix in classical["r_matrix"][1:3])
    constant, *positive = lower["rows"]
    rows = [{**constant, **classical}]
    for row in positive:
        energy = sum(a*b for a, b in zip(row["class"], request["energy_weights"]))
        codec.require(energy == ENERGY[target], "Curve outside the first positive energy window")
        rows.append(_positive(row, chi, c1, c2, energy))
    return {"request": request, "rows": rows,
            "provenance": {**lower["provenance"],
                           "method": "primitive_cubic_resolvent_times_classical_bernoulli_v1",
                           "quadratic_method": lower["provenance"]["method"],
                           "quadratic_source_sha256": jet.sha(serialized(lower)),
                           "pure_cubic_diagonal": "zero_conditional_on_normalized_moving_qde"}}


def check_native(target, raw, expected=None):
    """Check the normalized candidate against the pinned inputs and exact packet laws."""
    held = calibration(target)
    if expected is not None:
        codec.require(exchange.same(expected, held), "Regeneration differs from pinned primitive evidence")
    codec.require(exchange.same(jet.decode(raw), held), "Calibration differs from the cubic reconstruction")
    packet = serialized(exchange.packet(target, ORDER, ENERGY[target], raw))
    return exchange.check(packet, target, ORDER, ENERGY[target], raw)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("export", "check"))
    parser.add_argument("calibration", type=Path)
    parser.add_argument("--target", choices=ENERGY, required=True)
    parser.add_argument("--producer", type=Path, help="Recheck native scalar evidence under pinned Sage Python")
    args = parser.parse_args()
    try:
        expected = None
        if args.producer or args.command == "export":
            expected = calibration(args.target, producer=args.producer)
        raw = serialized(expected) if args.command == "export" else args.calibration.read_bytes()
        packet = check_native(args.target, raw, expected)
        if args.command == "export":
            args.calibration.write_bytes(raw)
    except (ValueError, OSError, TypeError, KeyError) as exc:
        parser.error(str(exc))
    print(f"Checked {args.target} candidate through R_3 and T_4 on {packet['request']['classes']}. "
          f"Geometric comparison required. Calibration SHA-256 {jet.sha(raw)}")


if __name__ == "__main__":
    main()
