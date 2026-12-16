#!/usr/bin/env python3
"""Extend the F1 energy-two packet through R_3 and T_4 over QQ(x,y).

The ruling and the exceptional curve have primitive coproducts. At 2E the
normalized moving-frame equation also involves E times E. Its order-three
diagonal condition uses the vanishing diagonal of the next commutator.
The differential equation's geometric applicability remains an input.
"""
import argparse
import json
from itertools import product
from pathlib import Path

import check_gkm_inputs as codec
import gkm_hirzebruch_two as quadratic
import gkm_novikov_action as exchange
import gkm_primitive_cubic as primitive
import gkm_semisimple_action as jet
from gkm_blowup_primitive_calibration import matmul, matrix
from gkm_hirzebruch_two import ENERGY, TARGET
from gkm_plane_primitive_calibration import DIRECTORY, ZERO, encoded, reduced, serialized


ORDER = 3
POINTS = range(4)


def _double(chi, constant, exceptional, double):
    """Solve the q^2 equation in the classical fixed-point basis, q = q^E."""
    inverse = codec.matrix(constant["projector_to_surface"], 4)
    moving, second = (matmul(codec.matrix(row["surface_to_projector"], 4), inverse)
                      for row in (exceptional, double))
    shifts = [reduced(sum(x*y for x, y in zip(row, chi))) for row in moving]
    square = matmul(moving, moving)
    # H = (delta P) P^-1 has coefficients M and 2N - M^2.
    connection = matrix(POINTS, lambda i, j: reduced(2*second[i][j] + (-1)*square[i][j]))
    r0, t0 = jet.read_jet(constant, 4, 3)
    r1, t1 = jet.read_jet(exceptional, 4, 3)
    r2, t2 = jet.read_jet(double, 4, 2)
    mixed = matmul(moving, r1[2])

    def entry(i, j):
        if i == j:
            # The diagonal of [U, R_4] is zero. The E,E term survives.
            return sum(moving[i][k]*r1[3][k][i] for k in POINTS if k != i) / 2
        gap = chi[i] + (-1)*chi[j]
        codec.require(gap != 0, "Coincident anticanonical eigenvalues at 2E")
        return (2*r2[2][i][j] + (-1)*mixed[i][j] + (-1)*connection[i][j]*r0[2][j][j]
                + r1[2][i][j]*moving[j][j] + (shifts[j] + (-1)*shifts[i])*r1[3][i][j]) / gap

    cubic = matrix(POINTS, entry)
    # R T = z (R - I) 1. Keep both mixed terms prior to cancellation.
    pairs = ((r0, t2), (r1, t1), (r2, t0))
    quartic = [sum(cubic[i]) + (-1)*sum(r[k][i][j]*t[4-k][j]
                                        for r, t in pairs for k in (1, 2) for j in POINTS)
               for i in POINTS]
    return {**double, "r_matrix": [*double["r_matrix"], encoded(cubic)],
            "translation": [*double["translation"], encoded(quartic)]}


def calibration(directory=DIRECTORY, producer=None):
    """Reconstruct the lower jet from its pinned native inputs before extending it."""
    lower = quadratic.calibration(directory, producer)
    request = exchange.request(TARGET, ORDER, ENERGY)
    codec.require(exchange.same(request, {**lower["request"], "order": ORDER}),
                  "Changed F1 curve or state frame")
    constant, exceptional, ruling, double = lower["rows"]
    frame, _ = jet.frame_request(TARGET)
    tangent = frame["tangent_characters"]
    chi = [sum(map(codec.character, pair)) for pair in tangent]
    constant = {**constant, **jet.classical_jet(tangent, ORDER)}
    c1, c2 = ([jet.RF.from_json(row[i]) for i, row in enumerate(entries)]
              for entries in constant["r_matrix"][1:3])
    exceptional = primitive._positive(exceptional, chi, c1, c2, 1)
    ruling = primitive._positive(ruling, chi, c1, c2, 2)
    double = _double(chi, constant, exceptional, double)
    return {"request": request, "rows": [constant, exceptional, ruling, double],
            "provenance": {**lower["provenance"],
                           "method": "hirzebruch_one_cubic_normalized_divisor_connection_v1",
                           "quadratic_method": lower["provenance"]["method"],
                           "quadratic_source_sha256": jet.sha(serialized(lower)),
                           "double_cubic_diagonal": "next_normalized_commutator_with_E_E"}}


def check_connection(packet):
    """Check [U,R_{k+1}] = delta R_k - H R_k + R_k diag(H) from the flat frame.

    Use the submitted P and Q in H = (delta P) Q, with no fixed-point block
    assumptions. At k = 3 only the diagonal of the equation is tested.
    """
    request = exchange.request(TARGET, ORDER, ENERGY)
    codec.require(exchange.same(packet["request"], request), "Changed F1 cubic request")
    rows = exchange.read_rows(packet["rows"], request)
    frame, _ = jet.frame_request(TARGET)
    chi = [sum(map(codec.character, pair)) for pair in frame["tangent_characters"]]
    flat = codec.matrix(frame["fixedpoint_to_basis"], 4)
    divisor = [reduced(sum(x*y for x, y in zip(row, chi))) for row in flat]
    degrees = {b: sum(x*w for x, w in zip(b, request["energy_weights"])) for b in rows}
    eigenvalues, connection = {}, {}
    for b, (_, _, _, _, forward, _) in rows.items():
        eigenvalues[b] = [reduced(sum(x*y for x, y in zip(row, divisor))) for row in forward]
        connection[b] = matrix(POINTS, lambda i, j: reduced(sum(
            degrees[a]*rows[a][4][i][l]*rows[c][5][l][j]
            for a, c in exchange.splits(b) for l in POINTS)))
    for b, k, i, j in product(rows, range(ORDER+1), POINTS, POINTS):
        if k == ORDER and i != j:
            continue
        lhs, rhs = ZERO, degrees[b]*rows[b][2][k][i][j]
        for a, c in exchange.splits(b):
            r, h = rows[c][2], connection[a]
            if i != j:
                lhs += (eigenvalues[a][i] + (-1)*eigenvalues[a][j])*r[k+1][i][j]
            rhs += r[k][i][j]*h[j][j] + (-1)*sum(h[i][l]*r[k][l][j] for l in POINTS)
        codec.require(lhs == rhs, f"Normalized equation fails at {b}, order {k}, entry ({i},{j})")


def check_native(raw, *, directory=DIRECTORY, producer=None):
    """Check the exact packet laws, normalized equations and independent reconstruction."""
    packed = serialized(exchange.packet(TARGET, ORDER, ENERGY, raw))
    report = exchange.check(packed, TARGET, ORDER, ENERGY, raw)
    check_connection(report)
    held = calibration(directory, producer)
    codec.require(exchange.same(jet.decode(raw), held), "Changed F1 cubic reconstruction")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("export", "check", "replay"))
    parser.add_argument("calibration", type=Path)
    parser.add_argument("--producer", type=Path, help="Recheck native scalar evidence under Sage")
    parser.add_argument("--output", type=Path, help="Write the verified Lean replay")
    parser.add_argument("--calibration-sha256", help="Pin the exact calibration bytes during replay")
    args = parser.parse_args()
    if (args.command == "replay") != (args.output is not None):
        parser.error("Only replay takes and requires --output")
    if args.command != "replay" and args.calibration_sha256 is not None:
        parser.error("Only replay takes --calibration-sha256")
    try:
        if args.output and (args.output.resolve() == args.calibration.resolve()
                            or (args.output.exists() and args.output.samefile(args.calibration))):
            parser.error("Use distinct calibration and Lean paths")
        raw = serialized(calibration()) if args.command == "export" else args.calibration.read_bytes()
        if args.command == "replay":
            from gkm_hirzebruch_two_cubic_binding import replay
            receipt = replay(raw, args.output, producer=args.producer,
                             calibration_sha256=args.calibration_sha256)
            print(json.dumps(receipt, indent=2))
            return
        report = check_native(raw, producer=args.producer)
        if args.command == "export":
            args.calibration.write_bytes(raw)
    except (ValueError, OSError, TypeError, KeyError) as exc:
        parser.error(str(exc))
    print(f"Checked X1 candidate through R_3 and T_4 on {report['request']['classes']}. "
          f"Geometric comparison required. Calibration SHA-256 {jet.sha(raw)}")


if __name__ == "__main__":
    main()
