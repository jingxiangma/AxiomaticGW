#!/usr/bin/env python3
"""Reconstruct the quadratic primitive loop and cubic flat-unit translation.

The pinned producer supplies tangent weights and integrated two-point, cubic
and elliptic correlators. This adapter constructs a candidate loop in the
moving projector frame. Its geometric comparison remains a separate input.

For the first positive energy window all products of positive curves vanish.
Write C for the classical Bernoulli loop and B_m for the pure primitive
resolvent Taylor terms. In output-row/input-column order the candidate is

    R(z) = (I + B_1 z + B_2 z^2) C(z) mod z^3.

The native primary fixes the off-diagonal resolvent, the elliptic primary
selects the zero linear diagonal, and the even adjoint sign forces the pure
quadratic diagonal to vanish. The geometric choice of multiplication order
cannot be inferred from symplecticity and the unit condition alone.
"""

import argparse
from pathlib import Path

import check_gkm_inputs as codec
import gkm_blowup_primitive_calibration as blowup
import gkm_novikov_action as exchange
import gkm_plane_primitive_calibration as plane
import gkm_semisimple_action as jet
from gkm_plane_primitive_calibration import DIRECTORY, ZERO, encoded, reduced, serialized


ORDER = 2
ENERGY = {"X0": plane.ENERGY, **{target: blowup.ENERGY for target in blowup.DIRECTIONS}}


def _positive(row, chi, diagonal, energy):
    """Extend one whole curve row, preserving its moving basis and metric."""
    rank = len(chi)
    linear = codec.matrix(row["r_matrix"][1], rank)
    quadratic, cubic = [], []
    for i, entries in enumerate(linear):
        codec.require(entries[i] == 0, "Expected the elliptic normalization of the primitive diagonal")
        matrix_row = []
        translation = ZERO
        for j, value in enumerate(entries):
            pure = ZERO
            if i != j:
                gap = (chi[i] + (-1)*chi[j]) / energy
                codec.require(gap != 0, "Coincident anticanonical eigenvalues")
                # The linear off-diagonal is -A_ij/gap^2 for the raised native A.
                pure = reduced(value / gap)
            # R_2 at positive degree contains B_1 C_1. In contrast the
            # inverse is C^{-1}(I-B), so T_3 = (B_2 - C_1 B_1) times the unit.
            matrix_row.append(pure + value * diagonal[j])
            translation += pure + (-1)*diagonal[i]*value
        quadratic.append(matrix_row)
        cubic.append(translation)
    return {**row, "r_matrix": [*row["r_matrix"], encoded(quadratic)],
            "translation": [*row["translation"], encoded(cubic)]}


def calibration(target, directory=DIRECTORY, producer=None):
    """Derive the complete lowest positive energy window from pinned scalar data."""
    codec.require(target in ENERGY, "Unknown primitive quadratic target")
    frame, pin = jet.frame_request(target)
    # The three digest pins are common to the plane and both blowups.
    _, digests = blowup.archive_evidence(target, directory, pin)
    if target == "X0":
        linear = plane.calibration(Path(directory), producer)
    else:
        linear = blowup.calibration(target, directory, producer)
    request = exchange.request(target, ORDER, ENERGY[target])
    codec.require(exchange.same({**linear["request"], "order": ORDER}, request)
                  and linear["provenance"]["archives_sha256"] == digests,
                  "Primitive source frame or evidence changed")
    tangent = frame["tangent_characters"]
    chi = [sum(codec.character(w) for w in pair) for pair in tangent]
    constant, *positive = linear["rows"]
    classical = jet.classical_jet(tangent, ORDER)
    diagonal = [jet.RF.from_json(row[i]) for i, row in enumerate(classical["r_matrix"][1])]
    rows = [{**constant, **classical}]
    for row in positive:
        energy = sum(a*b for a, b in zip(row["class"], frame["energy_weights"]))
        codec.require(energy == ENERGY[target], "Expected a primitive curve in the first positive window")
        rows.append(_positive(row, chi, diagonal, energy))
    return {"request": request, "rows": rows,
            "provenance": {"method": "primitive_resolvent_times_classical_bernoulli_v1",
                           "proof_status": "candidate_data",
                           "native_evidence": "signed_tangent_characters_and_integrated_correlators",
                           "archives_sha256": digests, "linear_source_sha256": jet.sha(serialized(linear)),
                           "linear_method": linear["provenance"]["method"],
                           "geometric_comparison": "required"}}


def check_native(target, raw, expected=None):
    """Check exact reconstruction in addition to the generic Novikov identities.

    A supplied live regeneration is compared to the independently pinned
    reconstruction before the submitted source can serve as a certificate input.
    """
    held = calibration(target)
    if expected is not None:
        codec.require(exchange.same(expected, held), "Regeneration differs from pinned primitive evidence")
    codec.require(exchange.same(jet.decode(raw), held), "Calibration differs from the quadratic reconstruction")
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
        expected = calibration(args.target, producer=args.producer)
        raw = serialized(expected) if args.command == "export" else args.calibration.read_bytes()
        packet = check_native(args.target, raw, expected)
        if args.command == "export":
            args.calibration.write_bytes(raw)
    except (ValueError, OSError, TypeError, KeyError) as exc:
        parser.error(str(exc))
    print(f"Checked {args.target} candidate through R_2 and T_3 on {packet['request']['classes']}. "
          f"Calibration SHA-256 {jet.sha(raw)}")


if __name__ == "__main__":
    main()
