#!/usr/bin/env python3
"""Export an energy-one blowup calibration over QQ(x,y) from held gkm_localization data.

The positive R₁ diagonal is characterized by the project's elliptic graph comparison.
The native evidence includes every ordered two-point entry, symmetric basis cubic, and
elliptic basis primary in each retained positive curve class. By default the exporter
uses the pinned archives. Add --producer under the pinned Sage Python to rerun the
native integrations and compare their ordered results in the same surface basis.
"""
import argparse
import json
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path

import check_gkm_inputs as codec
import gkm_novikov_action as exchange
import gkm_semisimple_action as jet
from gkm_plane_primitive_calibration import DIRECTORY, EVIDENCE, ONE, ZERO, encoded, native_scalar, reduced, serialized


ORDER, ENERGY = 1, 1
# Independently pinned native reports, including query labels, output and producer metadata.
ARCHIVES = {
    "two_point": ("first_calibration_comparison", "e50d50dc43b8be23e15a33234503157cdc2fd293774555dc0339d0d7ee52474c"),
    "three_point": ("small_quantum_generators", "1117d4fb7140d12b7d1bae442a818df4a408c745aa9efde5673fa7f8c5005858"),
    "elliptic": ("elliptic_primitive", "cd5981ea4f7d87ed0d55e019258b983fad6cfcbaa80c9bd698ea80b4a5eeb56d"),
}
# Full curve vectors map to the numbered primitive directions of PrimitiveNovikovWindow.
DIRECTIONS = {"X1": {(1, 0): 0}, "X2": {(1, 0, 0): 0, (0, 1, 0): 1, (0, 0, 1): 2}}


def archive_evidence(target, directory, pin):
    reports, digests = {}, {}
    for role, (kind, digest) in ARCHIVES.items():
        name = EVIDENCE[role]
        data = (Path(directory) / name).read_bytes()
        digests[name] = jet.sha(data)
        codec.require(digests[name] == digest, "Unrecognized " + role + " archive digest")
        report = jet.decode(data)
        codec.require(report["schema_version"] == 1 and report["kind"] == "gkm_localization." + kind
                      and report["source"] == pin["producer"] and report["environment"] == pin["environment"]
                      and report["input_sha256"] == pin["state_bundle_sha256"],
                      "Mismatched native archive frame or source: " + name)
        reports[role] = [r for r in report["cases"] if r["target"] == target]
    return reports, digests


def matrix(indices, f):
    return [[f(i, j) for j in indices] for i in indices]


def matmul(a, b):
    indices = range(len(a))
    return matrix(indices, lambda i, j: reduced(sum(a[i][k] * b[k][j] for k in indices)))


def fixed_cubics(rows, labels, q):
    """Change all three tensor indices from the surface basis to classical idempotents."""
    indices = range(len(labels))
    values, ordered = {}, []
    for row in rows:
        key = tuple(labels.index(s) for s in row["labels"])
        codec.require(row["genus"] == 0 and row["powers"] == [0, 0, 0] and key not in values,
                      "Malformed or duplicate basis cubic")
        value = native_scalar(row["equivariant"])
        values[key] = value
        if value != 0:
            ordered.extend((a, b, c, value) for a, b, c in sorted(set(permutations(key))))
    codec.require(set(values) == set(combinations_with_replacement(indices, 3)), "Incomplete symmetric cubic tensor")
    cubics = {}
    for i, j, k in combinations_with_replacement(indices, 3):
        cubics[i, j, k] = reduced(sum(reduced(q[a][i] * q[b][j] * q[c][k] * value)
                                      for a, b, c, value in ordered))
    # In the split algebra a first-order correction to a product of flat states
    # cannot pair three pairwise distinct idempotents (FirstOrderFixedPoints.product).
    codec.require(all(cubics[key] == 0 for key in combinations(indices, 3)), "Cubic mixes three distinct projectors")
    return cubics


def primary_matrix(curve, frame, evidence):
    """Paired primary matrix in the surface basis for one complete curve vector."""
    labels = frame["basis"]
    indices = range(len(labels))
    codec.require(len(curve) == len(frame["energy_weights"]), "Incomplete primary curve vector")
    degree = sum(w * x for w, x in zip(frame["energy_weights"], curve))
    two = [r for r in evidence["two_point"] if tuple(r["class"]) == curve]
    codec.require(len(two) == 1 and two[0]["basis"] == labels and two[0]["energy"] == degree
                  and two[0]["inverse_loop_power"] == 1 and two[0]["tail_psi_power"] == 0,
                  "Missing primary two-point matrix in the ordered surface basis")
    paired_entries = two[0]["paired_equivariant"]
    codec.require(len(paired_entries) == len(indices) and all(len(line) == len(indices) for line in paired_entries),
                  "Wrong native two-point matrix shape")
    return matrix(indices, lambda i, j: native_scalar(paired_entries[i][j]))


def primitive_row(curve, frame, evidence, euler, chi, b, q):
    labels = frame["basis"]
    indices = range(len(labels))
    degree = sum(w * x for w, x in zip(frame["energy_weights"], curve))
    codec.require(len(curve) == len(frame["energy_weights"])
                  and all(codec.integer(k) in (0, 1) for k in curve) and sum(curve) == 1,
                  "Expected an indecomposable curve in the native Mori coordinates")
    rows = {role: [r for r in cases if tuple(r["class"]) == curve] for role, cases in evidence.items()}
    paired = primary_matrix(curve, frame, evidence)
    paired_fixed = matmul(list(zip(*q)), matmul(paired, q))
    cubics = fixed_cubics(rows["three_point"], labels, q)

    def cubic(i, j, k):
        return cubics[tuple(sorted((i, j, k)))]

    # For δ_j² the two positive changes to the inputs and the negative change
    # back to the flat output give +M_jj at j and -M_ij elsewhere.
    moving = matrix(indices, lambda i, j: reduced((1 if i == j else -1) * euler[i] * cubic(i, j, j)))
    codec.require(all(sum(row) == 0 for row in moving), "The infinitesimal unit moved")
    primary = [r for r in rows["elliptic"] if r["powers"] == [0]]
    codec.require(sorted(r["labels"] for r in primary) == sorted([s] for s in labels)
                  and all(r["genus"] == 1 and native_scalar(r["equivariant"]) == 0 for r in primary),
                  "The independent elliptic primaries must select the zero diagonal on the whole basis")

    loop = matrix(indices, lambda i, j: ZERO)
    for i, j in product(indices, repeat=2):
        codec.require(sum(chi[k] * cubic(i, j, k) for k in indices) == degree * paired_fixed[i][j],
                      "Native two-point matrix and anticanonical cubic contraction disagree")
        if i != j:
            gap = reduced((chi[i] + (-1)*chi[j]) / degree)
            raised = reduced(euler[i] * paired_fixed[i][j])
            codec.require(gap != 0 and gap * moving[i][j] == raised,
                          "Primary transition disagrees with the cubic moving projector")
            loop[i][j] = reduced((-1)*raised / (gap*gap))
    gram = [reduced((-2)*moving[i][i]/euler[i]) for i in indices]
    inverse = [reduced(2*euler[i]*moving[i][i]) for i in indices]
    zero_vector = [ZERO for _ in indices]
    return {"class": list(curve), "metric": encoded(gram), "inverse_metric": encoded(inverse),
            "r_matrix": encoded([matrix(indices, lambda i, j: ZERO), loop]),
            "translation": encoded([zero_vector, zero_vector, [sum(row) for row in loop]]),
            "surface_to_projector": encoded(matmul(moving, b)),
            "projector_to_surface": encoded(matmul(q, matrix(indices, lambda i, j: (-1)*moving[i][j])))}


def verify_live(producer, target, curves, labels, evidence):
    """Recompute the exact ordered calibrating integrals with an isolated cache per genus."""
    from gkm_report_cli import explore_report
    from gkm_three_point_descendants import read_report

    expected = {0: {}, 1: {}}
    for curve in curves:
        # Each held matrix has two distinct ordered slots, node followed by input.
        two = next(r for r in evidence["two_point"] if tuple(r["class"]) == curve)
        for i, a in enumerate(labels):
            for j, b in enumerate(labels):
                expected[0][curve, (0, 0), (a, b)] = native_scalar(two["paired_equivariant"][i][j])
        for genus, role in ((0, "three_point"), (1, "elliptic")):
            for row in evidence[role]:
                if tuple(row["class"]) == curve and not any(row["powers"]):
                    key = (curve, tuple(row["powers"]), tuple(row["labels"]))
                    expected[genus][key] = native_scalar(row["equivariant"])
    kind = "gkm_localization.blowup_primitive_calibration"
    for genus, entries in expected.items():
        requests = {surface: [] for surface in exchange.GENERATORS}
        requests[target] = list(entries)
        raw = explore_report(producer, requests, genus, kind)
        _, grouped = read_report(raw, requests=requests, genus=genus, kind=kind)
        for query, row in zip(requests[target], grouped[target], strict=True):
            observed = (tuple(row["class"]), tuple(row["powers"]), tuple(row["labels"]))
            codec.require(observed == query, f"Live {target} genus-{genus} response changed query order")
            codec.require(native_scalar(row["equivariant"]) == entries[query],
                          f"Live {target} genus-{genus} localization disagrees with the archive at {query}")
        print(f"Matched {len(entries)} native {target} genus-{genus} integrations; report SHA-256 {jet.sha(raw)}",
              flush=True)


def calibration(target, directory=DIRECTORY, producer=None):
    codec.require(target in DIRECTIONS, "Expected X1 or X2")
    frame, pin = jet.frame_request(target)
    request = exchange.request(target, ORDER, ENERGY)
    curves = [tuple(c) for c in request["classes"]]
    zero = (0,) * len(frame["energy_weights"])
    rank = len(frame["points"])
    codec.require(curves[0] == zero and len(curves) == 1 + len(DIRECTIONS[target])
                  and set(curves[1:]) == set(DIRECTIONS[target])
                  and rank == {"X1": 4, "X2": 5}[target], "Unexpected first-positive curve window or rank")
    evidence, digests = archive_evidence(target, directory, pin)
    b = codec.matrix(frame["basis_to_fixedpoint"], rank)
    q = codec.matrix(frame["fixedpoint_to_basis"], rank)
    euler = [jet.RF.from_json(value) for value in frame["euler"]]
    tangent = frame["tangent_characters"]
    chi = [sum(codec.character(w) for w in weights) for weights in tangent]
    classical = {"class": list(zero), "metric": encoded([ONE/v for v in euler]), "inverse_metric": encoded(euler),
                 **jet.classical_jet(tangent, ORDER), "surface_to_projector": encoded(b), "projector_to_surface": encoded(q)}
    namespace = {"X1": "OneBlowup", "X2": "TwoBlowups"}[target]
    directions = [{"class": list(c), "direction": DIRECTIONS[target][c],
                   "elliptic_diagonal": f"PrimitiveEllipticReplay.{namespace}.Generator{DIRECTIONS[target][c]}.diagonal_iff"}
                  for c in curves[1:]]
    rows = [classical] + [primitive_row(curve, frame, evidence, euler, chi, b, q) for curve in curves[1:]]
    if producer is not None:
        verify_live(producer, target, curves[1:], frame["basis"], evidence)
    return {"request": request, "rows": rows,
            "provenance": {"method": "blowup_primitive_primary_cubic_elliptic_v1",
                           "archives_sha256": digests, "directions": directions, **pin}}


def check_native(target, raw, expected):
    codec.require(exchange.same(jet.decode(raw), expected), "The submitted calibration differs from native evidence")
    packet = serialized(exchange.packet(target, ORDER, ENERGY, raw))
    return exchange.check(packet, target, ORDER, ENERGY, raw)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("export", "check", "lean-source", "replay"))
    parser.add_argument("calibration", type=Path)
    parser.add_argument("--target", choices=DIRECTIONS, required=True)
    parser.add_argument("--producer", type=Path, help="Rerun the calibrating integrations with pinned Sage and GKM")
    parser.add_argument("--output", type=Path, help="Lean source destination for lean-source and replay")
    args = parser.parse_args()
    if (args.command in ("lean-source", "replay")) != (args.output is not None):
        parser.error("lean-source and replay require --output")
    expected = calibration(args.target, producer=args.producer)
    raw = serialized(expected) if args.command == "export" else args.calibration.read_bytes()
    packet = check_native(args.target, raw, expected)
    if args.command == "export":
        args.calibration.write_bytes(raw)
    if args.command in ("lean-source", "replay"):
        import gkm_blowup_primitive_binding as binding
        if args.command == "replay":
            print(json.dumps(binding.replay(packet, raw, args.output), indent=2))
            return
        else:
            source, _ = binding.certificate_source(packet, raw)
            args.output.write_text(source)
    print(f"Verified {args.target} at energy one and loop order one against the pinned native archives.")


if __name__ == "__main__":
    main()
