#!/usr/bin/env python3
"""Build the full F1 quadratic GKM calibration through anticanonical energy two.

The two degree-two curves have different coproducts. The ruling is a generator.
Twice the exceptional curve also receives the ordered splitting (E,E). All
coefficient arithmetic takes place before ordinary specialization. The pinned
scalar integrals constrain the candidate, whose geometric comparison remains
a separate hypothesis.
"""
import argparse
import json
from itertools import combinations_with_replacement
from pathlib import Path

import check_gkm_inputs as codec
import gkm_blowup_primitive_calibration as blowup
import gkm_novikov_action as exchange
import gkm_primitive_quadratic as primitive
import gkm_semisimple_action as jet
from gkm_hirzebruch_two_loop import double_exceptional
from gkm_plane_primitive_calibration import DIRECTORY, serialized
from gkm_three_point_descendants import read_report


TARGET, ENERGY, ORDER = "X1", 2, 2
EXCEPTIONAL, RULING, DOUBLE = (1, 0), (0, 1), (2, 0)
KIND = "gkm_localization.hirzebruch_double_exceptional_calibration"
FOLDER = "gkm-hirzebruch-two"
ARCHIVES = (
    ("cubics.json", "534857450178a0d1e6028df959b728df2ab459255b4d982da985480805b22002"),
    ("primaries.json", "b423a791b6d8d7e9672c05611a5b402ad6e0efc12c942974912cfe9ea1eda467"),
)


def evidence(directory, frame, pin):
    """Extend the three primitive archives with the missing 2E scalar tests."""
    tables, digests = blowup.archive_evidence(TARGET, directory, pin)
    for genus, (name, digest) in enumerate(ARCHIVES):
        path = Path(FOLDER) / name
        data = (Path(directory) / path).read_bytes()
        codec.require(jet.sha(data) == digest, "Changed 2E localization archive " + name)
        digests[str(path)] = digest
        requests = {t: [] for t in exchange.GENERATORS}
        n = 1 if genus else 3
        requests[TARGET] = [(DOUBLE, (0,)*n, labels)
                            for labels in combinations_with_replacement(frame["basis"], n)]
        _, observed = read_report(data, requests=requests, genus=genus, kind=KIND)
        tables["elliptic" if genus else "three_point"].extend(observed[TARGET])
    return tables, digests


def calibration(directory=DIRECTORY, producer=None):
    frame, pin = jet.frame_request(TARGET)
    request = exchange.request(TARGET, ORDER, ENERGY)
    curves = [tuple(b) for b in request["classes"]]
    codec.require(curves == [(0, 0), EXCEPTIONAL, RULING, DOUBLE], "Changed F1 effective frame")
    tables, digests = evidence(directory, frame, pin)
    first = primitive.calibration(TARGET, directory)
    classical, exceptional = first["rows"]
    euler = [jet.RF.from_json(v) for v in frame["euler"]]
    chi = [sum(map(codec.character, pair)) for pair in frame["tangent_characters"]]
    forward = codec.matrix(frame["basis_to_fixedpoint"], 4)
    inverse = codec.matrix(frame["fixedpoint_to_basis"], 4)
    linear = blowup.primitive_row(RULING, frame, tables, euler, chi, forward, inverse)
    diagonal = [jet.RF.from_json(row[i]) for i, row in enumerate(classical["r_matrix"][1])]
    ruling = primitive._positive(linear, chi, diagonal, ENERGY)
    two = blowup.primary_matrix(DOUBLE, frame, tables)
    cubics, primaries = ([r for r in tables[key] if tuple(r["class"]) == DOUBLE]
                         for key in ("three_point", "elliptic"))
    double = double_exceptional(frame, exceptional, two, cubics, primaries)
    if producer is not None:
        blowup.verify_live(producer, TARGET, curves[1:], frame["basis"], tables)
    return {"request": request, "rows": [classical, exceptional, ruling, double],
            "provenance": {"method": "hirzebruch_one_normalized_divisor_connection_v1",
                           "proof_status": "candidate_data", "archives_sha256": digests,
                           "first_window_sha256": jet.sha(serialized(first)),
                           "native_evidence": "signed_tangent_characters_and_integrated_correlators",
                           "geometric_comparison": "required"}}


def check_native(raw, *, directory=DIRECTORY, producer=None):
    held = calibration(directory, producer)
    codec.require(exchange.same(jet.decode(raw), held), "Changed F1 energy-two reconstruction")
    packet = serialized(exchange.packet(TARGET, ORDER, ENERGY, raw))
    return exchange.check(packet, TARGET, ORDER, ENERGY, raw)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("export", "check", "replay"))
    parser.add_argument("calibration", type=Path)
    parser.add_argument("--producer", type=Path, help="Rerun the 120 pinned scalar integrations under Sage")
    parser.add_argument("--output", type=Path, help="Write the Lean certificate after successful replay")
    query = parser.add_mutually_exclusive_group()
    query.add_argument("--pair", type=Path, help="Replay a two-marked X1 elliptic generator directory")
    query.add_argument("--cover", type=Path, help="Replay a one-marked X1 elliptic generator directory")
    for name in ("calibration", "query", "inventory", "classes"):
        parser.add_argument(f"--{name}-sha256", help=f"Pin the exact {name} JSON bytes during replay")
    args = parser.parse_args()
    pins = {key: value for key, value in vars(args).items() if key.endswith("_sha256") and value is not None}
    folder = args.pair or args.cover
    if args.command != "replay" and (folder or pins):
        parser.error("Only replay takes an elliptic query or digest pins")
    if (args.command == "replay") != (args.output is not None):
        parser.error("Only replay takes and requires --output")

    def aliases_output(path):
        return (args.output.resolve() == path.resolve()
                or (args.output.exists() and path.exists() and args.output.samefile(path)))

    if args.output and aliases_output(args.calibration):
        parser.error("Use distinct calibration and Lean paths")
    if folder and any(aliases_output(folder / name) for name in ("query.json", "inventory.json", "classes.json")):
        kind = "pair" if args.pair else "cover"
        parser.error(f"Use distinct {kind} and Lean paths")
    try:
        raw = serialized(calibration()) if args.command == "export" else args.calibration.read_bytes()
        if args.command == "replay":
            from gkm_hirzebruch_two_binding import replay
            report = replay(raw, args.output, producer=args.producer, directory=args.pair, cover=args.cover, **pins)
            print(json.dumps(report, indent=2))
            return
        report = check_native(raw, producer=args.producer)
        if args.command == "export":
            args.calibration.write_bytes(raw)
    except (ValueError, OSError, TypeError, KeyError) as exc:
        parser.error(str(exc))
    print(f"Checked X1 candidate through R_2 and T_3 on {report['request']['classes']}. "
          f"Calibration SHA-256 {jet.sha(raw)}")


if __name__ == "__main__":
    main()
