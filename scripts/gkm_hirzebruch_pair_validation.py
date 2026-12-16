"""Check ordered two-marked primary data for the exceptional double without Sage."""
from fractions import Fraction
from itertools import product
from math import comb, prod
from pathlib import Path

from check_gkm_inputs import RationalFunction as RF, check_report, require
from export_gkm_inputs import digest
from gkm_hirzebruch_elliptic_validation import moving_sources, _rational
import gkm_hirzebruch_pair_export as exporter
import gkm_novikov_action as exchange
import gkm_semisimple_action as jet
from gkm_stable_locus_replay import fraction


def _shapes(p, q):
    """Canonical placements before relabelling. The first mark orients a cycle."""
    for marks in product(range(2), repeat=2):
        yield [(1, p), (0, q)], [(0, 1, 2)], marks, 2
    for marks in product(range(3), repeat=2):
        yield [(1, p), (0, q), (0, p)], [(0, 1, 1), (1, 2, 1)], marks, 1
    for marks in ((0, 0), (0, 1), (1, 0), (1, 1), (1, 2)):
        yield [(1, p), (0, q), (0, q)], [(0, 1, 1), (0, 2, 1)], marks, 2 if marks == (0, 0) else 1
    for marks in ((0, 0), (0, 1)):
        yield [(0, p), (0, q)], [(0, 1, 1), (0, 1, 1)], marks, 2


def supports():
    for reverse, (p, q) in enumerate(((1, 3), (3, 1))):
        for slot, (labels, covers, marks, symmetry) in enumerate(_shapes(p, q)):
            old = [[j for j, a in enumerate(marks, 1) if a == i] for i in range(len(labels))]
            order = sorted(range(len(labels)), key=lambda i: (*labels[i], old[i]))
            vertices = [{"genus": labels[i][0], "image": labels[i][1], "marks": old[i]} for i in order]
            edges = sorted([*sorted((order.index(i), order.index(j))), d] for i, j, d in covers)
            key = digest({"target": "X1", "vertices": vertices, "edges": edges})
            yield bool(reverse), slot, {"id": key, "vertices": vertices, "edges": edges,
                "marked_vertices": [order.index(a) for a in marks], "automorphism_denominator": symmetry}


def ordered_rows(packet):
    rows = {r["id"]: r for r in packet["loci"]}
    for reverse, slot, graph in supports():
        yield reverse, slot, rows[graph["id"]]


def _moment(genus, arity, h, flags):
    """Old marks have power zero. Apply the string equation down to at most two flags."""
    if sum(flags) + h != (arity if genus else arity - 3):
        return 0
    if not genus:
        return 1  # three or four special points
    if len(flags) == 1:
        return Fraction(1, 24)
    # Each of the arity-2 forgotten marks lowers one positive exponent.
    # All three top cotangent pairs on Mbar(1,2) have integral 1/24,
    # as do the two top pairs with a single Hodge class.
    choices = sum(comb(arity - 2, i) for i in range(arity - 1)
                  if i <= flags[0] and arity - 2 - i <= flags[1])
    return Fraction(choices, 24)


def _profile(vertex, weights, total, euler):
    genus = vertex["genus"]
    arity = len(vertex["marks"]) + len(weights)
    if genus == 0 and arity < 3:
        return [(0, [], _rational(weights, euler, bool(vertex["marks"])), 1)]
    dim = arity if genus else arity - 3
    terms = []
    for h in range(genus + 1):
        initial = total * -1 / euler if h else RF.constant(1)
        if not genus:
            initial = initial / euler
        for flags in product(range(dim - h + 1), repeat=len(weights)):
            if sum(flags) + h <= dim:
                scalar = initial / prod(jet.power(w, k + 1) for w, k in zip(weights, flags))
                terms.append((h, list(flags), scalar, _moment(genus, arity, h, flags)))
    return terms


def _matrix(matrix, expected, label):
    require(isinstance(matrix, list) and len(matrix) == len(expected)
            and all(isinstance(row, list) and len(row) == 4 for row in matrix), "Malformed " + label)
    values = [list(map(fraction, row)) for row in matrix]
    require(values == expected, "Incorrect " + label)
    return values


def _verify_row(frame, graph, row):
    require(isinstance(row, dict) and set(row) == {*graph, "edge_factors", "vertex_factors",
            "edge_contribution", "tangent_normalization", "source_curve_factor", "insertions",
            "terms", "native_integral"} and exchange.same({k: row[k] for k in graph}, graph),
            "Changed graph, ordered labels, symmetry or digest order")
    states = _matrix(row["insertions"], [list(map(RF.from_json,
        frame["basis_to_fixedpoint"][row["vertices"][m]["image"]])) for m in row["marked_vertices"]],
        "ordered restrictions")
    scale, sources = moving_sources(frame, row)
    choices = []
    for vertex, weights, total, euler, recorded in sources:
        profile = _profile(vertex, weights, total, euler)
        require(sum(c * v for _, _, c, v in profile) == recorded, "Incorrect vertex source factor")
        choices.append(profile)
    source = prod(recorded for *_, recorded in sources)
    require(fraction(row["source_curve_factor"]) == source, "Incorrect source product")
    require(isinstance(row["terms"], list) and len(row["terms"]) == prod(map(len, choices)),
            "Incomplete raw class")
    integral = RF.constant(0)
    for term, local in zip(row["terms"], product(*choices)):
        h, flags, factors, volumes = zip(*local)
        require(isinstance(term, dict) and set(term) == {"hodge", "flags", "coefficient"}
                and exchange.same([term["hodge"], term["flags"]], [sum(h), list(flags)]),
                "Changed Hodge or ordered flag powers")
        coefficient = fraction(term["coefficient"])
        require(coefficient == scale * prod(factors), "Incorrect raw smoothing coefficient")
        integral += coefficient * prod(volumes)
    require(integral == scale * source, "Incorrect integrated source class")
    return _matrix(row["native_integral"], [[a * b * integral for b in states[1]]
                   for a in states[0]], "native locus matrix")


def validate(raw: bytes, request: dict):
    """Bind the archive to the calibration and recompute each of its ordered state matrices."""
    require(exchange.same(request, exchange.request("X1", 2, 2)), "Changed energy-two calibration request")
    pin = request["source"]
    frame_raw = jet.INPUT.read_bytes()
    require(jet.sha(frame_raw) == pin["state_bundle_sha256"], "Changed fixed-point frame")
    bundle = jet.decode(frame_raw)
    check_report(bundle)
    frame, = (t for t in bundle["targets"] if t["target"] == "X1")
    metadata = {"schema_version": 1, "kind": exporter.SCHEMA, "proof_status": "candidate_data",
                "source": pin["producer"], **pin["environment"],
                "cache_ephemeral": True, "online_lookup": False,
                "frame_sha256": pin["state_bundle_sha256"],
                "exporter_sha256": jet.sha(Path(exporter.__file__).read_bytes()),
                "target": "X1", "class": [2, 0], "genus": 1, "powers": [0, 0], "basis": request["surface_basis"],
                "native_count": 40}
    packet = jet.decode(raw)
    require(isinstance(packet, dict) and set(packet) == {*metadata, "loci", "native_integral"}
            and exchange.same({k: packet[k] for k in metadata}, metadata),
            "Changed elliptic schema, pins or request")
    rows = packet["loci"]
    require(isinstance(rows, list) and len(rows) == 40, "Changed elliptic locus count")
    graphs = sorted((g for _, _, g in supports()), key=lambda g: g["id"])
    totals = [_verify_row(frame, graph, row) for graph, row in zip(graphs, rows)]
    _matrix(packet["native_integral"], [[sum(m[i][j] for m in totals) for j in range(4)]
            for i in range(4)], "native total matrix")
    return packet
