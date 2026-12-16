"""Offline factor and integral checks for the one-marked elliptic 2E inventory.

The slot order is independent of the producer's digest order. All comparisons
are in QQ(x,y), including zero restrictions and the full ordered flag table.
"""
from fractions import Fraction
from itertools import product
from math import prod
from pathlib import Path

from check_gkm_inputs import RationalFunction as RF, character, check_report, require
from export_gkm_inputs import digest
import gkm_hirzebruch_elliptic_export as exporter
import gkm_novikov_action as exchange
import gkm_semisimple_action as jet
from gkm_stable_locus_factors import wall_factors
from gkm_stable_locus_replay import fraction


def _shapes(p, q):
    """List (genus, image) labels, covers, marking and symmetry before canonical numbering."""
    double = [(1, p), (0, q)]
    end = [(1, p), (0, q), (0, p)]
    center = [(1, p), (0, q), (0, q)]
    cycle = [(0, p), (0, q)]
    for mark in range(2):
        yield double, [(0, 1, 2)], mark, 2
    for mark in range(3):
        yield end, [(0, 1, 1), (1, 2, 1)], mark, 1
    for mark in range(2):
        yield center, [(0, 1, 1), (0, 2, 1)], mark, 2 if mark == 0 else 1
    yield cycle, [(0, 1, 1), (0, 1, 1)], 0, 2


def _support():
    for reverse, (p, q) in enumerate(((1, 3), (3, 1))):
        for slot, (labels, covers, mark, symmetry) in enumerate(_shapes(p, q)):
            # The only indistinguishable vertices are two unmarked leaves.
            order = sorted(range(len(labels)), key=lambda i: (*labels[i], i == mark))
            vertices = [{"genus": labels[i][0], "image": labels[i][1], "marks": [1] if i == mark else []}
                        for i in order]
            edges = sorted([*sorted((order.index(i), order.index(j))), d] for i, j, d in covers)
            key = digest({"target": "X1", "vertices": vertices, "edges": edges})
            yield bool(reverse), slot, {"id": key, "vertices": vertices, "edges": edges,
                                       "marked_vertex": order.index(mark),
                                       "automorphism_denominator": symmetry}


def ordered_rows(packet):
    """Iterate a validated packet as (reverse, slot, row), false then true and slots 0..7."""
    rows = {row["id"]: row for row in packet["loci"]}
    for reverse, slot, graph in _support():
        yield reverse, slot, rows[graph["id"]]


def _entries(row, key, expected):
    values = row[key]
    require(isinstance(values, list) and len(values) == len(expected), "Wrong length of " + key)
    observed = list(map(fraction, values))
    require(observed == expected, "Incorrect " + key)
    return observed


def _moment(arity, h, flags):
    """Integral on the elliptic source, with exponent zero on any old mark."""
    if sum(flags) + h != arity:
        return 0
    # On Mbar(1,3), the two positive flags give either (2,1,0)
    # or lambda_1 (1,1,0). Both have twice the one-flag volume.
    return Fraction(2 if arity == 3 and all(flags) else 1, 24)


def _elliptic(weights, tangent, euler, marked):
    arity = len(weights) + int(marked)
    terms = []
    for h in (0, 1):
        for flags in product(range(arity - h + 1), repeat=len(weights)):
            if sum(flags) + h > arity:
                continue
            factor = tangent * -1 / euler if h else RF.constant(1)
            for w, k in zip(weights, flags):
                factor = factor / jet.power(w, k + 1)
            terms.append((h, list(flags), factor, _moment(arity, h, flags)))
    return terms


def _rational(weights, euler, marked):
    """Unstable tips and bivalent nodes use the native smoothing conventions."""
    if len(weights) == 1:
        return (RF.constant(1) if marked else weights[0]) / euler
    return RF.constant(1) / (euler * (prod(weights) if marked else sum(weights)))


def moving_sources(frame, row):
    """Check ordered moving data shared by both labelled elliptic inventories."""
    factors = row["vertex_factors"]
    vertices = row["vertices"]
    require(isinstance(factors, list) and len(factors) == len(vertices), "Changed vertex factors")
    incident = [[] for _ in vertices]
    moving = []
    for (i, j, degree), (index, _, edge) in zip(row["edges"], wall_factors(row, frame)):
        wall = frame["edges"][index]
        require(wall["class"] == [1, 0], "Wrong exceptional wall")
        sign = 1 if wall["source"] == vertices[i]["image"] else -1
        weight = character(wall["weight"]) * sign / degree
        incident[i].append(weight)
        incident[j].append(weight * -1)
        moving.append(edge)
    _entries(row, "edge_factors", moving)
    edge = prod(moving)
    require(fraction(row["edge_contribution"]) == edge, "Incorrect edge product")

    tangent = RF.constant(1)
    sources = []
    for vertex, weights, factor in zip(vertices, incident, factors):
        require(isinstance(factor, dict) and set(factor) == {"target_weights", "incident_edge_weights",
                "tangent_normalization", "source_factor"}, "Malformed vertex factors")
        point = vertex["image"]
        chars = list(map(character, frame["tangent_characters"][point]))
        _entries(factor, "target_weights", chars)
        _entries(factor, "incident_edge_weights", weights)
        euler = RF.from_json(frame["euler"][point])
        norm = jet.power(euler, len(weights))
        require(fraction(factor["tangent_normalization"]) == norm, "Incorrect vertex tangent normalization")
        tangent *= norm
        sources.append((vertex, weights, sum(chars), euler, fraction(factor["source_factor"])))
    require(fraction(row["tangent_normalization"]) == tangent, "Incorrect tangent product")
    return edge * tangent / row["automorphism_denominator"], sources


def _geometry(frame, row):
    scale, sources = moving_sources(frame, row)
    rational = integrated = RF.constant(1)
    terms = [(0, [], RF.constant(1), 1)]  # Parallel cycle has only rational vertices.
    for vertex, weights, total, euler, recorded in sources:
        if vertex["genus"]:
            terms = _elliptic(weights, total, euler, bool(vertex["marks"]))
            source = integrated = sum(c * volume for _, _, c, volume in terms)
        else:
            source = _rational(weights, euler, bool(vertex["marks"]))
            rational *= source
        require(recorded == source, "Incorrect vertex source factor")
    require(fraction(row["source_curve_factor"]) == rational * integrated, "Incorrect source product")
    return scale * rational, terms


def _verify_row(frame, graph, row):
    require(isinstance(row, dict) and set(row) == {*graph, "edge_factors", "vertex_factors",
            "edge_contribution", "tangent_normalization", "source_curve_factor", "insertions",
            "terms", "native_integral"} and exchange.same({k: row[k] for k in graph}, graph),
            "Changed native graph, marking, symmetry or digest order")
    point = row["vertices"][row["marked_vertex"]]["image"]
    states = list(map(RF.from_json, frame["basis_to_fixedpoint"][point]))
    _entries(row, "insertions", states)
    scale, terms = _geometry(frame, row)
    require(isinstance(row["terms"], list) and len(row["terms"]) == len(terms), "Incomplete raw class")
    integral = RF.constant(0)
    for term, (h, flags, factor, volume) in zip(row["terms"], terms):
        require(isinstance(term, dict) and set(term) == {"hodge", "flags", "coefficient"}
                and exchange.same([term["hodge"], term["flags"]], [h, flags]),
                "Changed Hodge or ordered flag powers")
        coefficient = fraction(term["coefficient"])
        require(coefficient == scale * factor, "Incorrect raw smoothing coefficient")
        integral += coefficient * volume
    return _entries(row, "native_integral", [state * integral for state in states])


def validate(raw: bytes, request: dict):
    """Bind the archive to the calibration and recompute each of its four state integrals."""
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
                "target": "X1", "class": [2, 0], "genus": 1, "powers": [0], "basis": request["surface_basis"],
                "native_count": 16}
    packet = jet.decode(raw)
    require(isinstance(packet, dict) and set(packet) == {*metadata, "loci", "native_integral"}
            and exchange.same({k: packet[k] for k in metadata}, metadata),
            "Changed elliptic schema, pins or request")
    rows = packet["loci"]
    require(isinstance(rows, list) and len(rows) == 16, "Changed elliptic locus count")
    graphs = sorted((g for _, _, g in _support()), key=lambda g: g["id"])
    totals = [_verify_row(frame, graph, row) for graph, row in zip(graphs, rows)]
    _entries(packet, "native_integral", [sum(column) for column in zip(*totals)])
    return packet
