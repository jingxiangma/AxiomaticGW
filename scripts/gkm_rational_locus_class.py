#!/usr/bin/env python3
"""Export a rational fixed locus with marked or unmarked ends and bivalent vertices.

The request uses the ordered graph and insertions of gkm_stable_locus_class.
An unmarked end supplies one auxiliary marking on the attached stable component.
Each coefficient multiplies raw labelled gluing on the expanded stable curve.
stabilized_terms pushes each class forward along the proper map forgetting exactly
those auxiliary markings. Identifying this candidate with virtual localization
as a class requires the geometric stabilization comparison.
"""

import argparse
from collections import Counter
import hashlib
import importlib.metadata
from itertools import product
import json
from math import factorial, prod
import os
from pathlib import Path
import sys
import tempfile

from check_gkm_inputs import check_report, integer, unique_object
from export_gkm_inputs import ADMCYCLES_VERSION, SAGE_VERSION, producer_source, require, target_specifications
from gkm_locus_inventory import validate_query
from gkm_locus_inventory_replay import verify_graph
from gkm_stable_locus_class import FRAME, encode, field_value, profiles

SCHEMA = "gkm_localization.rational_locus_class"
NORMALIZATION = "labelled raw gluing on the expanded stable curve divided by native stable-map automorphisms"


def validate_request(request, frames):
    require(isinstance(request, dict) and "vertices" in request and "edges" in request,
            "Missing fixed locus incidence")
    frame = validate_query({k: v for k, v in request.items() if k not in {"vertices", "edges"}}, frames)
    vertices, edges = request["vertices"], request["edges"]
    require(isinstance(vertices, list) and vertices and isinstance(edges, list) and edges,
            "A positive-degree rational locus is required")
    for v in vertices:
        require(isinstance(v, dict) and set(v) == {"genus", "image", "marks"} and
                integer(v["genus"]) == 0 and isinstance(v["marks"], list), "Invalid rational fixed vertex")
    canonical_edges = []
    for edge in edges:
        require(isinstance(edge, list) and len(edge) == 3, "Malformed covered edge")
        v, w, d = map(integer, edge)
        canonical_edges.append([min(v, w), max(v, w), d])
    # Verify topology and curve class in the inventory convention; the exchange
    # uses the requested edge orientation and numbering throughout.
    verify_graph({**request, "vertices": [{**v, "marks": sorted(v["marks"])} for v in vertices],
                  "edges": sorted(canonical_edges)}, frame)
    require(2*request["genus"] - 2 + len(request["insertions"]) > 0, "Unstable ambient curve")
    return request, frame


def contraction(request):
    """Trace paths from stable flags. Each step is its departing zero-based native half-edge."""
    vertices, edges = request["vertices"], request["edges"]
    n = len(request["insertions"])
    endpoint = [v for v, w, _ in edges for v in (v, w)]
    incident = [[] for _ in vertices]
    for f, v in enumerate(endpoint):
        incident[v].append(f)
    types = []
    for flags, vertex in zip(incident, vertices):
        require(vertex["genus"] == 0, "Only rational fixed vertices are supported")
        count = len(flags), len(vertex["marks"])
        if sum(count) >= 3:
            types.append("stable")
        else:
            kind = {(1, 0): "unmarked_end", (1, 1): "marked_end", (2, 0): "bivalent"}.get(count)
            require(kind is not None, "Unknown unstable vertex")
            types.append(kind)
    stable = [v for v, typ in enumerate(types) if typ == "stable"]
    require(stable, "At least one stable fixed vertex is required")
    leaves = [v for v, typ in enumerate(types) if typ == "unmarked_end"]
    auxiliary = list(range(n + 1, n + len(leaves) + 1))
    aux_at = dict(zip(leaves, auxiliary))
    legs = {v: list(vertices[v]["marks"]) for v in stable}
    nodes, paths, used = [], [], set()
    labels = [0] * len(endpoint)
    for first, start in enumerate(endpoint):
        if types[start] != "stable" or first//2 in used:
            continue
        f, steps = first, []
        while True:
            require(f//2 not in used, "Repeated cover on a contracted path")
            used.add(f//2)
            steps.append(f)
            arrival = f ^ 1
            end = endpoint[arrival]
            if types[end] != "bivalent":
                break
            f, = (g for g in incident[end] if g != arrival)
        if types[end] == "stable":
            label = n + len(auxiliary) + 2*len(nodes) + 1
            pair = [label, label + 1]
            nodes.append(pair)
            labels[arrival] = pair[1]
            legs[end].append(pair[1])
            kind = "node"
        else:
            kind = types[end]
            pair = vertices[end]["marks"] if kind == "marked_end" else [aux_at[end]]
        labels[first] = pair[0]
        legs[start].append(pair[0])
        paths.append({"steps": steps, "kind": kind, "labels": pair})
    require(len(used) == len(edges), "A component has no stable endpoint")
    ordered = [sorted(legs[v]) for v in stable]
    require(sorted(z for row in ordered for z in row) == list(range(1, n+len(leaves)+2*len(nodes)+1)) and
            all(len(legs[v]) == len(incident[v]) + len(vertices[v]["marks"]) >= 3 for v in stable) and
            1 + len(nodes) - len(stable) == request["genus"], "Invalid expanded stable graph")
    return {"vertex_types": types, "stable_vertices": stable, "stable_flag_labels": labels,
            "auxiliary": auxiliary, "paths": paths, "legs": ordered, "nodes": nodes}


def expanded_terms(packet):
    """Realize the upstairs monomials by labelled raw gluing in admcycles."""
    from admcycles import StableGraph, TautologicalRing
    from sage.all import PolynomialRing, QQ

    require(packet["kind"] == SCHEMA and packet["schema_version"] == 1, "Wrong rational locus exchange")
    data = packet["contraction"]
    legs = data["legs"]
    graph = StableGraph([0]*len(legs), legs, [tuple(z) for z in data["nodes"]])
    field = PolynomialRing(QQ, names=("x", "y")).fraction_field()
    rings = [TautologicalRing(0, len(row)) for row in legs]
    for term in packet["terms"]:
        classes = []
        for ring, row in zip(rings, legs):
            value = ring.fundamental_class()
            for j, label in enumerate(row, 1):
                p = term["psi"][label - 1]
                if p:
                    value *= ring.psi(j)**p
            classes.append(value)
        yield field_value(field, term["coefficient"]), graph.boundary_pushforward(classes)


def stabilized_terms(packet):
    """Push upstairs classes to the original marking set and stabilize the curve."""
    forget = packet["contraction"]["auxiliary"]
    for coeff, term in expanded_terms(packet):
        yield coeff, term.forgetful_pushforward(forget) if forget else term


def export(producer, pin, request, frame, frame_sha):
    from sage.all import Fan, Graph, LaurentPolynomialRing, PolynomialRing, QQ, ZZ
    from sage.version import version
    from admcycles.admcycles import set_online_lookup, set_online_lookup_default

    require(version == SAGE_VERSION and importlib.metadata.version("admcycles") == ADMCYCLES_VERSION,
            "Review Sage/admcycles version")
    set_online_lookup(False)
    set_online_lookup_default(False)
    sys.path.insert(0, str(producer))
    import gkm_localization
    from gkm_localization import StableMapGKM, toric_target_from_fan
    require(Path(gkm_localization.__file__).resolve().parent == producer / "gkm_localization",
            "Imported a different producer")
    validate_request(request, {"targets": [frame]})
    data = contraction(request)
    vertices, edges, insertions = (request[k] for k in ("vertices", "edges", "insertions"))
    ring = LaurentPolynomialRing(ZZ, names=("x", "y"))
    field = PolynomialRing(QQ, names=("x", "y")).fraction_field()
    spec, = (s for s in target_specifications() if s["id"] == frame["target"])
    target = toric_target_from_fan(Fan(cones=spec["cones"], rays=spec["rays"]), ring,
                                   curve_basis=spec["curves"], name=spec["id"])
    points = sorted(target.fixed_points())
    require(points == list(map(tuple, frame["points"])), "Changed native fixed-point indexing")
    graph = Graph(loops=True, multiedges=True)
    for v, vertex in enumerate(vertices):
        graph.add_edge(v, v, (0, set(vertex["marks"]), points[vertex["image"]]))
    graph.add_edges(edges)
    locus = StableMapGKM(graph, target)
    def edge_key(v, w, d):
        return min(v, w), max(v, w), d
    require(int(locus.genus()) == request["genus"] and list(map(int, locus.degree())) == request["class"]
            and Counter(edge_key(*z) for z in edges) == Counter(edge_key(*z) for z in locus.edges()),
            "Native incidence, genus or full curve differs")
    basis = {name: target.cohomology_class({
        p: ring(field_value(field, frame["basis_to_fixedpoint"][j][i])) for j, p in enumerate(points)
    }) for i, name in enumerate(frame["basis"])}
    submitted = [(power, basis[state]) for state, power in insertions]
    actual = locus._localization_factors(submitted)
    # Preserve tip powers in this independent diagnostic. Unit states and zero
    # stable powers ensure the native evaluator reaches every vertex on a zero locus.
    marked_tips = {v["marks"][0] for v, kind in zip(vertices, data["vertex_types"]) if kind == "marked_end"}
    diagnostic = locus._localization_factors([(power if i in marked_tips else 0, basis["unit"])
                                               for i, (_, power) in enumerate(insertions, 1)])
    symmetry = int(locus.automorphism_group_size())
    require(symmetry == diagnostic["automorphism_denominator"] and symmetry > 0,
            "Native automorphism normalization differs")
    weights, incident = [], [[] for _ in vertices]
    for v, w, d in edges:
        for first, second in ((v, w), (w, v)):
            incident[first].append(len(weights))
            weights.append(field(target.curve_weight_cohom(locus.image(first), locus.image(second), d)))
        require(weights[-1] != 0 and weights[-1] == -weights[-2], "Inconsistent signed flag weights")
    source = {row["vertex"]: row for row in diagnostic["source_vertices"]}
    eulers, numerators = [], []
    for v, vertex in enumerate(vertices):
        row = source[v]
        local = [weights[f] for f in incident[v]]
        require(set(locus.marked_points(v)) == set(vertex["marks"]) and
                Counter(map(field, row["incident_edge_weights"])) == Counter(local),
                "Native markings or incident flag weights differ")
        euler = prod(map(field, row["target_weights"]))
        require(euler != 0, "Singular fixed tangent frame")
        kind = data["vertex_types"][v]
        num = field.one()
        if kind == "unmarked_end":
            num = local[0]
        elif kind == "marked_end":
            num = (-local[0])**insertions[vertex["marks"][0] - 1][1]
        elif kind == "bivalent":
            require(sum(local) != 0, "Vanishing native cylinder weight")
            num = 1/sum(local)
        if kind != "stable":
            require(num == field(row["factor"])*euler, "Native unstable vertex factor differs")
        numerators.append(num)
        eulers.append(euler)
    moving = field(diagnostic["edge_contribution"])
    tangent = field(diagnostic["tangent_normalization"])
    states = field(actual["insertion_factor"])
    constant = moving*tangent*states*prod(numerators)/(symmetry*prod(eulers))
    stable = data["stable_vertices"]
    factors = []
    base = [0] * (len(insertions) + len(data["auxiliary"]) + 2*len(data["nodes"]))
    for v, legs in zip(stable, data["legs"]):
        marks = [insertions[m - 1][1] for m in vertices[v]["marks"]]
        for m, p in zip(vertices[v]["marks"], marks):
            base[m - 1] = p
        dim = len(legs) - 3
        local = []
        for powers in profiles(len(incident[v]), dim - sum(marks)):
            coeff = prod(weights[f]**(-p-1) for f, p in zip(incident[v], powers))
            integral = (QQ(factorial(dim))/prod(map(factorial, [*marks, *powers]))
                        if sum(marks) + sum(powers) == dim else 0)
            local.append((powers, coeff, integral))
        factors.append(local)
    top, terms = field.zero(), []
    if constant:
        for combo in product(*factors):
            coeff = constant * prod(c for _, c, _ in combo)
            psi = base.copy()
            for v, (powers, _, _) in zip(stable, combo):
                for f, p in zip(incident[v], powers):
                    psi[data["stable_flag_labels"][f] - 1] = p
            terms.append({"codimension": len(data["nodes"]) + sum(psi), "psi": psi,
                          "coefficient": encode(field, coeff)})
            top += coeff * prod(c for _, _, c in combo)
    require(top == field(actual["total"]), "Expanded top-degree integral differs from the native locus")
    return {"schema_version": 1, "kind": SCHEMA, "proof_status": "candidate_data", "normalization": NORMALIZATION,
            "source": pin, "sage": version, "admcycles": ADMCYCLES_VERSION, "frame_sha256": frame_sha,
            "exporter_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "coefficient_field": "Frac(QQ[x,y])", "request": request, "contraction": data,
            "automorphism_denominator": symmetry, "native_integral": encode(field, top), "terms": terms,
            "factors": {"moving_edges": encode(field, moving), "tangent_normalization": encode(field, tangent),
                        "insertions": encode(field, states), "vertex_eulers": [encode(field, e) for e in eulers],
                        "flag_weights": [encode(field, w) for w in weights],
                        "unstable_numerators": [encode(field, a) for a in numerators]}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path)
    parser.add_argument("--producer", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    producer, pin = producer_source(args.producer)
    raw = FRAME.read_bytes()
    frames = json.loads(raw, object_pairs_hook=unique_object)
    check_report(frames)
    request, frame = validate_request(json.loads(args.request.read_bytes(), object_pairs_hook=unique_object), frames)
    with tempfile.TemporaryDirectory(prefix="gkm-rational-locus-") as tmp:
        for key in ("DOT_SAGE", "ADMCYCLES_CACHE_DIR", "MPLCONFIGDIR", "XDG_CACHE_HOME"):
            path = Path(tmp) / key
            path.mkdir()
            os.environ[key] = str(path)
        (Path(os.environ["DOT_SAGE"]) / "admcycles").mkdir()
        packet = export(producer, pin, request, frame, hashlib.sha256(raw).hexdigest())
    if args.check:
        require(json.dumps(json.loads(args.output.read_bytes(), object_pairs_hook=unique_object), sort_keys=True)
                == json.dumps(packet, sort_keys=True), "Packet differs from native recomputation")
    else:
        args.output.write_text(json.dumps(packet, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    main()
