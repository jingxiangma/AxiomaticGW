#!/usr/bin/env python3
"""Export a labelled localization class for one all-rational, vertex-stable GKM locus.

Run under the pinned Sage Python, e.g.
  python -B scripts/gkm_stable_locus_class.py request.json --producer PATH --output locus.json

Example request (fixed-point indices refer to the audited target frame):
  {"schema_version":1,"target":"X2","genus":0,"class":[2,0,1],
   "vertices":[{"genus":0,"image":1,"marks":[1,4]},{"genus":0,"image":2,"marks":[2,5]},
               {"genus":0,"image":3,"marks":[3,6]}],
   "edges":[[0,1,2],[1,2,1]],"insertions":[["unit",0],["unit",0],["unit",0],
                                           ["unit",0],["unit",0],["unit",0]]}

Each edge is [first vertex, second vertex, positive cover degree]. Markings are
one-based. The exchange retains every cotangent on the product of source curves.
Terms use global labels 1 through n for old marks, then two labels per ordered edge.
Codimension includes the nodes on the stabilized curve. Use stabilized_terms(packet)
in Sage for weighted raw admcycles pushforwards.
The native scalar checks the integrated top degree of this one locus.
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

from check_gkm_exceptional_genus_two import field_value
from check_gkm_inputs import check_report, integer, unique_object
from export_gkm_inputs import ADMCYCLES_VERSION, ROOT, SAGE_VERSION, producer_source, require, target_specifications


FRAME = ROOT / "environments/gkm-inputs-osx-arm64.json"
SCHEMA = "gkm_localization.stable_rational_locus_class"


def validate_request(request, frame):
    require(set(request) == {"schema_version", "target", "class", "genus", "vertices", "edges",
                             "insertions"} and integer(request["schema_version"]) == 1,
            "Unrecognized fixed-locus request")
    frames = [f for f in frame["targets"] if f["target"] == request["target"]]
    require(len(frames) == 1, "Unknown target")
    target, = frames
    vertices, edges, insertions = (request[k] for k in ("vertices", "edges", "insertions"))
    require(isinstance(vertices, list) and isinstance(edges, list) and vertices and edges,
            "Expected a positive-degree connected graph")
    require(isinstance(insertions, list), "Expected ordered insertions")
    for row in insertions:
        require(isinstance(row, list) and len(row) == 2 and row[0] in target["basis"]
                and integer(row[1]) >= 0, "Invalid surface insertion or descendant power")
    marks, adjacency = [], [set() for _ in vertices]
    valence = [0] * len(vertices)
    for vertex in vertices:
        require(set(vertex) == {"genus", "image", "marks"} and integer(vertex["genus"]) == 0
                and 0 <= integer(vertex["image"]) < len(target["points"])
                and isinstance(vertex["marks"], list), "Invalid rational fixed vertex")
        marks.extend(integer(m) for m in vertex["marks"])
    require(sorted(marks) == list(range(1, len(insertions) + 1)),
            "Markings must assign every insertion exactly once")
    curves = {frozenset((e["source"], e["target"])): e["class"] for e in target["edges"]}
    full_degree = [0] * len(target["edges"][0]["class"])
    for edge in edges:
        require(isinstance(edge, list) and len(edge) == 3, "Invalid covered edge")
        v, w, d = map(integer, edge)
        require(0 <= v < len(vertices) and 0 <= w < len(vertices) and v != w and d > 0,
                "Invalid covered edge endpoints or multiplicity")
        wall = curves.get(frozenset((vertices[v]["image"], vertices[w]["image"])))
        require(wall is not None, "The fixed images do not bound an invariant curve")
        full_degree = [x + d*y for x, y in zip(full_degree, wall)]
        valence[v] += 1
        valence[w] += 1
        adjacency[v].add(w)
        adjacency[w].add(v)
    require([integer(d) for d in request["class"]] == full_degree, "Incorrect full curve class")
    seen, stack = {0}, [0]
    while stack:
        new = adjacency[stack.pop()] - seen
        seen.update(new)
        stack.extend(new)
    require(len(seen) == len(vertices), "Disconnected locus")
    require(integer(request["genus"]) == len(edges) + 1 - len(vertices), "Wrong arithmetic genus")
    require(all(val + len(v["marks"]) >= 3 for val, v in zip(valence, vertices)),
            "Unstable rational contracted vertex")
    return request, target


def profiles(arity, bound):
    """All ordered nonnegative flag powers whose sum fits the local dimension."""
    if bound < 0:
        return
    if arity == 0:
        yield ()
        return
    for first in range(bound + 1):
        for tail in profiles(arity - 1, bound - first):
            yield (first,) + tail


def encode(field, value):
    value = field(value)

    def terms(poly):
        return [[list(map(int, exponents)), [int(c.numerator()), int(c.denominator())]]
                for exponents, c in sorted(poly.dict().items())]

    return {"numerator": terms(value.numerator()), "denominator": terms(value.denominator())}


def stabilized_terms(packet):
    """Yield (character coefficient, raw admcycles class) on the stabilized target."""
    from admcycles import StableGraph, TautologicalRing
    from sage.all import PolynomialRing, QQ

    require((packet["kind"], packet["schema_version"]) == (SCHEMA, 1), "Wrong locus exchange")
    field = PolynomialRing(QQ, names=("x", "y")).fraction_field()
    legs = packet["legs"]
    graph = StableGraph([0] * len(legs), legs, [tuple(pair) for pair in packet["nodes"]])
    rings = [TautologicalRing(0, len(labels)) for labels in legs]
    for term in packet["terms"]:
        classes = []
        for ring, labels in zip(rings, legs):
            value = ring.fundamental_class()
            for local, label in enumerate(labels, 1):
                power = term["psi"][label - 1]
                if power:
                    value *= ring.psi(local) ** power
            classes.append(value)
        yield field_value(field, term["coefficient"]), graph.boundary_pushforward(classes)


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

    ring = LaurentPolynomialRing(ZZ, names=("x", "y"))
    field = PolynomialRing(QQ, names=("x", "y")).fraction_field()
    spec, = (spec for spec in target_specifications() if spec["id"] == frame["target"])
    target = toric_target_from_fan(Fan(cones=spec["cones"], rays=spec["rays"]), ring,
                                   curve_basis=spec["curves"], name=spec["id"])
    points = sorted(target.fixed_points())
    require(points == list(map(tuple, frame["points"])), "Changed fixed-point indexing")
    vertices, edges, insertions = (request[k] for k in ("vertices", "edges", "insertions"))
    graph = Graph(loops=True, multiedges=True)
    for i, vertex in enumerate(vertices):
        graph.add_edge(i, i, (0, set(vertex["marks"]), points[vertex["image"]]))
    graph.add_edges(edges)
    locus = StableMapGKM(graph, target)
    require(int(locus.genus()) == request["genus"] and list(map(int, locus.degree())) == request["class"],
            "Native genus or curve differs from the request")
    def key(v, w, d):
        return min(v, w), max(v, w), d

    require(Counter(key(*edge) for edge in locus.edges()) == Counter(key(*edge) for edge in edges),
            "Native edge set differs from the graph, including parallel covers")

    basis = {name: target.cohomology_class({
        p: ring(field_value(field, frame["basis_to_fixedpoint"][j][i])) for j, p in enumerate(points)
    }) for i, name in enumerate(frame["basis"])}
    submitted = [(power, basis[state]) for state, power in insertions]
    # A zero insertion or an excessive power may short-circuit the producer. Obtain
    # the geometric moving weights at unit insertions independently of this short circuit.
    bare = locus._localization_factors([(0, basis["unit"])] * len(submitted))
    actual = locus._localization_factors(submitted)
    symmetry = int(locus.automorphism_group_size())
    require(symmetry == bare["automorphism_denominator"] and symmetry > 0,
            "Changed native cover or graph automorphism factor")
    constant = field(bare["edge_contribution"] * bare["tangent_normalization"]
                     * actual["insertion_factor"]) / symmetry
    legs = [sorted(vertex["marks"]) for vertex in vertices]
    local_flags = [[] for _ in vertices]
    weight = {}
    nodes = []
    for index, (v, w, d) in enumerate(edges):
        pair = [len(submitted) + 2*index + side + 1 for side in range(2)]
        nodes.append(pair)
        for label, first, second in zip(pair, (v, w), (w, v)):
            legs[first].append(label)
            local_flags[first].append(label)
            weight[label] = field(target.curve_weight_cohom(locus.image(first), locus.image(second), d))
        require(weight[pair[0]] != 0 and weight[pair[0]] == -weight[pair[1]], "Invalid signed flags")
    source = {row["vertex"]: row for row in bare["source_vertices"]}
    eulers = [prod(map(field, source[v]["target_weights"])) for v in range(len(vertices))]
    factors = []
    for v, vertex in enumerate(vertices):
        row, flags = source[v], local_flags[v]
        require(set(locus.marked_points(v)) == set(vertex["marks"]) and
                Counter(map(field, row["incident_edge_weights"])) == Counter(weight[z] for z in flags),
                "Native markings or incident flag weights changed")
        constant /= eulers[v]
        marks = [submitted[m - 1][0] for m in sorted(vertex["marks"])]
        dim = len(legs[v]) - 3
        local = []
        for powers in profiles(len(flags), dim - sum(marks)):
            coefficient = prod(weight[label]**(-p - 1) for label, p in zip(flags, powers))
            total = sum(marks) + sum(powers)
            integral = (QQ(factorial(dim)) / prod(map(factorial, [*marks, *powers]))
                        if total == dim else 0)
            local.append((powers, coefficient, integral))
        factors.append(local)

    top, terms = field.zero(), []
    if constant:
        for combination in product(*factors):
            coeff = constant * prod(c for _, c, _ in combination)
            psi = [power for power, _ in submitted] + [0] * (2*len(edges))
            for (powers, _, _), flags in zip(combination, local_flags):
                for p, z in zip(powers, flags):
                    psi[z - 1] = p
            terms.append({"codimension": len(edges) + sum(psi), "psi": psi,
                          "coefficient": encode(field, coeff)})
            top += coeff * prod(c for _, _, c in combination)
    require(top == field(actual["total"]), "Top-degree product integral differs from native localization")
    return {"schema_version": 1, "kind": SCHEMA, "proof_status": "candidate_data",
            "normalization": "labelled raw gluing divided by native stable-map automorphisms",
            "source": pin, "sage": version, "admcycles": ADMCYCLES_VERSION,
            "exporter_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "coefficient_field": "Frac(QQ[x,y])",
            "factors": {"moving_edges": encode(field, bare["edge_contribution"]),
                        "tangent_normalization": encode(field, bare["tangent_normalization"]),
                        "insertions": encode(field, actual["insertion_factor"]),
                        "vertex_eulers": [encode(field, c) for c in eulers],
                        "flag_weights": [encode(field, weight[z]) for pair in nodes for z in pair]},
            "frame_sha256": frame_sha, "request": request, "legs": legs, "nodes": nodes,
            "automorphism_denominator": symmetry, "terms": terms, "native_integral": encode(field, top)}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("request", type=Path)
    parser.add_argument("--producer", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--check", action="store_true", help="Recompute and compare an existing output")
    args = parser.parse_args()
    producer, pin = producer_source(args.producer)
    raw = FRAME.read_bytes()
    frame = json.loads(raw, object_pairs_hook=unique_object)
    check_report(frame)
    request, target = validate_request(json.loads(args.request.read_bytes(), object_pairs_hook=unique_object), frame)
    with tempfile.TemporaryDirectory(prefix="gkm-stable-locus-") as temp:
        for key in ("DOT_SAGE", "ADMCYCLES_CACHE_DIR", "MPLCONFIGDIR", "XDG_CACHE_HOME"):
            path = Path(temp) / key
            path.mkdir()
            os.environ[key] = str(path)
        (Path(os.environ["DOT_SAGE"]) / "admcycles").mkdir()
        report = export(producer, pin, request, target, hashlib.sha256(raw).hexdigest())
    data = json.dumps(report, sort_keys=True, indent=2) + "\n"
    if args.check:
        submitted = json.loads(args.output.read_bytes(), object_pairs_hook=unique_object)
        require(json.dumps(submitted, sort_keys=True) == json.dumps(report, sort_keys=True),
                "Submitted class differs from native recomputation")
    else:
        args.output.write_text(data)


if __name__ == "__main__":
    main()
