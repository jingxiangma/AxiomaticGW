#!/usr/bin/env python3
"""Enumerate one labelled surface query with the pinned native fixed_loci method.

The inventory includes every map returned by that method. Only exact zero
insertion restrictions and degree excess on supported stable rational vertices
exclude an otherwise possible class. --classes writes each supported request
and its raw stabilized class packet for the existing Lean replay.
"""

import argparse
from collections import Counter, defaultdict
import hashlib
import importlib.metadata
import json
import os
from pathlib import Path
import sys
import tempfile

from check_gkm_inputs import check_report, integer, unique_object
from export_gkm_inputs import ADMCYCLES_VERSION, SAGE_VERSION, digest, producer_source, require, target_specifications
from gkm_stable_locus_class import FRAME, export, field_value, validate_request


STATUS = ("zero_insertion", "uncovered", "zero_vertex_degree", "supported_candidate")
KIND = "gkm_localization.fixed_locus_inventory"


def validate_query(query, frames):
    require(isinstance(query, dict) and set(query) == {"target", "class", "genus", "insertions", "schema_version"}
            and integer(query["schema_version"]) == 1, "Unrecognized inventory query")
    require(integer(query["genus"]) >= 0, "Negative genus")
    targets = [f for f in frames["targets"] if f["target"] == query["target"]]
    require(len(targets) == 1, "Unknown surface")
    target, = targets
    require(isinstance(query["class"], list) and len(query["class"]) == len(target["edges"][0]["class"])
            and all(integer(x) >= 0 for x in query["class"]), "Invalid full effective curve")
    require(isinstance(query["insertions"], list) and all(
        isinstance(entry, list) and len(entry) == 2 and entry[0] in target["basis"]
        and integer(entry[1]) >= 0 for entry in query["insertions"]), "Invalid labelled insertions")
    return target


def canonical_incidence(locus, points):
    """Canonically number a marked, fixed-point-coloured multigraph, preserving edge degrees."""
    from sage.all import Graph

    # Subdivide each edge. Separate partition cells encode vertex labels and edge
    # degrees, including indistinguishable parallel covers. The subdivision is simple.
    subdivision = Graph()
    cells = defaultdict(list)
    labels = {}
    for v in locus.vertices():
        labels[v] = (int(locus.genus(v)), points.index(locus.image(v)), tuple(sorted(map(int, locus.marked_points(v)))))
        cells[(0, *labels[v])].append((0, v))
        subdivision.add_vertex((0, v))
    for j, edge in enumerate(locus.edges()):
        v, w = locus.edge_vertices(edge)
        require(v != w, "A moving cover cannot join a fixed point to itself")
        cells[(1, int(locus.edge_degree(edge)))].append((1, j))
        subdivision.add_edges([((0, v), (1, j)), ((0, w), (1, j))])
    require(subdivision.is_connected(), "Disconnected graph in the native support")
    _, numbering = subdivision.canonical_label(partition=[cells[k] for k in sorted(cells)],
                                               certificate=True, algorithm="sage")
    ordered = sorted(locus.vertices(), key=lambda v: numbering[(0, v)])
    number = {v: i for i, v in enumerate(ordered)}
    vertices = [{"genus": labels[v][0], "image": labels[v][1], "marks": list(labels[v][2])}
                for v in ordered]
    edges = []
    for edge in locus.edges():
        v, w = locus.edge_vertices(edge)
        edges.append([*sorted((number[v], number[w])), int(locus.edge_degree(edge))])
    return vertices, sorted(edges)


def classify(request, zero_marks):
    """Give a class-level reason using only labelled localization data."""
    vertices, edges = request["vertices"], request["edges"]
    valence = Counter(v for left, right, _ in edges for v in (left, right))
    issues, excess = [], []
    if not edges:
        issues.append({"kind": "degree_zero_contracted_map"})
    for v, vertex in enumerate(vertices):
        g, marks = vertex["genus"], vertex["marks"]
        arity = valence[v] + len(marks)
        if g:
            issues.append({"kind": "positive_vertex_genus", "vertex": v, "genus": g})
        if 2*g - 2 + arity <= 0:
            issues.append({"kind": "unstable_contracted_vertex", "vertex": v, "arity": arity})
        elif g == 0:
            old_degree = sum(request["insertions"][m - 1][1] for m in marks)
            if old_degree > arity - 3:
                excess.append({"vertex": v, "old_psi_degree": old_degree, "dimension": arity - 3})
    if zero_marks:
        status = "zero_insertion"
    elif issues:
        status = "uncovered"
    elif excess:
        status = "zero_vertex_degree"
    else:
        status = "supported_candidate"
    return {"status": status, "zero_marks": zero_marks, "unsupported_geometry": issues,
            "rational_vertex_excess": excess}


def enumerate_query(producer, pin, query, frames, frame_sha):
    from sage.all import Fan, LaurentPolynomialRing, PolynomialRing, QQ, ZZ, vector
    from sage.version import version
    from admcycles.admcycles import set_online_lookup, set_online_lookup_default

    frame = validate_query(query, frames)
    require(version == SAGE_VERSION and importlib.metadata.version("admcycles") == ADMCYCLES_VERSION,
            "Review Sage/admcycles version")
    set_online_lookup(False)
    set_online_lookup_default(False)
    sys.path.insert(0, str(producer))
    import gkm_localization
    from gkm_localization import StableMapsGKM, toric_target_from_fan
    require(Path(gkm_localization.__file__).resolve().parent == producer / "gkm_localization",
            "Imported a different producer")

    spec, = (s for s in target_specifications() if s["id"] == query["target"])
    ring = LaurentPolynomialRing(ZZ, names=("x", "y"))
    field = PolynomialRing(QQ, names=("x", "y")).fraction_field()
    target = toric_target_from_fan(Fan(cones=spec["cones"], rays=spec["rays"]), ring,
                                   curve_basis=spec["curves"], name=spec["id"])
    points = sorted(target.fixed_points())
    require(points == [tuple(p) for p in frame["points"]], "Changed fixed-point indexing")
    classes = {name: target.cohomology_class({
        p: ring(field_value(field, frame["basis_to_fixedpoint"][j][i])) for j, p in enumerate(points)
    }) for i, name in enumerate(frame["basis"]) if any(s == name for s, _ in query["insertions"])}
    n = len(query["insertions"])
    native = StableMapsGKM(target).fixed_loci(query["genus"], n, vector(ZZ, query["class"]))
    rows = {}
    for locus in native:
        require(int(locus.genus()) == query["genus"] and int(locus.marked_points()) == n,
                "Native locus has different genus or arity")
        vertices, edges = canonical_incidence(locus, points)
        labels = sorted(label for vertex in vertices for label in vertex["marks"])
        require(labels == list(range(1, n+1)), "Native marking incidence is incomplete or repeated")
        arithmetic_genus = sum(v["genus"] for v in vertices) + len(edges) + 1 - len(vertices)
        require(arithmetic_genus == query["genus"], "Decoded locus has different arithmetic genus")
        # The native degree() of a contracted map can be the scalar zero even
        # for targets with a vector curve lattice.
        native_degree = list(map(int, locus.degree())) if edges else [0] * len(query["class"])
        require(native_degree == query["class"], "Native curve differs from the requested full class")
        request = {**query, "vertices": vertices, "edges": edges}
        zero_marks = [i for i, (state, _) in enumerate(query["insertions"], 1)
                      if classes[state](locus.marked_point_image(i)) == 0]
        evidence = classify(request, zero_marks)
        if evidence["status"] == "supported_candidate":
            validate_request(request, frames)
        key = digest({"target": query["target"], "vertices": vertices, "edges": edges})
        require(key not in rows, "Native enumeration returned an isomorphic duplicate")
        rows[key] = {"id": key, "request": request, **evidence}
    counts = Counter(row["status"] for row in rows.values())
    return {"schema_version": 1, "kind": KIND, "query": query, "source": pin,
            "sage": version, "admcycles": ADMCYCLES_VERSION, "frame_sha256": frame_sha,
            "exporter_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "native_count": len(native), "counts": {s: counts[s] for s in STATUS},
            "complete_relative_to_native_enumeration": counts["uncovered"] == 0,
            "loci": [rows[k] for k in sorted(rows)]}


def record_json(path, value, check):
    if check:
        held = json.loads(path.read_bytes(), object_pairs_hook=unique_object)
        require(json.dumps(held, sort_keys=True) == json.dumps(value, sort_keys=True),
                f"{path.name} differs from native recomputation")
    else:
        path.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("query", type=Path)
    parser.add_argument("--producer", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--classes", type=Path, help="Directory for the supported native class requests and packets")
    parser.add_argument("--check", action="store_true", help="Recompute and compare the inventory")
    args = parser.parse_args()
    producer, pin = producer_source(args.producer)
    raw = FRAME.read_bytes()
    frames = json.loads(raw, object_pairs_hook=unique_object)
    check_report(frames)
    frame_sha = hashlib.sha256(raw).hexdigest()
    query = json.loads(args.query.read_bytes(), object_pairs_hook=unique_object)
    frame = validate_query(query, frames)
    with tempfile.TemporaryDirectory(prefix="gkm-locus-inventory-") as temp:
        for key in ("DOT_SAGE", "ADMCYCLES_CACHE_DIR", "MPLCONFIGDIR", "XDG_CACHE_HOME"):
            path = Path(temp) / key
            path.mkdir()
            os.environ[key] = str(path)
        (Path(os.environ["DOT_SAGE"]) / "admcycles").mkdir()
        inventory = enumerate_query(producer, pin, query, frames, frame_sha)
        record_json(args.output, inventory, args.check)
        if args.classes is not None:
            if not args.check:
                args.classes.mkdir(exist_ok=True, parents=True)
            for row in inventory["loci"]:
                if row["status"] == "supported_candidate":
                    request = row["request"]
                    packet = export(producer, pin, request, frame, frame_sha)
                    record_json(args.classes / (row["id"] + "-request.json"), request, args.check)
                    record_json(args.classes / (row["id"] + ".json"), packet, args.check)


if __name__ == "__main__":
    main()
