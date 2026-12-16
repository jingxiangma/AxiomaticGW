#!/usr/bin/env python3
"""Archive all one-marked elliptic loci at twice the exceptional curve of F1.

The four insertion and integral entries follow the surface basis. Each raw
term carries the coefficient for the unit, including the native symmetry
denominator. Multiply by the corresponding insertion restriction for any
other basis state. The Hodge exponent and ordered flag powers live on the
unique elliptic source vertex, with the old mark first when present. For a
parallel-edge cycle the term lives on the ordered rational normalization.
These are candidate localization data, before geometric stabilization.
"""

import argparse
from collections import Counter
from functools import cache
import hashlib
import importlib.metadata
import json
from math import prod
import os
from pathlib import Path
import sys

from check_gkm_inputs import check_report, require, unique_object
from export_gkm_inputs import ADMCYCLES_VERSION, SAGE_VERSION, digest, producer_source, target_specifications
from gkm_elliptic_cover_class import _sage_workspace
from gkm_locus_inventory import canonical_incidence, record_json
from gkm_stable_locus_class import FRAME, encode, field_value, profiles


SCHEMA = "gkm_localization.hirzebruch_double_exceptional_elliptic"
TARGET = "X1"
CURVE = (2, 0)


@cache
def _elliptic_volumes(arity, valence):
    """Check the raw terms on Mbar(1,n) with admcycles, including lower powers."""
    from admcycles import TautologicalRing

    ring = TautologicalRing(1, arity)
    line = ring.lambdaclass(1)
    require((line**2).is_zero(), "Unexpected nonzero square of the Hodge line")
    rows = []
    for h in (0, 1):
        for powers in profiles(valence, arity - h):
            term = line**h
            for label, k in enumerate(powers, arity - valence + 1):
                term *= ring.psi(label)**k
            rows.append((h, powers, term.evaluate()))
    return rows


def _terms(field, vertices, factors, scale):
    """Keep the zero- and first-Hodge terms of the signed local smoothing product."""
    elliptic = []
    for vertex, (u, v, weights, _, source) in zip(vertices, factors):
        if vertex["genus"]:
            elliptic.append((u, v, weights, len(weights) + len(vertex["marks"])))
        else:
            # Every stable rational source in this class is trivalent.
            require(len(weights) + len(vertex["marks"]) <= 3, "Unexpected rational source")
            scale *= source
    if not elliptic:
        return [{"hodge": 0, "flags": [], "coefficient": encode(field, scale)}], scale
    (u, v, weights, arity), = elliptic
    terms, integral = [], field.zero()
    for h, powers, volume in _elliptic_volumes(arity, len(weights)):
        value = scale * (1 if h == 0 else -(u + v) / (u * v))
        value /= prod(w**(k + 1) for w, k in zip(weights, powers))
        terms.append({"hodge": h, "flags": list(powers), "coefficient": encode(field, value)})
        integral += value * volume
    return terms, integral


def _geometry(field, target, points, locus, vertices, edges, bare):
    """Align native factors with the canonical graph, preserving parallel flags."""
    # Each canonical cell is a singleton except for identical rational tips.
    def label(v):
        return int(locus.genus(v)), points.index(locus.image(v)), sorted(map(int, locus.marked_points(v)))

    ordered = sorted(locus.vertices(), key=label)
    require([label(v) for v in ordered] == [(v["genus"], v["image"], v["marks"]) for v in vertices],
            "Vertex labels disagree with canonical incidence")
    edge_rows = sorted([*sorted(ordered.index(v) for v in e["vertices"]), int(e["degree"]), field(e["factor"])]
                       for e in bare["edges"])
    require([e[:3] for e in edge_rows] == edges, "Changed native edge labelling")
    incident = [[] for _ in vertices]
    for i, j, d in edges:
        w = field(target.curve_weight_cohom(locus.image(ordered[i]), locus.image(ordered[j]), d))
        incident[i].append(w)
        incident[j].append(-w)
    source = {r["vertex"]: r for r in bare["source_vertices"]}
    tangent = {r["vertex"]: r for r in bare["tangent_vertices"]}
    factors = []
    for v, weights in zip(ordered, incident):
        row = source[v]
        u, w = map(field, row["target_weights"])
        require(Counter(weights) == Counter(map(field, row["incident_edge_weights"])),
                "Changed oriented smoothing weights")
        normalization = field(tangent[v]["factor"])
        require(normalization == (u * w)**len(weights), "Changed tangent normalization")
        factors.append((u, w, weights, normalization, field(row["factor"])))
    return [e[3] for e in edge_rows], factors


def _row(field, target, points, locus, states):
    vertices, edges = canonical_incidence(locus, points)
    key = digest({"target": TARGET, "vertices": vertices, "edges": edges})
    marked, = (i for i, v in enumerate(vertices) if v["marks"] == [1])
    # The native evaluator short-circuits on a zero restriction. Obtain its
    # full geometric factors on the unpruned unit locus before any insertion.
    bare = locus._localization_factors()
    symmetry = int(locus.automorphism_group_size())
    require(symmetry == bare["automorphism_denominator"] > 0, "Invalid native symmetry")
    moving, factors = _geometry(field, target, points, locus, vertices, edges, bare)
    edge = prod(moving)
    tangent = prod(v[3] for v in factors)
    source = prod(v[4] for v in factors)
    require((edge, tangent, source) == tuple(field(bare[k]) for k in
            ("edge_contribution", "tangent_normalization", "source_curve_factor")),
            "Local factors do not multiply to native products")
    terms, integral = _terms(field, vertices, factors, edge * tangent / symmetry)
    require(integral == field(bare["total"]) == edge * tangent * source / symmetry,
            "Raw Hodge and cotangent integral differs from native localization")
    insertions, totals = [], []
    for state in states:
        actual = locus._localization_factors([(0, state)])
        insertion = field(state(points[vertices[marked]["image"]]))
        require(insertion == field(actual["insertion_factor"]), "Changed insertion restriction")
        value = field(actual["total"])
        require(value == insertion * integral, "Wrong marked integral")
        insertions.append(insertion)
        totals.append(value)

    def entries(values):
        return [encode(field, x) for x in values]

    return {"id": key, "vertices": vertices, "edges": edges, "marked_vertex": marked,
            "automorphism_denominator": symmetry, "edge_factors": entries(moving),
            "vertex_factors": [{"target_weights": entries((u, v)), "incident_edge_weights": entries(weights),
                                "tangent_normalization": encode(field, norm), "source_factor": encode(field, src)}
                               for u, v, weights, norm, src in factors],
            "edge_contribution": encode(field, edge), "tangent_normalization": encode(field, tangent),
            "source_curve_factor": encode(field, source), "insertions": entries(insertions),
            "terms": terms, "native_integral": entries(totals)}, totals


def _export(producer, pin, frame, frame_sha):
    from sage.all import Fan, LaurentPolynomialRing, PolynomialRing, QQ, ZZ, vector
    from sage.version import version
    from admcycles.admcycles import set_online_lookup, set_online_lookup_default

    require(version == SAGE_VERSION and importlib.metadata.version("admcycles") == ADMCYCLES_VERSION,
            "Review Sage/admcycles version")
    set_online_lookup(False)
    set_online_lookup_default(False)
    sys.path.insert(0, str(producer))
    try:
        import gkm_localization
        from gkm_localization import StableMapsGKM, toric_target_from_fan
    finally:
        sys.path.pop(0)
    require(Path(gkm_localization.__file__).resolve().parent == producer / "gkm_localization",
            "Imported a different producer")
    spec, = (s for s in target_specifications() if s["id"] == TARGET)
    ring = LaurentPolynomialRing(ZZ, names=("x", "y"))
    field = PolynomialRing(QQ, names=("x", "y")).fraction_field()
    target = toric_target_from_fan(Fan(cones=spec["cones"], rays=spec["rays"]), ring,
                                   curve_basis=spec["curves"], name=TARGET)
    points = sorted(target.fixed_points())
    require(points == list(map(tuple, frame["points"])) and frame["basis"] == ["unit", "H", "E1", "pt"],
            "Changed fixed-point or surface basis ordering")
    states = [target.cohomology_class({
        p: ring(field_value(field, frame["basis_to_fixedpoint"][j][i])) for j, p in enumerate(points)
    }) for i in range(len(frame["basis"]))]
    beta = vector(ZZ, CURVE)
    maps = StableMapsGKM(target)
    rows, totals = {}, [field.zero()] * len(states)
    for locus in maps.fixed_loci(1, 1, beta):
        require(locus.genus() == 1 and locus.marked_points() == 1 and locus.degree() == beta,
                "Changed genus, arity or curve")
        row, values = _row(field, target, points, locus, states)
        require(row["id"] not in rows, "Duplicate native fixed locus")
        rows[row["id"]] = row
        totals = [x + y for x, y in zip(totals, values)]
    require(len(rows) == 16, "Changed native fixed-locus count")
    for state, total in zip(states, totals):
        require(total == field(maps.integrate(1, 1, beta, [(0, state)])), "Changed native total")
    return {"schema_version": 1, "kind": SCHEMA, "proof_status": "candidate_data",
            "source": pin, "sage": version, "admcycles": ADMCYCLES_VERSION,
            "cache_ephemeral": True, "online_lookup": False,
            "frame_sha256": frame_sha, "exporter_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "target": TARGET, "class": list(CURVE), "genus": 1, "powers": [0], "basis": frame["basis"],
            "native_count": len(rows), "loci": [rows[k] for k in sorted(rows)],
            "native_integral": [encode(field, x) for x in totals]}


def export(checkout):
    """Verify the source pin and surface frame before using the offline Sage environment."""
    producer, pin = producer_source(Path(checkout))
    raw = FRAME.read_bytes()
    frames = json.loads(raw, object_pairs_hook=unique_object)
    check_report(frames)
    frame, = (s for s in frames["targets"] if s["target"] == TARGET)
    tmp = Path(_sage_workspace().name)
    keys = ("DOT_SAGE", "ADMCYCLES_CACHE_DIR", "MPLCONFIGDIR", "XDG_CACHE_HOME")
    old = {key: os.environ.get(key) for key in keys}
    try:
        for key in keys:
            (tmp / key).mkdir(exist_ok=True)
            os.environ[key] = str(tmp / key)
        (tmp / "DOT_SAGE" / "admcycles").mkdir(exist_ok=True)
        return _export(producer, pin, frame, hashlib.sha256(raw).hexdigest())
    finally:
        for key, value in old.items():
            if value is None:
                os.environ.pop(key, None)
            else:
                os.environ[key] = value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--producer", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--check", action="store_true", help="Compare the native recomputation to the archive")
    args = parser.parse_args()
    try:
        packet = export(args.producer)
        record_json(args.output, packet, args.check)
    except (ValueError, OSError, TypeError, KeyError) as error:
        parser.exit(1, str(error) + "\n")


if __name__ == "__main__":
    main()
