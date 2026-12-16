#!/usr/bin/env python3
"""Export all ordered two-marked genus-one primary loci of class 2E on F1.

Each term is a class on the product of stable source vertices, before
stabilization. Its flag lists follow vertex order and then edge order,
with an empty list at each unstable vertex. The Hodge exponent belongs
to the unique elliptic vertex, or is zero on a cycle. The coefficient
includes the graph denominator and both unit insertions. The two rows
of restrictions and both indices of the integral use the toric basis.
"""

import argparse
from functools import cache
import hashlib
from itertools import product
from math import prod
from pathlib import Path

from check_gkm_hirzebruch_first import native_target
from check_gkm_inputs import require
from export_gkm_inputs import digest
from gkm_hirzebruch_elliptic_export import CURVE, TARGET, _elliptic_volumes, _geometry
from gkm_locus_inventory import canonical_incidence, record_json
from gkm_stable_locus_class import encode, field_value, profiles


SCHEMA = "gkm_localization.hirzebruch_double_exceptional_pair"


@cache
def _rational_volumes(arity, valence):
    """Keep lower degrees on a four-pointed rational source as well as the top."""
    from admcycles import TautologicalRing

    ring = TautologicalRing(0, arity)
    rows = []
    for powers in profiles(valence, arity - 3):
        term = ring.fundamental_class()
        for label, k in enumerate(powers, arity - valence + 1):
            term *= ring.psi(label)**k
        rows.append((0, powers, term.evaluate()))
    return rows


def _vertex(vertex, factor):
    u, v, weights, _, source = factor
    arity = len(weights) + len(vertex["marks"])
    genus = vertex["genus"]
    if genus == 0 and arity < 3:
        # A moving tip or unmarked bivalent node has no moduli factor.
        return [(0, (), source, 1)]
    volumes = _elliptic_volumes if genus else _rational_volumes
    rows = []
    for h, powers, volume in volumes(arity, len(weights)):
        value = 1 / (u * v) if not genus else (1 if h == 0 else -(u + v) / (u * v))
        value /= prod(w**(k + 1) for w, k in zip(weights, powers))
        rows.append((h, powers, value, volume))
    require(sum(c * degree for _, _, c, degree in rows) == source,
            "Stable vertex integral differs from the native source factor")
    return rows


def _terms(field, vertices, factors, scale):
    """Take the product of ordered vertex expansions before integrating any factor."""
    terms, integral = [], field.zero()
    choices = [_vertex(v, f) for v, f in zip(vertices, factors)]
    for local in product(*choices):
        value = scale * prod(c for _, _, c, _ in local)
        terms.append({"hodge": sum(h for h, _, _, _ in local),
                      "flags": [list(k) for _, k, _, _ in local],
                      "coefficient": encode(field, value)})
        integral += value * prod(volume for _, _, _, volume in local)
    return terms, integral


def _matrix(field, values):
    return [[encode(field, entry) for entry in row] for row in values]


def _row(field, points, locus, states):
    vertices, edges = canonical_incidence(locus, points)
    key = digest({"target": TARGET, "vertices": vertices, "edges": edges})
    marks = {m: i for i, v in enumerate(vertices) for m in v["marks"]}
    require(sorted(m for v in vertices for m in v["marks"]) == [1, 2], "Invalid label inventory")
    marked = [marks[1], marks[2]]
    # The unit computation is unpruned, including when a requested restriction vanishes.
    bare = locus._localization_factors()
    symmetry = int(locus.automorphism_group_size())
    require(symmetry == bare["automorphism_denominator"] > 0, "Invalid native symmetry")
    moving, factors = _geometry(field, locus._X, points, locus, vertices, edges, bare)
    edge = prod(moving)
    tangent = prod(v[3] for v in factors)
    source = prod(v[4] for v in factors)
    require((edge, tangent, source) == tuple(field(bare[k]) for k in
            ("edge_contribution", "tangent_normalization", "source_curve_factor")),
            "Local factors do not multiply to native products")
    terms, integral = _terms(field, vertices, factors, edge * tangent / symmetry)
    require(integral == field(bare["total"]) == edge * tangent * source / symmetry,
            "Raw source integral differs from native localization")
    insertions = [[field(s(points[vertices[m]["image"]])) for s in states] for m in marked]
    totals = []
    for i, first in enumerate(states):
        values = []
        for j, second in enumerate(states):
            actual = locus._localization_factors([(0, first), (0, second)])
            insertion = insertions[0][i] * insertions[1][j]
            require(insertion == field(actual["insertion_factor"]), "Changed ordered restriction product")
            value = field(actual["total"])
            require(value == insertion * integral, f"Incorrect ordered integral at {key} for {(i, j)}")
            values.append(value)
        totals.append(values)

    def entries(values):
        return [encode(field, x) for x in values]

    return {"id": key, "vertices": vertices, "edges": edges, "marked_vertices": marked,
            "automorphism_denominator": symmetry, "edge_factors": entries(moving),
            "vertex_factors": [{"target_weights": entries((u, v)), "incident_edge_weights": entries(weights),
                                "tangent_normalization": encode(field, norm), "source_factor": encode(field, src)}
                               for u, v, weights, norm, src in factors],
            "edge_contribution": encode(field, edge), "tangent_normalization": encode(field, tangent),
            "source_curve_factor": encode(field, source), "insertions": _matrix(field, insertions),
            "terms": terms, "native_integral": _matrix(field, totals)}, totals


def _export(frame, source, field, points, beta, maps, state):
    basis = frame["basis"]
    states = [state([field_value(field, row[i]) for row in frame["basis_to_fixedpoint"]])
              for i in range(len(basis))]
    rows = {}
    totals = [[field.zero() for _ in states] for _ in states]
    for locus in maps.fixed_loci(1, 2, beta):
        require(locus.genus() == 1 and locus.marked_points() == 2 and locus.degree() == beta,
                "Changed genus, arity or full curve")
        row, values = _row(field, points, locus, states)
        require(row["id"] not in rows, "Duplicate native fixed locus")
        rows[row["id"]] = row
        for i, j in product(range(len(states)), repeat=2):
            totals[i][j] += values[i][j]
    require(len(rows) == 40, "Changed native fixed-locus count")
    for i, j in product(range(len(states)), repeat=2):
        actual = maps.integrate(1, 2, beta, [(0, states[i]), (0, states[j])])
        require(totals[i][j] == field(actual), f"Changed ordered total at {(i, j)}")
    return {"schema_version": 1, "kind": SCHEMA, "proof_status": "candidate_data",
            "source": source["producer"], **source["environment"],
            "cache_ephemeral": True, "online_lookup": False, "frame_sha256": source["state_bundle_sha256"],
            "exporter_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "target": TARGET, "class": list(CURVE), "genus": 1, "powers": [0, 0], "basis": basis,
            "native_count": len(rows), "loci": [rows[k] for k in sorted(rows)],
            "native_integral": _matrix(field, totals)}


def export(checkout):
    """Validate the pinned checkout and fan before opening the offline Sage workspace."""
    with native_target(Path(checkout)) as (frame, source, native):
        return _export(frame, source, *native)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--producer", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--check", action="store_true", help="Compare to an existing archive")
    args = parser.parse_args()
    try:
        record_json(args.output, export(args.producer), args.check)
    except (ValueError, OSError, TypeError, KeyError) as error:
        parser.exit(1, str(error) + "\n")


if __name__ == "__main__":
    main()
