#!/usr/bin/env python3
"""Export or verify the thirty genus-two, one-marked primary loci of 2E on F1.

A row represents the product of its vertex expansions, scaled by the moving
edge product, tangent normalization and the chosen insertion, divided by the
automorphism denominator. At a stable vertex, hodge=[i,j] means lambda_i
times lambda_j in the order of the two target weights. Flag exponents follow
the edge list, including repeated flags. At unstable vertices flags=[] and
the sole term is the native scalar. Nothing is discarded because of a zero
integral or a vanishing restriction. Stabilization and comparison to a virtual
pushforward are separate from these candidate source classes.
"""

import argparse
from collections import Counter
from itertools import permutations, product
import json
from math import factorial, prod
from pathlib import Path

from check_gkm_hirzebruch_first import native_target
from check_gkm_inputs import RationalFunction as RF, check_report, require
from export_gkm_inputs import digest
from gkm_hirzebruch_elliptic_export import CURVE, TARGET, _geometry
from gkm_hirzebruch_elliptic_validation import _entries, _rational, moving_sources
from gkm_hirzebruch_pair_validation import _moment
from gkm_hodge_reduction import reduction
from gkm_hodge_vertex_certificate import rows as hodge_rows
from gkm_locus_inventory import canonical_incidence, record_json
import gkm_novikov_action as exchange
from gkm_plane_primitive_calibration import reduced
import gkm_semisimple_action as jet
from gkm_stable_locus_class import encode, field_value, profiles
from gkm_stable_locus_replay import fraction


SCHEMA = "gkm_localization.hirzebruch_double_exceptional_marked"
DIRECTORY = Path(__file__).resolve().parents[1] / "environments"
ARCHIVE = DIRECTORY / "gkm-hirzebruch-two/marked.json"
# Same eight seeds as ExceptionalGenusTwoVertexValues.seed.
HODGE_SHA256 = "b4f9fd9de26dd7a6b0ba783023060e26964bc872b94b6e6cfb307076a53223a4"


def _shapes(p, q):
    """The genus-two end, elliptic pair and parallel sectors, in Lean slot order."""
    double = [(0, 1, 2)]
    chain = [(0, 1, 1), (1, 2, 1)]
    star = [(0, 1, 1), (0, 2, 1)]
    for m in range(2):
        yield [(2, p), (0, q)], double, m
    for m in range(3):
        yield [(2, p), (0, q), (0, p)], chain, m
    for m in range(2):
        yield [(2, p), (0, q), (0, q)], star, m
    yield [(1, p), (1, q)], double, 0
    for m in range(3):
        yield [(1, p), (1, q), (0, p)], chain, m
    for m in range(2):
        yield [(0, p), (1, q), (1, q)], star, m
    for m in range(2):
        yield [(1, p), (0, q)], [(0, 1, 1), (0, 1, 1)], m


def _edges(covers, numbering):
    return sorted([*sorted((numbering[i], numbering[j])), d] for i, j, d in covers)


def supports():
    """Canonical labelled multigraphs and the three distinct symmetry factors."""
    for reverse, (p, q) in enumerate(((1, 3), (3, 1))):
        for slot, (labels, covers, mark) in enumerate(_shapes(p, q)):
            order = sorted(range(len(labels)), key=lambda i: (*labels[i], i == mark))
            vertices = [{"genus": labels[i][0], "image": labels[i][1], "marks": [1] if i == mark else []}
                        for i in order]
            edges = _edges(covers, [order.index(i) for i in range(len(order))])
            vertex = sum([vertices[i] for i in perm] == vertices and _edges(edges, perm) == edges
                         for perm in permutations(range(len(vertices))))
            parallel = prod(factorial(n) for n in Counter(map(tuple, edges)).values())
            deck = prod(e[2] for e in edges)
            key = digest({"target": TARGET, "vertices": vertices, "edges": edges})
            yield bool(reverse), slot, {"id": key, "vertices": vertices, "edges": edges,
                "marked_vertex": order.index(mark), "vertex_order": vertex, "parallel_order": parallel,
                "deck_order": deck, "automorphism_denominator": vertex * parallel * deck}


def ordered_rows(packet):
    """Read a validated packet in the two wall orientations and slots 0..14."""
    rows = {r["id"]: r for r in packet["loci"]}
    for reverse, slot, graph in supports():
        yield reverse, slot, rows[graph["id"]]


def _metadata(source, basis):
    return {"schema_version": 1, "kind": SCHEMA, "proof_status": "candidate_data",
            "source": source["producer"], **source["environment"],
            "cache_ephemeral": True, "online_lookup": False, "frame_sha256": source["state_bundle_sha256"],
            "exporter_sha256": jet.sha(Path(__file__).read_bytes()),
            "target": TARGET, "class": list(CURVE), "genus": 2, "powers": [0], "basis": basis,
            "native_count": 30}


def _vertex_terms(field, vertex, factor):
    """Keep every local degree, expanding the two signed Hodge polynomials separately."""
    u, v, flags, _, source = factor
    g = vertex["genus"]
    dim = 3*g - 3 + len(vertex["marks"]) + len(flags)
    if dim < 0:
        return [{"hodge": [0, 0], "flags": [], "coefficient": encode(field, source)}]
    result = []
    for i, j in product(range(g+1), repeat=2):
        hodge = (-1)**(i+j) * u**(g-1-i) * v**(g-1-j)
        for powers in profiles(len(flags), dim-i-j):
            scalar = hodge / prod(w**(k+1) for w, k in zip(flags, powers))
            result.append({"hodge": [i, j], "flags": list(powers), "coefficient": encode(field, scalar)})
    return result


def _row(field, points, locus, states):
    vertices, edges = canonical_incidence(locus, points)
    key = digest({"target": TARGET, "vertices": vertices, "edges": edges})
    marked, = (i for i, v in enumerate(vertices) if v["marks"] == [1])
    # The producer can prune a zero insertion before returning the local factors.
    bare = locus._localization_factors()
    vertex = locus._tree_automorphism_count()
    if vertex is None:
        vertex = len(locus._G.automorphism_group(edge_labels=True))
    parallel = int(locus._parallel_edge_permutation_count())
    deck = prod(int(locus.edge_degree(e)) for e in locus.edges())
    symmetry = int(vertex) * parallel * deck
    require(symmetry == bare["automorphism_denominator"] > 0, "Invalid native symmetry")
    moving, factors = _geometry(field, locus._X, points, locus, vertices, edges, bare)
    edge, tangent, source = prod(moving), prod(f[3] for f in factors), prod(f[4] for f in factors)
    require((edge, tangent, source) == tuple(field(bare[k]) for k in
            ("edge_contribution", "tangent_normalization", "source_curve_factor")),
            "Native products disagree with local factors")
    integral = edge * tangent * source / symmetry
    require(integral == field(bare["total"]), "Incorrect unit integral")
    insertions, totals = [], []
    for state in states:
        actual = locus._localization_factors([(0, state)])
        insertion = field(state(points[vertices[marked]["image"]]))
        require(insertion == field(actual["insertion_factor"]), "Changed insertion restriction")
        value = field(actual["total"])
        require(value == insertion * integral, "Incorrect native integral")
        insertions.append(insertion)
        totals.append(value)

    def entries(values):
        return [encode(field, x) for x in values]

    return {"id": key, "vertices": vertices, "edges": edges, "marked_vertex": marked,
            "vertex_order": int(vertex), "parallel_order": parallel, "deck_order": deck,
            "automorphism_denominator": symmetry, "edge_factors": entries(moving),
            "vertex_factors": [{"target_weights": entries((u, v)), "incident_edge_weights": entries(weights),
                                "tangent_normalization": encode(field, norm), "source_factor": encode(field, src)}
                               for u, v, weights, norm, src in factors],
            "edge_contribution": encode(field, edge), "tangent_normalization": encode(field, tangent),
            "source_curve_factor": encode(field, source), "insertions": entries(insertions),
            "vertex_terms": [_vertex_terms(field, v, f) for v, f in zip(vertices, factors)],
            "native_integral": entries(totals)}, totals


def export(checkout):
    """Use the pinned Sage producer and an isolated offline admcycles workspace."""
    with native_target(Path(checkout)) as (frame, source, native):
        field, points, beta, maps, state = native
        states = [state([field_value(field, row[i]) for row in frame["basis_to_fixedpoint"]])
                  for i in range(len(frame["basis"]))]
        rows, totals = {}, [field.zero()] * len(states)
        for locus in maps.fixed_loci(2, 1, beta):
            require(locus.genus() == 2 and locus.marked_points() == 1 and locus.degree() == beta,
                    "Changed genus, arity or full curve")
            row, values = _row(field, points, locus, states)
            require(row["id"] not in rows, "Duplicate native fixed locus")
            rows[row["id"]] = row
            totals = [a+b for a, b in zip(totals, values)]
        require(len(rows) == 30, "Changed native locus count")
        for insertion, total in zip(states, totals):
            require(total == field(maps.integrate(2, 1, beta, [(0, insertion)])), "Changed native total")
        return {**_metadata(source, frame["basis"]), "loci": [rows[k] for k in sorted(rows)],
                "native_integral": [encode(field, x) for x in totals]}


def _profile(vertex, weights, chars, euler, moment):
    """Recover every coefficient from toric data before applying any Hodge moments."""
    genus = vertex["genus"]
    arity = len(vertex["marks"]) + len(weights)
    dim = 3*genus - 3 + arity
    if dim < 0:
        yield [0, 0], [], _rational(weights, euler, bool(vertex["marks"])), 1
        return
    # Pull out the common Euler power and divide by the two Hodge weights.
    initial = jet.power(euler, genus) / euler
    for i, j in product(range(genus+1), repeat=2):
        hodge = initial * (-1)**(i+j) / (jet.power(chars[0], i) * jet.power(chars[1], j))
        for powers in product(range(dim+1), repeat=len(weights)):
            if sum(powers) + i + j > dim:
                continue
            scalar = hodge / prod(jet.power(w, k+1) for w, k in zip(weights, powers))
            if genus == 2:
                volume = moment((i, j), [0] * len(vertex["marks"]) + list(powers))
            elif i + j == 2:
                volume = 0  # lambda_1^2 vanishes on the elliptic vertex.
            else:
                volume = _moment(genus, arity, i+j, powers)
            yield [i, j], list(powers), scalar, volume


def _check_vertex(terms, source, factor, moment):
    vertex, weights, _, euler, recorded = source
    chars = list(map(fraction, factor["target_weights"]))
    expected = list(_profile(vertex, weights, chars, euler, moment))
    require(isinstance(terms, list) and len(terms) == len(expected), "Incomplete vertex class")
    integral = RF.constant(0)
    for term, (indices, flags, scalar, volume) in zip(terms, expected):
        require(isinstance(term, dict) and set(term) == {"hodge", "flags", "coefficient"}
                and exchange.same([term["hodge"], term["flags"]], [indices, flags]),
                "Changed ordered Hodge indices or flag powers")
        require(fraction(term["coefficient"]) == scalar, "Incorrect local class coefficient")
        if volume:
            integral = reduced(integral + scalar * volume)
    require(integral == recorded, "Incorrect vertex source integral")


def _verify_row(frame, graph, row, moment):
    require(isinstance(row, dict) and set(row) == {*graph, "edge_factors", "vertex_factors",
            "edge_contribution", "tangent_normalization", "source_curve_factor", "insertions",
            "vertex_terms", "native_integral"} and exchange.same({k: row[k] for k in graph}, graph),
            "Changed marked graph, symmetry, or digest order")
    point = row["vertices"][row["marked_vertex"]]["image"]
    states = list(map(RF.from_json, frame["basis_to_fixedpoint"][point]))
    _entries(row, "insertions", states)
    scale, sources = moving_sources(frame, row)
    terms = row["vertex_terms"]
    require(isinstance(terms, list) and len(terms) == len(sources), "Incomplete vertex list")
    for local, source, factor in zip(terms, sources, row["vertex_factors"]):
        _check_vertex(local, source, factor, moment)
    total = prod(s[-1] for s in sources)
    require(fraction(row["source_curve_factor"]) == total, "Incorrect source product")
    return _entries(row, "native_integral", [scale * total * a for a in states])


def validate(raw: bytes, request=None):
    """Verify all thirty candidate classes over QQ(x,y) without Sage or network access."""
    expected = exchange.request(TARGET, 3, 2)
    require(request is None or exchange.same(request, expected), "Changed cubic calibration request")
    bundle = jet.decode(jet.INPUT.read_bytes())
    check_report(bundle)
    frame, = (f for f in bundle["targets"] if f["target"] == TARGET)
    metadata = _metadata(expected["source"], expected["surface_basis"])
    packet = jet.decode(raw)
    require(isinstance(packet, dict) and set(packet) == {*metadata, "loci", "native_integral"}
            and exchange.same({k: packet[k] for k in metadata}, metadata),
            "Changed marked schema, pins or request")
    rows = packet["loci"]
    require(isinstance(rows, list) and len(rows) == 30, "Changed marked locus count")
    seeds = (DIRECTORY / "gkm-hodge-reduction-exceptional-cubic.json").read_bytes()
    require(jet.sha(seeds) == HODGE_SHA256, "Changed genus-two moment ledger")
    moment = reduction(hodge_rows(jet.decode(seeds)["seeds"]))
    graphs = sorted((g for _, _, g in supports()), key=lambda g: g["id"])
    totals = [_verify_row(frame, graph, row, moment) for graph, row in zip(graphs, rows)]
    _entries(packet, "native_integral", [sum(column) for column in zip(*totals)])
    return packet


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--producer", type=Path, help="Recompute the archive with pinned Sage and admcycles")
    parser.add_argument("--output", type=Path, default=ARCHIVE)
    parser.add_argument("--check", action="store_true", help="Compare a recomputation to the held archive")
    args = parser.parse_args()
    try:
        if args.producer is not None:
            packet = export(args.producer)
            validate(json.dumps(packet).encode())
            record_json(args.output, packet, args.check)
        else:
            validate(args.output.read_bytes())
        print("Verified 30 genus-two one-marked 2E source classes and their four basis integrals on F1.")
    except (ValueError, OSError, TypeError, KeyError) as error:
        parser.exit(1, str(error) + "\n")


if __name__ == "__main__":
    main()
