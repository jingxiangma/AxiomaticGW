#!/usr/bin/env python3
"""Replay the two codimension-three classical graph weights against original full-stable PPZ rows."""
import argparse
import importlib.metadata
import itertools
import json
import math
import os
from pathlib import Path
import tempfile

from export_admcycles_hodge_certificate import (
    INPUT_SHA256, REPOSITORY, dependencies, digest, graph_key, graph_source, incidence_key,
    require, validate_packet,
)
from export_admcycles_hodge_isomorphisms import WITNESS, WITNESS_SHA, term
from export_gkm_hodge_boundary_square import rational_vec, vec

DEFAULT = REPOSITORY / "AxiomaticGW/GKM/Fixtures/GenusTwoClassicalCubicRows.lean"


def automorphisms(graph):
    genus, kap = graph["genus"], graph["kappa"]
    ends, flags = graph["endpoints"], graph["half_psi"]
    leg, = graph["leg_vertices"]
    count = 0
    for vp in itertools.permutations(range(len(genus))):
        if vp[leg] != leg or any((genus[v], kap[v]) != (genus[w], kap[w])
                                 for v, w in enumerate(vp)):
            continue
        for ep in itertools.permutations(range(len(ends))):
            for swap in itertools.product((0, 1), repeat=len(ends)):
                if all(vp[ends[e][b]] == ends[k][b ^ swap[e]]
                       and flags[e][b] == flags[k][b ^ swap[e]]
                       for e, k in enumerate(ep) for b in (0, 1)):
                    count += 1
    return count


def graph_weight(graph, b, c):
    """Extract the b³ and c coefficients of the same total-degree-three graph."""
    value = b.parent().one()
    for k1, k2, k3, k4 in graph["kappa"]:
        value *= 0 if k2 or k4 else b**k1 * c**k3 / math.factorial(k1) / math.factorial(k3)
    value *= [1, -b, b**2 / 2, -b**3 / 6 - c][graph["leg_psi"][0]]
    for p, q in graph["half_psi"]:
        edge = b**3 / 3 - c if p == q else b**3 / 6 + c
        value *= [b, -b**2 / 2, edge][p+q]
    return value / automorphisms(graph)


def canonical_key(graph):
    """A complete isomorphism invariant for one marked, unoriented multigraphs."""
    def with_vertices(order):
        vertices = tuple((graph["genus"][v], tuple(graph["kappa"][v]), v == graph["leg_vertices"][0])
                         for v in order)
        edges = [tuple(sorted((order.index(v), p) for v, p in zip(edge, flags)))
                 for edge, flags in zip(graph["endpoints"], graph["half_psi"])]
        return vertices, graph["leg_psi"][0], tuple(sorted(edges))
    return min(with_vertices(order) for order in itertools.permutations(range(len(graph["genus"]))))


def connected(n, edges):
    reached = {0}
    while True:
        new = reached | {v for edge in edges if reached.intersection(edge) for v in edge}
        if new == reached:
            return len(new) == n
        reached = new


def verify_graph_frame(graphs, degree=3):
    """Enumerate every one-marked genus-two decoration at the supplied total degree."""
    viable, excess = set(), set()
    # Every stable vertex contributes at least one to ∑(2g_v−2+val_v) = 3.
    for n in range(1, 4):
        vertices = range(n)
        edge_types = tuple(itertools.combinations_with_replacement(vertices, 2))
        for e in range(n-1, degree + 1):
            for edges in itertools.combinations_with_replacement(edge_types, e):
                if not connected(n, edges):
                    continue
                for genus in itertools.product(range(3), repeat=n):
                    if sum(genus)+e+1-n != 2:
                        continue
                    for marking in vertices:
                        valence = [int(v == marking)+sum(edge.count(v) for edge in edges)
                                   for v in vertices]
                        if any(2*g+m < 3 for g, m in zip(genus, valence)):
                            continue
                        slots = [(v, d) for v in vertices for d in range(1, degree + 1)]
                        slots += [(marking, 1)] + [(v, 1) for edge in edges for v in edge]
                        for count in range(degree - e + 1):
                            for insertion in itertools.combinations_with_replacement(range(len(slots)), count):
                                if sum(slots[j][1] for j in insertion) != degree-e:
                                    continue
                                powers = [insertion.count(j) for j in range(len(slots))]
                                degrees = [sum(slots[j][1] for j in insertion if slots[j][0] == v)
                                           for v in vertices]
                                graph = {"genus": genus, "leg_vertices": [marking], "endpoints": edges,
                                         "kappa": [powers[degree*v:degree*v+degree]+[0]*(4-degree)
                                                   for v in vertices],
                                         "leg_psi": [powers[degree*n]],
                                         "half_psi": [powers[degree*n+1+2*i:degree*n+3+2*i] for i in range(e)]}
                                allowed = all(d <= 3*g-3+m for d,g,m in zip(degrees,genus,valence))
                                (viable if allowed else excess).add(canonical_key(graph))
    require(not viable.intersection(excess), "Some eligible isomorphism has dimensional excess")
    if degree == 3:
        require((len(viable), len(excess)) == (49, 13), "Unexpected cubic frame")
    require(viable == {canonical_key(g) for g in graphs}, "A native graph was omitted or added")
    return len(viable), len(excess)


def search():
    from sage.all import QQ, identity_matrix, matrix, vector
    from sage.version import version
    from admcycles import StableGraph, TautologicalRing, admcycles, stable_graph, tautological_ring
    from admcycles.DR import algebra, relations
    from admcycles.DR.moduli import MODULI_ST

    require(version == "10.9" and importlib.metadata.version("admcycles") == "1.4",
            "Review the pinned Sage and admcycles versions")
    pins = json.loads((REPOSITORY / "environments/genus-one-psi-exploration.json").read_text())
    for module in (admcycles, stable_graph, tautological_ring, algebra, relations):
        path = Path(module.__file__)
        require(digest(path) == pins["producer_source_sha256"][path.name],
                f"Review the source pin for {path.name}")
    admcycles.set_online_lookup(False)
    admcycles.set_online_lookup_default(False)
    require(all(not f.go_online for f in (admcycles.generating_indices, admcycles.genstobasis,
                                          admcycles.FZ_conjecture_holds)), "Online lookup active")
    shared, source = dependencies()
    path = REPOSITORY / "environments/admcycles-hodge-strata-candidates.json"
    require(digest(path) == INPUT_SHA256 and digest(WITNESS) == WITNESS_SHA, "Held archive changed")
    packet = validate_packet(json.loads(path.read_text()), shared, source)
    reps = json.loads(WITNESS.read_text())["representatives"]
    ids, incidences = {}, {}
    for pair in packet["pairs"]:
        for component in pair["components"]:
            for item in component["terms"]:
                graph = item["graph"]
                ids.setdefault(graph_key(graph), len(ids))
                incidences.setdefault(incidence_key(graph), len(incidences))

    ring = TautologicalRing(2, 1, moduli="st", base_ring=QQ)
    l1, l2 = (ring.lambdaclass(i, pull=True) for i in (1, 2))
    hodge = (l1*l2).vector(3)
    basis = list(identity_matrix(QQ, 49).rows())
    positions = {}
    for product, pair in [(l1*l2, 5), (l2*l1, 7)]:
        components, _ = source.encode_class(product, 3, QQ, shared.rational)
        require(components == packet["pairs"][pair]["components"], "Held product changed")
        for decorated in product._terms.values():
            for (kap, psi), coefficient in zip(decorated.poly.monom, decorated.poly.coeff):
                if coefficient:
                    key = graph_key(source.graph_packet(decorated.gamma, kap, psi))
                    positions[key] = basis.index(ring(decorated.gamma, kappa=kap, psi=psi).vector(3))
    rep_indices = [positions[graph_key(term(packet, r["source_reference"])["graph"])] for r in reps]
    require(len(set(rep_indices)) == 44, "The 44 held representatives must remain distinct")

    graphs, cubic, first = [], [], []
    for v in basis:
        element = ring.from_vector(v, 3)
        components, _ = source.encode_class(element, 3, QQ, shared.rational)
        terms = components[3]["terms"]
        require(element.vector(3) == v and len(terms) == 1 and terms[0]["coefficient"] == [1, 1],
                "A raw generator must be exactly the unit column")
        g = terms[0]["graph"]
        graphs.append(g)
        cubic.append(graph_weight(g, QQ(0), QQ(1)))
        first.append(graph_weight(g, QQ(1), QQ(0)))
    verify_graph_frame(graphs)
    boundary = ring(StableGraph([0, 0], [[1, 2, 3, 4], [5, 6, 7]],
                                [(2, 3), (4, 5), (6, 7)])).vector(3)
    args = (2, 3, (1,), MODULI_ST)
    originals = relations.FZ_matrix(*args)
    require(matrix(QQ, list(relations.interior_FZ(*args)) +
                   list(relations.boundary_FZ(*args))) == originals,
            "The original interior and boundary generators changed")
    rows = matrix(QQ, [algebra.convert_vector_to_monomial_basis(v, *args) for v in originals])
    require(rows.dimensions() == (101, 49) and len(relations.interior_FZ(*args)) == 22,
            "The original cubic row frame changed")
    # Prefer sparse original rows when choosing pivots, then restore their native order.
    order = sorted(range(101), key=lambda j: (rows[j].hamming_weight(), sum(map(abs, rows[j])), j))
    pivots = rows.matrix_from_rows(order)
    witnesses = []
    for residual in [2880*hodge - boundary, vector(QQ, cubic) - 120*hodge]:
        weights = vector(QQ, 101)
        for j, multiplier in zip(order, pivots.solve_left(residual)):
            weights[j] = multiplier
        require(weights*rows == residual, "Original PPZ witness did not replay")
        witnesses.append(weights)
    require(vector(QQ, first) == 576*hodge, "The three linear generators differ in free strata")
    return {"shared": shared, "incidences": incidences, "ids": ids, "graphs": graphs,
            "rep_indices": rep_indices, "hodge": hodge, "first": first, "cubic": cubic,
            "basis": basis, "boundary": boundary, "witnesses": witnesses, "rows": rows}


def render(data):
    shared = data["shared"]
    graph_names, definitions, graph_exprs = [], [], []
    for j, graph in enumerate(data["graphs"]):
        inc = data["incidences"].get(incidence_key(graph))
        if inc is None:
            from export_admcycles_hodge_certificate import incidence_source
            inc = f"Extra{j}"
            definitions.append(incidence_source(inc, graph, shared))
        source_id = data["ids"].get(graph_key(graph))
        if source_id is None:
            source_id = f"Extra{j}"
            definitions.append(graph_source(source_id, graph, shared, inc))
        graph_names.append(f"rawGraph{source_id}")
        graph_exprs.append(f"DecoratedStableGraph.toDecoration rawIncidence{inc}Candidate\n"
                           f"      rawIncidence{inc}Valid rawGraph{source_id}Exponents")
    def multiline(items):
        return "![" + ",\n    ".join(items) + "]"
    profiles = []
    for graph in data["graphs"]:
        vertices = ", ".join(str(tuple([g]+k[:3])) for g,k in zip(graph["genus"],graph["kappa"]))
        flags = ", ".join(map(str,map(tuple,graph["half_psi"])))
        profiles.append(f'⟨[{vertices}], {graph["leg_psi"][0]}, [{flags}], {automorphisms(graph)}⟩')
    ids = [j for j in range(101) if any(w[j] for w in data["witnesses"])]
    rows = "![\n    " + ",\n    ".join(rational_vec(data["rows"][j]) for j in ids) + "]"
    weights = [rational_vec([w[j] for j in ids]) for w in data["witnesses"]]
    return f'''/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.AdmcyclesHodgeStrataIsomorphisms

/-! # Original full-stable cubic PPZ certificates on the one-marked genus-two curve

Generated by `scripts/export_gkm_hodge_cubic.py` with Sage 10.9 and admcycles 1.4.
The {len(ids)} selected rows are identified by their original indices among the 22 interior
and 79 boundary generators. The 49 source columns are exactly the viable classes
in an independent enumeration of 62 decorations with 13 component-dimension excesses.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GenusTwoClassicalCubicRows
open AdmcyclesHodgeStrataCandidates RelationCertificate

{os.linesep.join(definitions)}
/-- Decorated representatives in the exact generating-vector order of admcycles. -/
def representative : Fin 49 → DecoratedStableGraph (Fin 1) :=
  {multiline(graph_exprs)}

/-- Raw gluing pushforwards of the 49 represented graphs. -/
def columns : Fin 49 → TautologicalStratum 2 (Fin 1) :=
  {vec(graph_names)}

/-- Positions of all 44 graph classes in the two archived Hodge products. -/
def indices : Fin 44 → Fin 49 :=
  {vec(data["rep_indices"])}

/-- External coordinates of the (1,2) Hodge product. -/
def hodge : Coordinates 49 :=
  {rational_vec(data["hodge"])}

/-- Graph weights of three infinitesimal linear generators, including their factorial. -/
def triple : Coordinates 49 :=
  {rational_vec(data["first"])}

/-- Graph weights of one infinitesimal cubic generator, including its two-flag signs. -/
def cubic : Coordinates 49 :=
  {rational_vec(data["cubic"])}

/-- The raw separating edge with one rational loop on each side. -/
def boundary : Coordinates 49 := Pi.single {data["basis"].index(data["boundary"])} 1

/-- Indices in the original unsimplified PPZ relation matrix. -/
def rowIndices : Fin {len(ids)} → Fin 101 :=
  {vec(ids)}

/-- The original rows used by at least one certificate, without rescaling. -/
def rows : Fin {len(ids)} → Coordinates 49 :=
  {rows}

/-- The PPZ row multipliers for `2880 • hodge - boundary`. -/
def boundaryWitness : Certificate {len(ids)} := ⟨
  {weights[0]}⟩

/-- The PPZ row multipliers for `cubic - 120 • hodge`. -/
def cubicWitness : Certificate {len(ids)} := ⟨
  {weights[1]}⟩

/-- Geometric boundary residual in every original coordinate. -/
theorem boundary_checked : check rows ((2880 : ℚ) • hodge - boundary) boundaryWitness = true := by
  decide +kernel

/-- The genuine cubic logarithm residual in every original coordinate. -/
theorem cubic_checked : check rows (cubic - (120 : ℚ) • hodge) cubicWitness = true := by
  decide +kernel

theorem triple_checked : triple = (576 : ℚ) • hodge := by
  funext j
  revert j
  decide +kernel

/-- Genus and κ₁,κ₂,κ₃ multiplicities, the external ψ power, the ordered pair of ψ
powers at each node and the order of the decorated graph automorphism group. -/
structure Profile where
  /-- The genus and the powers of κ₁, κ₂ and κ₃ at each vertex, in vertex order. -/
  vertices : List (ℕ × ℕ × ℕ × ℕ)
  /-- The ψ exponent at the external marking. -/
  marking : ℕ
  /-- The ordered ψ exponents of the two flags of each edge, in edge order. -/
  flags : List (ℕ × ℕ)
  /-- The order of the decorated graph automorphism group. -/
  symmetry : ℕ
deriving DecidableEq

/-- The integer decorations and symmetry orders in the 49-column cubic frame. -/
def profiles : Fin 49 → Profile :=
  {multiline(profiles)}

end AxiomaticGW.GKM.GenusTwoClassicalCubicRows
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=DEFAULT)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="gkm-hodge-cubic-") as temporary:
        for key in ("DOT_SAGE", "ADMCYCLES_CACHE_DIR", "MPLCONFIGDIR", "XDG_CACHE_HOME"):
            location = Path(temporary) / key
            location.mkdir()
            os.environ[key] = str(location)
        (Path(os.environ["DOT_SAGE"]) / "admcycles").mkdir()
        output = render(search())
    if args.check:
        require(args.output.read_text() == output, "Held cubic certificate differs from its source")
        print("Matched both cubic witnesses, all 49 columns and both ordered Hodge packets.")
    else:
        args.output.write_text(output)


if __name__ == "__main__":
    main()
