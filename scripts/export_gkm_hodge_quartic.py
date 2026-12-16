#!/usr/bin/env python3
"""Search the one-marked genus-two full-stable top-degree PPZ rows and bind the native Hodge packet."""
import argparse
import importlib.metadata
import json
import math
import os
from pathlib import Path
import tempfile

from export_admcycles_hodge_certificate import (
    INPUT_SHA256, REPOSITORY, dependencies, digest, graph_key, graph_source, incidence_key,
    incidence_source, require, validate_packet,
)
from export_gkm_hodge_boundary_square import lean_number, rational_vec, vec
from export_gkm_hodge_cubic import automorphisms, verify_graph_frame

OUTPUT = REPOSITORY / "AxiomaticGW/GKM/Fixtures/GenusTwoClassicalQuarticRows.lean"


def weight(graph, b, c):
    value = b.parent().one()
    for k1, k2, k3, k4 in graph["kappa"]:
        if k2 or k4:
            return b.parent().zero()
        value *= b**k1*c**k3 / math.factorial(k1) / math.factorial(k3)
    leg = [1, -b, b**2/2, -b**3/6-c, b**4/24+b*c]
    value *= leg[graph["leg_psi"][0]]
    for p, q in graph["half_psi"]:
        quadratic = b**3/3-c if p == q else b**3/6+c
        cubic = -b**4/8 if p*q else -b**4/24-b*c
        value *= [b, -b**2/2, quadratic, cubic][p+q]
    return value / automorphisms(graph)


def search():
    from sage.all import QQ, identity_matrix, matrix, vector
    from sage.version import version
    from admcycles import TautologicalRing, admcycles, stable_graph, tautological_ring
    from admcycles.DR import algebra, relations
    from admcycles.DR.moduli import MODULI_ST

    require(version == "10.9" and importlib.metadata.version("admcycles") == "1.4",
            "Review the Sage and admcycles pins")
    pins = json.loads((REPOSITORY / "environments/genus-one-psi-exploration.json").read_text())
    for module in (admcycles, stable_graph, tautological_ring, algebra, relations):
        path = Path(module.__file__)
        require(digest(path) == pins["producer_source_sha256"][path.name], f"Changed {path.name}")
    admcycles.set_online_lookup(False)
    admcycles.set_online_lookup_default(False)
    require(all(not f.go_online for f in (admcycles.generating_indices, admcycles.genstobasis,
                                          admcycles.FZ_conjecture_holds)), "Online lookup active")
    shared, source = dependencies()
    path = REPOSITORY / "environments/admcycles-hodge-strata-candidates.json"
    require(digest(path) == INPUT_SHA256, "Changed raw Hodge packet")
    packet = validate_packet(json.loads(path.read_text()), shared, source)
    ids, incidence = {}, {}
    for pair in packet["pairs"]:
        for component in pair["components"]:
            for term in component["terms"]:
                graph = term["graph"]
                ids.setdefault(graph_key(graph), len(ids))
                incidence.setdefault(incidence_key(graph), len(incidence))

    ring = TautologicalRing(2, 1, moduli="st", base_ring=QQ)
    total = ring.lambdaclass(2, pull=True)**2
    hodge = total.vector(4)
    source_packet, _ = source.encode_class(total, 4, QQ, shared.rational)
    require(source_packet == packet["pairs"][8]["components"], "Original (2,2) occurrences changed")
    unit = list(identity_matrix(QQ, 92).rows())
    positions = {}
    for term in total._terms.values():
        for (kap, psi), coefficient in zip(term.poly.monom, term.poly.coeff):
            if coefficient:
                source_graph = source.graph_packet(term.gamma, kap, psi)
                monomial = ring(term.gamma, kappa=kap, psi=psi).vector(4)
                positions[graph_key(source_graph)] = unit.index(monomial)
    occurrences = [positions[graph_key(term["graph"])] for term in source_packet[4]["terms"]]
    require(len(occurrences) == 252, "The source multiplicity changed")
    graphs, fourth, mixed = [], [], []
    for v in unit:
        element = ring.from_vector(v, 4)
        parts, _ = source.encode_class(element, 4, QQ, shared.rational)
        terms = parts[4]["terms"]
        require(element.vector(4) == v and len(terms) == 1 and terms[0]["coefficient"] == [1, 1],
                "Changed native coordinate frame")
        graph = terms[0]["graph"]
        graphs.append(graph)
        first = weight(graph, QQ(1), QQ(0))
        fourth.append(first)
        mixed.append(weight(graph, QQ(1), QQ(1))-first)
    viable, excess = verify_graph_frame(graphs, 4)
    require(vector(QQ, fourth) == 3456*hodge, "Four linear generators do not agree in free strata")
    args = (2, 4, (1,), MODULI_ST)
    original = relations.FZ_matrix(*args)
    interior, boundary = relations.interior_FZ(*args), relations.boundary_FZ(*args)
    require(matrix(QQ, list(interior)+list(boundary)) == original, "Original order changed")
    rows = matrix(QQ, [algebra.convert_vector_to_monomial_basis(v, *args) for v in original])
    require(rows.dimensions() == (359, 92), "Original top-degree graph frame changed")
    order = sorted(range(359), key=lambda j: (rows[j].hamming_weight(), sum(map(abs, rows[j])), j))
    pivots = rows.matrix_from_rows(order)
    witnesses = []
    for target in (hodge, vector(QQ, mixed)):
        weights = vector(QQ, 359)
        for j, z in zip(order, pivots.solve_left(target)):
            weights[j] = z
        require(weights*rows == target, "Top-degree PPZ certificate failed")
        witnesses.append(weights)
    return {"graphs": graphs, "ids": ids, "incidence": incidence, "shared": shared,
            "interior": len(interior), "viable": viable, "excess": excess, "hodge": hodge,
            "fourth": fourth, "mixed": mixed, "rows": rows, "witnesses": witnesses,
            "occurrences": occurrences}


def render(data):
    names, exprs, definitions, profiles = [], [], [], []
    counts = dict(data["incidence"])
    for j, graph in enumerate(data["graphs"]):
        incidence = incidence_key(graph)
        if incidence not in counts:
            counts[incidence] = f"Top{j}"
            definitions.append(incidence_source(counts[incidence], graph, data["shared"]))
        inc = counts[incidence]
        k = data["ids"].get(graph_key(graph))
        if k is None:
            k = f"Top{j}"
            definitions.append(graph_source(k, graph, data["shared"], inc))
        names.append(f"rawGraph{k}")
        exprs.append(f"DecoratedStableGraph.toDecoration rawIncidence{inc}Candidate\n"
                     f"      rawIncidence{inc}Valid rawGraph{k}Exponents")
        vertices = ", ".join(str(tuple([g]+k)) for g,k in zip(graph["genus"],graph["kappa"]))
        flags = ", ".join(map(str,map(tuple,graph["half_psi"])))
        profiles.append(f"⟨[{vertices}], {graph['leg_psi'][0]}, [{flags}], {automorphisms(graph)}⟩")
    selected = [j for j in range(359) if any(w[j] for w in data["witnesses"])]
    def multiline(items):
        return "![\n    "+",\n    ".join(items)+"]"
    entries = []
    for k in range(92):
        nonzero = [f"({r}, {lean_number(data['rows'][j,k])})" for r,j in enumerate(selected)
                   if data["rows"][j,k] != 0]
        entries.append(vec(nonzero)[1:])  # A Lean list in the field of finite pairs.
    columns = multiline(entries)
    weights = [rational_vec([w[j] for j in selected]) for w in data["witnesses"]]
    return f'''/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.AdmcyclesHodgeStrataIsomorphisms

/-! # The degree-four original PPZ relations for the genus-two one-marked toric graph

Generated by `scripts/export_gkm_hodge_quartic.py` with Sage 10.9 and admcycles 1.4.
The {len(selected)} selected rows retain their indices among the {data["interior"]} original interior and
{359-data["interior"]} boundary generators. Independent enumeration gives {data["viable"]} viable graphs and
{data["excess"]} further decorations with component-dimension excess.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GenusTwoClassicalQuarticRows
open AdmcyclesHodgeStrataCandidates RelationCertificate

{os.linesep.join(definitions)}
/-- Decorated representatives in the exact generating-vector order of admcycles. -/
def representative : Fin 92 → DecoratedStableGraph (Fin 1) :=
  {multiline(exprs)}

/-- Raw gluing pushforwards of the 92 represented graphs. -/
def columns : Fin 92 → TautologicalStratum 2 (Fin 1) :=
  {vec(names)}

set_option maxRecDepth 6000 in
/-- The original, ungrouped 252 occurrences in λ₂². -/
def indices : Fin 252 → Fin 92 :=
  {vec(data["occurrences"])}

/-- Coordinates of λ₂² in the original 92-column frame. -/
def hodge : Coordinates 92 :=
  {rational_vec(data["hodge"])}

/-- Four insertions of the linear logarithm with their factorial. -/
def fourth : Coordinates 92 :=
  {rational_vec(data["fourth"])}

/-- One linear and one cubic logarithm with both orders retained. -/
def mixed : Coordinates 92 :=
  {rational_vec(data["mixed"])}

/-- Indices of the selected rows in the original unsimplified PPZ relation matrix. -/
def rowIndices : Fin {len(selected)} → Fin 359 :=
  {vec(selected)}

/-- Nonzero row entries per original column. This transposed encoding avoids
performing thousands of multiplications by zero during kernel replay. -/
def entries : Fin 92 → List (Fin {len(selected)} × ℚ) :=
  {columns}

/-- The selected PPZ relation rows reconstructed from the sparse column entries. -/
def rows (r : Fin {len(selected)}) (j : Fin 92) : ℚ :=
  ((entries j).map fun p ↦ if r = p.1 then p.2 else 0).sum

/-- The PPZ row multipliers for the Hodge coordinates `hodge`. -/
def hodgeWitness : Certificate {len(selected)} := ⟨
  {weights[0]}⟩

/-- The PPZ row multipliers for the mixed logarithmic coordinates `mixed`. -/
def mixedWitness : Certificate {len(selected)} := ⟨
  {weights[1]}⟩

private theorem column_dot (w : Certificate {len(selected)}) (xs : List (Fin {len(selected)} × ℚ)) :
    (∑ r, w.weights r * (xs.map fun p ↦ if r = p.1 then p.2 else 0).sum) =
      (xs.map fun p ↦ w.weights p.1 * p.2).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, mul_zero, Finset.sum_const_zero]
  | cons p t ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem replay (q : Coordinates 92) (w : Certificate {len(selected)})
    (h : ∀ j, ((entries j).map fun p ↦ w.weights p.1 * p.2).sum = q j) :
    check rows q w = true := by
  apply (check_eq_true_iff _ _ _).mpr
  funext j
  exact (column_dot w (entries j)).trans (h j)

/-- Both complete top-degree coordinates are checked against the original matrix. -/
theorem hodge_checked : check rows hodge hodgeWitness = true := by
  apply replay
  decide +kernel

theorem mixed_checked : check rows mixed mixedWitness = true := by
  apply replay
  decide +kernel

theorem fourth_checked : fourth = (3456 : ℚ) • hodge := by funext j; revert j; decide +kernel

/-- Genus and all four kappa powers, the marking, the node powers and the decorated symmetry. -/
structure Profile where
  /-- The genus and the powers of κ₁ through κ₄ at each vertex, in vertex order. -/
  vertices : List (ℕ × ℕ × ℕ × ℕ × ℕ)
  /-- The ψ exponent at the external marking. -/
  marking : ℕ
  /-- The ordered ψ exponents of the two flags of each edge, in edge order. -/
  flags : List (ℕ × ℕ)
  /-- The order of the decorated graph automorphism group. -/
  symmetry : ℕ
deriving DecidableEq

/-- The integer decorations and symmetry orders in the 92-column quartic frame. -/
def profiles : Fin 92 → Profile :=
  {multiline(profiles)}

end AxiomaticGW.GKM.GenusTwoClassicalQuarticRows
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="gkm-hodge-quartic-") as temporary:
        for key in ("DOT_SAGE", "ADMCYCLES_CACHE_DIR", "MPLCONFIGDIR", "XDG_CACHE_HOME"):
            location = Path(temporary) / key
            location.mkdir()
            os.environ[key] = str(location)
        (Path(os.environ["DOT_SAGE"]) / "admcycles").mkdir()
        output = render(search())
    if args.check:
        require(args.output.read_text() == output, "Held quartic rows differ from source")
        print("Matched both original witnesses, 92 column weights and 252 ordered occurrences.")
    else:
        args.output.write_text(output)


if __name__ == "__main__":
    main()
