#!/usr/bin/env python3
"""Reproduce the unmarked genus-two top frame and monomial FZ rows offline.

Run with conda run -n axiomatic-gw-sage python -B scripts/check_gkm_unmarked_genus_two.py
"""
import argparse
from importlib.metadata import version
from itertools import permutations
import os
from pathlib import Path
import tempfile

from admcycles_smoke import EXPECTED_ADMCYCLES, EXPECTED_SAGE, require


# UnmarkedGenusTwoColumns and the first 17 entries of UnmarkedGenusTwoWeights.
# Vertex = (genus, kappa_1, kappa_2, kappa_3), edge = (v, w, psi_v, psi_w).
# The last two fields are the decorated symmetry and 5760 times the RAW integral.
E, K, R = (1, 0, 0, 0), (1, 1, 0, 0), (0, 0, 0, 0)
BRIDGE, LOOP = (0, 1, 0, 0), (0, 0, 0, 0)
COLUMNS = (
    ([(2, 0, 0, 1)], [], 1, 5),
    ([(2, 1, 1, 0)], [], 1, 24),
    ([(2, 3, 0, 0)], [], 1, 86),
    ([K, K], [BRIDGE], 2, 10),
    ([K, E], [(0, 1, 0, 1)], 1, 10),
    ([E, E], [(0, 1, 1, 1)], 2, 10),
    ([(1, 0, 1, 0)], [LOOP], 2, 240),
    ([(1, 2, 0, 0)], [LOOP], 2, 720),
    ([K], [(0, 0, 1, 0)], 1, 480),
    ([E], [(0, 0, 2, 0)], 1, 240),
    ([E], [(0, 0, 1, 1)], 2, 240),
    ([K, R], [BRIDGE, (1, 1, 0, 0)], 2, 240),
    ([E, R], [(0, 1, 1, 0), (1, 1, 0, 0)], 2, 240),
    ([(0, 1, 0, 0)], [LOOP, LOOP], 8, 5760),
    ([R], [LOOP, (0, 0, 1, 0)], 2, 5760),
    ([R, R], [BRIDGE, LOOP, (1, 1, 0, 0)], 8, 5760),
    ([R, R], [BRIDGE] * 3, 12, 5760),
)

# Zero-based FZ indices in the ordinary kappa monomial coordinates above.
SELECTED = {
    0: [0, -60, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    2: [0, -30, -30, 42, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    5: [51840, 17280, -1800, -3600, 27720, 0, 864, 360, -2520, 0, 0, 360, 0, -18, 0, 0, 0],
}


def orbit(vertices, edges):
    """Forget vertex, edge and branch numbering, retaining each power at its endpoint."""
    def label(order):
        points = tuple(vertices[v] for v in order)
        nodes = [tuple(sorted(((order.index(v), a), (order.index(w), b))))
                 for v, w, a, b in edges]
        return points, tuple(sorted(nodes))
    return min(label(order) for order in permutations(range(len(vertices))))


def decorated_column(generator):
    term, = generator._terms.values()
    (kappa, psi), = term.poly.monom
    graph = term.gamma
    require(term.poly.coeff == [1] and not graph.list_markings(), "Expected an unmarked raw generator")
    require(len(kappa) == graph.num_verts() and all(not any(k[3:]) for k in kappa),
            "Unexpected kappa decoration")
    require(set(psi) <= {h for edge in graph.edges() for h in edge}, "Unexpected psi label")
    vertices = [(genus, *(list(k[:3]) + [0] * 3)[:3]) for genus, k in zip(graph.genera(), kappa)]
    edges = [(graph.vertex(v), graph.vertex(w), psi.get(v, 0), psi.get(w, 0))
             for v, w in graph.edges()]
    # The undecorated graph can have more symmetries, e.g. the loop with one psi.
    return orbit(vertices, edges), term.automorphism_number()


def lean_source():
    """Bind the computational reference to the ordered Lean representatives and rows."""
    vertices = [vs for vs, _, _, _ in COLUMNS]
    incidence = [es for _, es, _, _ in COLUMNS]
    symmetry = [n for _, _, n, _ in COLUMNS]
    masses = [n for _, _, _, n in COLUMNS] + [0] * 7
    coordinates = [row + [0] * 7 for row in SELECTED.values()]
    return f"""import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoRelations
open AxiomaticGW AxiomaticGW.GKM.UnmarkedGenusTwo
def nodes (g : DecoratedStableGraph (Fin 0)) :=
  List.ofFn fun e ↦ ((g.graph.endpoint e 0).val, (g.graph.endpoint e 1).val,
    g.halfEdgePsiPower e 0, g.halfEdgePsiPower e 1)

example : (List.ofFn fun i ↦ (profiles i).vertices).take 17 = {vertices} := by decide +kernel
example : (List.ofFn fun i ↦ nodes (representative i)).take 17 = {incidence} := by decide +kernel
example : (List.ofFn fun i ↦ (profiles i).symmetry).take 17 = {symmetry} := by decide +kernel
example : List.ofFn mass = {masses} := by decide +kernel
example : (List.ofFn fun i ↦ List.ofFn (rows i)) = {coordinates} := by decide +kernel
"""


def check():
    from sage.all import QQ, identity_matrix, matrix, vector
    from sage.version import version as sage_version
    from admcycles import TautologicalRing, admcycles
    from admcycles.DR.algebra import convert_vector_to_monomial_basis
    from admcycles.DR.moduli import MODULI_ST
    from admcycles.DR.relations import FZ_matrix

    require(sage_version == EXPECTED_SAGE and version("admcycles") == EXPECTED_ADMCYCLES,
            f"Unexpected Sage {sage_version} or admcycles {version('admcycles')}")
    admcycles.set_online_lookup(False)
    admcycles.set_online_lookup_default(False)
    require(all(not f.go_online for f in (admcycles.generating_indices, admcycles.genstobasis,
                                          admcycles.FZ_conjecture_holds)), "Online lookup active")

    ring = TautologicalRing(2, 0, moduli="st", base_ring=QQ)
    generators = ring.generators(3)
    require(len(generators) == len(COLUMNS), "Unexpected unmarked top frame size")
    basis = identity_matrix(QQ, len(COLUMNS))
    masses = []
    for j, (generator, (vertices, edges, symmetry, mass)) in enumerate(zip(generators, COLUMNS)):
        require(generator.vector(3) == basis.row(j), f"Changed monomial coordinate {j}")
        require(decorated_column(generator) == (orbit(vertices, edges), symmetry),
                f"Changed decorated graph or symmetry at column {j}")
        masses.append(5760 * generator.evaluate())
        require(masses[-1] == mass, f"Changed raw integral at column {j}")

    args = (2, 3, (), MODULI_ST)
    raw = matrix(QQ, FZ_matrix(*args))
    rows = matrix(QQ, [convert_vector_to_monomial_basis(r, *args) for r in raw.rows()])
    require(rows.dimensions() == (34, 17) and rows.rank() == 16, "Changed FZ size or rank")
    for j, expected in SELECTED.items():
        require(rows.row(j) == vector(QQ, expected), f"Changed monomial FZ row {j}")
    smooth = rows.matrix_from_rows_and_columns(list(SELECTED), [0, 1, 2])
    require(smooth.rank() == 3, "Selected rows do not determine the three smooth moments")
    require((rows * vector(QQ, masses)).is_zero(), "A monomial FZ row has a nonzero raw integral")
    print(f"Sage {sage_version}, admcycles {version('admcycles')}, offline")
    print("Mbar_2,0 verified 17 decorated top graphs, symmetries and raw integrals")
    print("All 34 monomial FZ rows vanish on the integrals, rank 16, rows 0/2/5 smooth rank 3")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit-lean", type=Path, help="Write the corresponding Lean checks after Sage succeeds")
    options = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="gw-unmarked-genus-two-") as directory:
        for key in ("DOT_SAGE", "ADMCYCLES_CACHE_DIR", "MPLCONFIGDIR", "XDG_CACHE_HOME"):
            cache = Path(directory) / key
            cache.mkdir()
            os.environ[key] = str(cache)
        (Path(os.environ["DOT_SAGE"]) / "admcycles").mkdir()
        check()
    if options.emit_lean is not None:
        options.emit_lean.write_text(lean_source())
