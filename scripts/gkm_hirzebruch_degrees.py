"""Lean scalar-degree checks for the one- and two-marked exceptional double.

The existing archive stage already checks the ordered raw expansion. Here
each matrix entry (or vector entry with one marking) is checked against
the coefficient of the two or one unit insertions and the restrictions.
"""
import gkm_hirzebruch_two_binding as proof
import gkm_semisimple_action as jet
from gkm_stable_locus_factor_lean import literal


DEGREE_AUDITS = ("multiplicities", "matrix_entries", "additivity", "from_expansion")


def oriented(name, types, cells):
    size = len(cells) // 2
    parts = [jet.vector(cells[k:k+size]) for k in (0, size)]
    return f"def {name} : Bool → Fin {size} → {types}\n  | false => {parts[0]}\n  | true => {parts[1]}"


def degree_module(rows, request, owner, weights, *, pair):
    """Prove graph multiplicities, ordered vertex contractions and the sum of all loci."""
    size = 20 if pair else 8
    if len(rows) != 2 * size:
        raise ValueError("Missing a labelled support in the degree computation")
    module = "PairLoci" if pair else "Loci"
    stem = "Pair" if pair else "One"
    scope = "TwoMarked" if pair else "OneMarked"
    numbers = "PairNumbers" if pair else "OneDegrees"
    entry = "Fin 4 → " * (2 if pair else 1) + "Coefficient"
    labels = "j l" if pair else "j"
    unit = "0 0" if pair else "0"
    cases = "fin_cases j <;> " + ("fin_cases l <;> " if pair else "")

    finish = " <;> clear_degrees" if pair else "\n  clear_degrees"

    def flatten(values):
        return (v for state in values for v in state) if pair else iter(values)

    def vector(values):
        return jet.vector(list(map(scalar, values)))

    def table(values):
        return jet.vector(list(map(vector, values))) if pair else vector(values)

    inputs = [v for row in rows for v in flatten(row["insertions"])]
    inputs.extend(term["coefficient"] for row in rows for term in row["terms"])
    inputs.extend(v for row in rows for v in flatten(row["native_integral"]))
    header, scalar, _ = jet.coefficient_source(inputs, [])
    proofs, factors = proof.factor_proofs("\n".join(header), {"request": request}, inputs)
    ns = owner + ".Degrees"
    lines = [f"import {module}", f"import AxiomaticGW.GKM.Fixtures.HirzebruchTwo{numbers}",
             f"import AxiomaticGW.GKM.Fixtures.HirzebruchTwo{stem}Symmetry", f"namespace {ns}",
             "open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients HirzebruchTwoWindow",
             "noncomputable section", "set_option maxHeartbeats 0", *header, *proofs,
             oriented("den", "ℕ", [str(row["automorphism_denominator"]) for row in rows]),
             f"theorem multiplicities (r : Bool) (i : Fin {size}) : den r i = {scope}.symmetry r i := by",
             f"  rw [{scope}.symmetry_eq]",
             "  cases r <;> fin_cases i <;> decide +kernel",
             'local macro "clear_degrees" : tactic => `(tactic|',
             "  (field_simp [x_ne_zero, y_ne_zero, x_sub_y_ne_zero, y_sub_x_ne_zero] <;> ring))"]
    matrix_factors = set()
    for k, row in enumerate(rows):
        r, i = ("false" if k < size else "true"), k % size
        args = f"{r} {i}"
        degree_args = args if pair else str(i)
        mat = table(row["native_integral"])
        terms = literal(f"({v['hodge']}, {v['flags']}, {scalar(v['coefficient'])})" for v in row["terms"])
        states = table(row["insertions"])
        simps = ", ".join(f for f in factors if f"({f.removesuffix('_characters')})" in mat + terms)
        used = [f for f in factors if f"({f.removesuffix('_characters')})" in mat]
        matrix_factors.update(used)
        lines.extend([
            f"private def mat{k} : {entry} := {mat}",
            f"private theorem value{k} : {scope}.rowValue terms {args} = mat{k} {unit} := by",
            f"  have raw : terms {args} = {terms} := rfl",
            f"  have w : {scope}.weights {degree_args} = {weights(row)} := by decide +kernel",
            f"  simp [{scope}.rowValue, raw, w, mat{k}, {simps}]",
            "  clear_degrees",
            f"private theorem match{k} ({labels} : Fin 4) :",
            f"    mat{k} {labels} = {scope}.scalarTerm terms ins {args} {labels} := by",
            f"  have cols : ins {args} = {states} := rfl",
            f"  rw [{scope}.scalarTerm, value{k}, cols]",
            f"  {cases}simp [mat{k}, {', '.join(used)}]{finish}", ""])
    matrices = [f"mat{k}" for k in range(len(rows))]
    lines.extend([
        oriented("recorded", entry, matrices),
        f"theorem matrix_entries (r : Bool) (i : Fin {size}) ({labels} : Fin 4) :",
        f"    recorded r i {labels} = {scope}.scalarTerm terms ins r i {labels} := by",
        "  cases r <;> fin_cases i",
        *(f"  · exact match{k} {labels}" for k in range(len(rows))), "",
        f"theorem additivity ({labels} : Fin 4) :",
        f"    (∑ i, recorded false i {labels}) + (∑ i, recorded true i {labels}) = total {labels} := by",
        "  rw [total_zero]",
        "  " + cases.rstrip(),
        "    simp [Fin.sum_univ_succ, recorded, " + ", ".join(matrices) +
        ", " + ", ".join(sorted(matrix_factors)) + "] <;> clear_degrees",
        f"theorem from_expansion ({labels} : Fin 4) :",
        f"    (∑ i, {scope}.scalarTerm terms ins false i {labels}) +",
        f"    (∑ i, {scope}.scalarTerm terms ins true i {labels}) = total {labels} := by",
        "  simp only [← matrix_entries, additivity]", ""])
    return "\n".join(lines), ns
