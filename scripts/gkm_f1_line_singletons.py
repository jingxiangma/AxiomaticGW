#!/usr/bin/env python3
"""Compare genus-two singletons in class E + F on the first blowup."""

from gkm_regular_fraction_table import ordered_surface_frame
from gkm_report_cli import report_cli
from gkm_three_point_descendants import read_report


KIND = "gkm_localization.f1_line_singletons"
NAMESPACE = "F1LineSingletonReplay"
SINGLES = (("unit", 5), ("H", 4), ("E1", 4), ("pt", 3))
REQUESTS = {"X0": [], "X2": [], "X1": [((1, 1), (p,), (a,)) for a, p in SINGLES]}


def marked_rows():
    """Order the checked requests as in F1LineMarkedBenchmark.requests."""
    pairs = [((label, k), (a, p + (label == "unit" and k == 0)))
             for label, k in (("unit", 0), ("unit", 1), ("H", 0), ("E1", 0))
             for a, p in SINGLES if label != "E1" or a in ("unit", "E1")]
    return [(s,) for s in SINGLES] + pairs + [pair[::-1] for pair in pairs]


def emit(raw):
    _, grouped = read_report(raw, requests=REQUESTS, genus=2, kind=KIND)
    by_key = {(tuple(c["class"]), tuple(c["powers"]), tuple(c["labels"])): c for c in grouped["X1"]}
    source = ordered_surface_frame(raw, [by_key[key] for key in REQUESTS["X1"]], lean_target=".hirzebruchOne",
                                   namespace=NAMESPACE, title="The four genus-two singletons at E + F",
                                   generator="gkm_f1_line_singletons.py")
    source = source.replace("public import AxiomaticGW.Surfaces.Queries",
                            "public import AxiomaticGW.Surfaces.Fixtures.F1LineSingletons")
    end = f"end AxiomaticGW.GKM.{NAMESPACE}"
    return source.replace("] : Array (SurfaceQuery", "] :\n    Array (SurfaceQuery").replace(end, f"""
open SurfaceGenusTwoBlowupDescendants

/-- Check the class, insertion and exact rational in the same row. -/
theorem binding (i : Fin 4) : (requests i, values i) =
    (F1LineSingleton.requests i, F1LineSingleton.values i) := by
  fin_cases i <;> decide +kernel

/-- Each ordinary result comes from the square relation and three positive tails. -/
theorem accepted (i : Fin 4) : queryValue? 0 (requests i) = some (values i) := by
  apply (congrArg (fun p ↦ queryValue? 0 p.1 = some p.2) (binding i)).mpr
  exact F1LineSingleton.accepted i

/-- Specialization of the corresponding full localization expression. -/
theorem comparison (i : Fin 4) : ∃ q : ℚ, queryValue? 0 (requests i) = some q ∧
    Specializes (equivariant i) q ∧ equivariant i = (q : Coefficient) :=
  ⟨values i, accepted i, specializes i, equivariant_eq_ordinary i⟩

""" + end)


if __name__ == "__main__":
    report_cli(__doc__, requests=REQUESTS, genus=2, kind=KIND, emit=emit)
