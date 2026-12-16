#!/usr/bin/env python3
"""Replay the nonzero unit and exceptional descendants at 3E and 4E on F₁."""

from gkm_regular_fraction_table import ordered_surface_frame
from gkm_report_cli import report_cli
from gkm_three_point_descendants import read_report


KIND = "gkm_localization.f1_higher_exceptional_probe"
NAMESPACE = "F1HigherExceptionalReplay"
REQUESTS = {"X0": [], "X2": [], "X1": [
    ((degree, 0), (degree + offset,), (label,))
    for degree in (3, 4) for offset, label in ((1, "E1"), (2, "unit"))]}


def emit(raw):
    _, grouped = read_report(raw, requests=REQUESTS, genus=2, kind=KIND)
    by_key = {(tuple(c["class"]), tuple(c["powers"]), tuple(c["labels"])): c for c in grouped["X1"]}
    source = ordered_surface_frame(raw, [by_key[key] for key in REQUESTS["X1"]], lean_target=".hirzebruchOne",
                                   namespace=NAMESPACE, title="Nonzero exceptional descendants on F₁",
                                   generator="gkm_f1_higher_exceptional.py")
    source = source.replace("public import AxiomaticGW.Surfaces.Queries",
                            "public import AxiomaticGW.Surfaces.Fixtures.F1HigherExceptionalSingletons")
    end = f"end AxiomaticGW.GKM.{NAMESPACE}"
    return source.replace("] : Array (SurfaceQuery", "] :\n    Array (SurfaceQuery").replace(end, f"""
open SurfaceGenusTwoBlowupDescendants F1HigherExceptional

/-- From each incoming row to multiplicity and ordinary basis index. -/
def position : Fin 4 → Bool × Fin 3 :=
  ![(false, 1), (false, 0), (true, 1), (true, 0)]

/-- Bind the curve, label, cotangent power and value together. -/
theorem binding (i : Fin 4) : (requests i, values i) =
    (query (position i).1 (position i).2,
      F1HigherExceptional.values (position i).1 (position i).2) := by
  fin_cases i <;> decide +kernel

/-- The ordinary computation uses no localization values. -/
theorem accepted (i : Fin 4) : queryValue? 0 (requests i) = some (values i) := by
  apply (congrArg (fun p ↦ queryValue? 0 p.1 = some p.2) (binding i)).mpr
  exact F1HigherExceptional.accepted _ _

/-- The complete native character fraction agrees with the computed ordinary descendant. -/
theorem comparison (i : Fin 4) : ∃ q : ℚ, queryValue? 0 (requests i) = some q ∧
    Specializes (equivariant i) q ∧ equivariant i = (q : Coefficient) ∧ q ≠ 0 := by
  refine ⟨values i, accepted i, specializes i, equivariant_eq_ordinary i, ?_⟩
  fin_cases i <;> decide +kernel

""" + end)


if __name__ == "__main__":
    report_cli(__doc__, requests=REQUESTS, genus=2, kind=KIND, emit=emit)
