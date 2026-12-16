#!/usr/bin/env python3
"""Compare genus-two singletons at 2F and H + E on the first blowup."""

from gkm_regular_fraction_table import ordered_surface_frame
from gkm_report_cli import report_cli
from gkm_three_point_descendants import read_report


KIND = "gkm_localization.f1_energy_four_singletons"
NAMESPACE = "F1EnergyFourSingletonReplay"
CURVES = ((0, 2), (2, 1))
SINGLES = (("unit", 6), ("H", 5), ("E1", 5), ("pt", 4))
REQUESTS = {"X0": [], "X2": [], "X1": [(b, (p,), (a,)) for b in CURVES for a, p in SINGLES]}


def marked_rows():
    """Order the checked requests within one 36-entry block."""
    pairs = [((label, k), (a, p + (label == "unit" and k == 0)))
             for label, k in (("unit", 0), ("unit", 1), ("H", 0), ("E1", 0)) for a, p in SINGLES]
    return [(s,) for s in SINGLES] + pairs + [pair[::-1] for pair in pairs]


def emit(raw):
    _, grouped = read_report(raw, requests=REQUESTS, genus=2, kind=KIND)
    by_key = {(tuple(c["class"]), tuple(c["powers"]), tuple(c["labels"])): c for c in grouped["X1"]}
    source = ordered_surface_frame(raw, [by_key[key] for key in REQUESTS["X1"]], lean_target=".hirzebruchOne",
                                   namespace=NAMESPACE, title="Genus-two singletons at 2F and H + E",
                                   generator="gkm_f1_energy_four_singletons.py")
    source = source.replace("public import AxiomaticGW.Surfaces.Queries",
                            "public import AxiomaticGW.Surfaces.Fixtures.F1EnergyFourSingletons")
    end = f"end AxiomaticGW.GKM.{NAMESPACE}"
    return source.replace("] : Array (SurfaceQuery", "] :\n    Array (SurfaceQuery").replace(end, f"""
open SurfaceGenusTwoBlowupDescendants

/-- The first four inputs refer to 2F, the last four to H + E. -/
def position (i : Fin 8) : Bool × Fin 4 := (decide (4 ≤ i.val), ⟨i.val % 4, by omega⟩)

/-- Check classes, insertions and expected values against the ordinary computation. -/
theorem binding (i : Fin 8) :
    (requests i, values i) = (F1EnergyFourSingleton.requests (position i).1 (position i).2,
      F1EnergyFourSingleton.values (position i).1 (position i).2) := by
  fin_cases i <;> decide +kernel

theorem accepted (i : Fin 8) : queryValue? 0 (requests i) = some (values i) := by
  apply (congrArg (fun p ↦ queryValue? 0 p.1 = some p.2) (binding i)).mpr
  exact F1EnergyFourSingleton.accepted _ _

/-- Specialize the full character expression on each distinct ordinary query. -/
theorem comparison (i : Fin 8) : ∃ q : ℚ, queryValue? 0 (requests i) = some q ∧
    Specializes (equivariant i) q ∧ equivariant i = (q : Coefficient) :=
  ⟨values i, accepted i, specializes i, equivariant_eq_ordinary i⟩

""" + end)


if __name__ == "__main__":
    report_cli(__doc__, requests=REQUESTS, genus=2, kind=KIND, emit=emit)
