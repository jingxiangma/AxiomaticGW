#!/usr/bin/env python3
"""Compare the 3E and 4E hyperplane singletons and their ordered marked reductions on F₁."""

from gkm_regular_fraction_table import ordered_surface_frame
from gkm_report_cli import report_cli
from gkm_three_point_descendants import read_report


KIND = "gkm_localization.f1_higher_hyperplane"
NAMESPACE = "F1HigherHyperplaneReplay"


def rows():
    """Pair each full GKM request with its Lean singleton or marked-equation index."""
    for degree in (3, 4):
        beta = (degree, 0)
        flag = str(degree == 4).lower()
        k = degree + 1
        yield (beta, (k,), ("H",)), f"({flag}, none)"
        for j, (powers, labels) in enumerate((((0, k + 1), ("unit", "H")), ((1, k), ("unit", "H")),
                                               ((0, k), ("E1", "H")), ((0, k + 1), ("H", "unit")))):
            yield (beta, powers, labels), f"({flag}, some ({j}, false))"
            yield (beta, powers[::-1], labels[::-1]), f"({flag}, some ({j}, true))"


POSITIONS = dict(rows())
REQUESTS = {"X0": [], "X1": list(POSITIONS), "X2": []}


def emit(raw):
    _, grouped = read_report(raw, requests=REQUESTS, genus=2, kind=KIND)
    by_key = {(tuple(c["class"]), tuple(c["powers"]), tuple(c["labels"])): c for c in grouped["X1"]}
    source = ordered_surface_frame(raw, [by_key[key] for key in POSITIONS], lean_target=".hirzebruchOne",
                                   namespace=NAMESPACE, title="Higher exceptional hyperplane descendants on F₁",
                                   generator="gkm_f1_higher_hyperplane.py")
    source = source.replace("public import AxiomaticGW.Surfaces.Queries",
                            "public import AxiomaticGW.GKM.Fixtures.F1HigherExceptionalHyperplaneBenchmark")
    positions = ",\n    ".join(POSITIONS.values())
    end = f"end AxiomaticGW.GKM.{NAMESPACE}"
    return source.replace("] : Array (SurfaceQuery", "] :\n    Array (SurfaceQuery").replace(end, f"""
open SurfaceGenusTwoBlowupDescendants

private def position : Fin 18 → Bool × Option (Fin 4 × Bool) :=
  ![{positions}]

private theorem binding : ∀ i, (requests i, values i) =
    (F1HigherExceptionalHyperplaneBenchmark.request (position i), 0) := by decide +kernel

/-- Both marking orders and the two singletons exhaust the independent ordinary frame. -/
theorem native_frame : Finset.univ.image requests =
    Finset.univ.image F1HigherExceptionalHyperplaneBenchmark.request := by decide +kernel

/-- The ordinary reconstruction uses the singleton square and the marked equations. -/
theorem accepted (i : Fin 18) : CheckedDescendant 0 (requests i) (values i) := by
  apply (congrArg (fun p ↦ CheckedDescendant 0 p.1 p.2) (binding i)).mpr
  exact F1HigherExceptionalHyperplaneBenchmark.accepted (position i)

/-- The native hyperplane kills the insertion on every connected support. The full
two-character fraction vanishes before ordinary specialization. -/
theorem graph_vanishing (i : Fin 18) :
    ExceptionalMarkedGraphSupport.Vanishes CurveReplay.OneBlowup.tables
      SurfaceFrames.OneBlowup.request.restrictions (requests i) ∧ equivariant i = 0 := by
  constructor
  · apply ExceptionalMarkedGraphSupport.oneBlowup_hyperplane
    all_goals fin_cases i <;> decide +kernel
  · have hv : values i = 0 := congrArg Prod.snd (binding i)
    rw [equivariant_eq_ordinary, hv, Rat.cast_zero]

""" + end)


if __name__ == "__main__":
    report_cli(__doc__, requests=REQUESTS, genus=2, kind=KIND, emit=emit)
