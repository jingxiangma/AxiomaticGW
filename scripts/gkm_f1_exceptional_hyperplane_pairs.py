#!/usr/bin/env python3
"""Localize and replay both orders of the genus-two hyperplane pairs on 3E and 4E."""

from gkm_regular_fraction_table import ordered_surface_frame
from gkm_report_cli import report_cli
from gkm_three_point_descendants import read_report


KIND = "gkm_localization.f1_exceptional_hyperplane_pairs"
NAMESPACE = "F1ExceptionalHyperplaneReplay"
REQUESTS = {"X0": [], "X1": [((e, 0), powers, ("H", "H")) for e in (3, 4)
                              for powers in ((0, e + 1), (e + 1, 0))], "X2": []}


def emit(raw):
    _, grouped = read_report(raw, requests=REQUESTS, genus=2, kind=KIND)
    by_key = {(tuple(c["class"]), tuple(c["powers"]), tuple(c["labels"])): c for c in grouped["X1"]}
    source = ordered_surface_frame(raw, [by_key[q] for q in REQUESTS["X1"]], lean_target=".hirzebruchOne",
                                   namespace=NAMESPACE, title="Exceptional hyperplane localization on F₁",
                                   generator="gkm_f1_exceptional_hyperplane_pairs.py")
    source = source.replace("public import AxiomaticGW.Surfaces.Queries",
                            "public import AxiomaticGW.GKM.Fixtures.ExceptionalMarkedGraphSupport\n"
                            "public import AxiomaticGW.Surfaces.GenusTwoPartialDivisorReduction")
    end = f"end AxiomaticGW.GKM.{NAMESPACE}"
    return source.replace("] : Array (SurfaceQuery", "] :\n    Array (SurfaceQuery").replace(end, """
/-- The ordinary divisor equation and exceptional point support reproduce the native values. -/
theorem ordinary_replay : ∀ i, SurfaceGenusTwo.exceptionalDivisorPair? (requests i) =
    some (values i) := by decide +kernel

/-- Each incoming rational function vanishes, as does the marked insertion product on every
connected localization graph in the actual target and full curve class. -/
theorem graph_vanishing (i : Fin 4) :
    ExceptionalMarkedGraphSupport.Vanishes CurveReplay.OneBlowup.tables
      SurfaceFrames.OneBlowup.request.restrictions (requests i) ∧ equivariant i = 0 := by
  constructor
  · apply ExceptionalMarkedGraphSupport.oneBlowup_hyperplane
    all_goals fin_cases i <;> decide +kernel
  · rw [equivariant_eq_ordinary]
    have hv : ∀ j, values j = 0 := by decide +kernel
    rw [hv, Rat.cast_zero]

""" + end)


if __name__ == "__main__":
    report_cli(__doc__, requests=REQUESTS, genus=2, kind=KIND, emit=emit)
