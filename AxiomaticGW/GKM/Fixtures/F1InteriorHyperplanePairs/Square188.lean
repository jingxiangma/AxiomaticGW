/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.F1InteriorGraded
public import AxiomaticGW.Surfaces.Fixtures.ComponentVirtualDimension

/-! # Signed hyperplane square at original ancestor 188

Each kernel check treats a single signed source, retaining the fundamental
correction at zero and all ten boundary graphs. -/

@[expose] public section
namespace AxiomaticGW.GKM.F1Interior.HyperplanePairs.Square188
open SurfaceGenusTwoPositiveSquare
open F1PlaneLine (X)

set_option Elab.async false
set_option maxRecDepth 65536

private def backend : CertifiedComponents X :=
  (CertifiedComponents.bounded X).withVirtualDimension

private def term (g : Fin 11) : ℚ :=
  Graded.leadingPart backend 188 (by decide) g

set_option maxHeartbeats 6000000 in
private theorem zero0 : term 0 = 0 := by
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem zero1 : term 1 = 0 := by
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem zero2 : term 2 = 0 := by
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem zero3 : term 3 = 0 := by
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem zero4 : term 4 = 0 := by
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem zero5 : term 5 = 0 := by
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem zero6 : term 6 = 0 := by
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem zero7 : term 7 = 0 := by
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem zero8 : term 8 = 0 := by
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem zero9 : term 9 = 0 := by
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem zero10 : term 10 = 0 := by
  decide +kernel

/-- The original ancestor vanishes after the complete signed pullback. -/
theorem checked : ordinary (leading 188) = 0 := by
  rw [square_sum backend 188 (by decide)]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  rw [← Graded.leadingPart_eq]
  change term g = 0
  fin_cases g
  · exact zero0
  · exact zero1
  · exact zero2
  · exact zero3
  · exact zero4
  · exact zero5
  · exact zero6
  · exact zero7
  · exact zero8
  · exact zero9
  · exact zero10

end AxiomaticGW.GKM.F1Interior.HyperplanePairs.Square188
