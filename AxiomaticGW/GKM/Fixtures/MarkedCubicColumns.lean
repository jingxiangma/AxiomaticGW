/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubicGraphs

/-! # The original 49 columns of the one-marked cubic graph packet -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.MarkedCubicFrame

open GenusTwoClassicalCubicRows (columns representative)
open GenusTwoClassicalCubic (columns_eq genus)

theorem columns_codimension : ∀ j, (columns j).codimension = 3 := by
  simp only [← columns_eq, representative, DecoratedStableGraph.toDecoration_eq_mk]
  decide +kernel

set_option maxRecDepth 20000 in
theorem columns_injective : Function.Injective columns := by
  have h : Function.Injective (fun j ↦ TautologicalStratum.mk (representative j) (genus j)) := by
    simp only [representative, DecoratedStableGraph.toDecoration_eq_mk]
    decide +kernel
  exact (funext columns_eq) ▸ h

end AxiomaticGW.GKM.MarkedCubicFrame
