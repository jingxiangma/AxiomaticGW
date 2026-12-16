/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicProjectorWeight

/-! # Invariance of the primitive kappa insertion

A decorated isomorphism transports the chosen vertex and preserves its
supported kappa indices. Removing one occurrence at corresponding vertices
thus produces isomorphic graphs even if their symmetry orders change.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicKappaWeight

open GiventalPrimitiveKappa (lower)
open PrimitiveCubicOneMark (kappa)
open PrimitiveNovikovWindow (count)
open BlowupQuantumIdempotents (Index)

/-- The sum over distinguished kappa indices is independent of the
representative of the original decorated stratum through the cubic order. -/
theorem kappa_iso (X : SurfaceTarget) (d : Fin (count X)) (G : DecoratedStableGraph (Fin 1))
    (i : Index X) (hd : G.codimension ≤ 3) {H : DecoratedStableGraph (Fin 1)} (φ : G.Iso H) :
    kappa X d G i = kappa X d H i := by
  unfold kappa
  apply Fintype.sum_equiv φ.graphIso.vertexEquiv
  intro v
  rw [show H.kappaPower (φ.graphIso.vertexEquiv v) = G.kappaPower v from
    Finsupp.ext (φ.kappaPower_comm v)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hdeg := GiventalPrimitiveKappa.codimension G v r hr
  have hl : (lower G v r).codimension ≤ 3 := by omega
  rw [PrimitiveCubicProjectorWeight.base_iso X _ i hl (GiventalPrimitiveKappa.lowerIso φ v r)]

end AxiomaticGW.GKM.PrimitiveCubicKappaWeight
