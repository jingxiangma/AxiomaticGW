/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.MarkedCubicFrame
public import AxiomaticGW.GKM.Fixtures.MarkedProjectorDegrees
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicMarkedPrecision
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicRealization

/-! # Recovering the one-marked classical projector from the rational realization

Only rational strata through codimension three have to commute with extension
of coefficients. The quartic part vanishes in the original Hodge packet.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.MarkedProjectorComparison

open EquivariantCoefficients TensorProduct
open BlowupQuantumIdempotents (Index)
open GenusTwoLocalizationClass (stable)
open PrimitiveCubicAction (vertex)
open PrimitiveCubicMarkedStrata (projector classicalPart)
open PrimitiveCubicMarkedPrecision (full unshifted)
open GiventalKappaRealization (Laws)

variable {X : SurfaceTarget} {C : StableCurveCohomology Coefficient}
    {F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C}
    {P : PsiClasses C} {I : StableCurveIntegration C}
    (G : PrimitiveCubicRealization.Geometry X F P I)
    {A : ∀ g S, [Fintype S] → StrataRealization C g S}

local notation "Z" => A 2 (Fin 1)

/-- Realization of the same rational decorated strata after extending coefficients.
No graph weights, fixed projectors or positive-curve classes enter this law. -/
def Compatible (Y : StrataRealization C 2 (Fin 1)) : Prop :=
  ∀ x : TautologicalStratum 2 (Fin 1), x.codimension ≤ 3 →
    G.single.L.lift (1 ⊗ₜ[ℚ] G.single.Z.map (StrataModule.basis x)) = Y.map (StrataModule.basis x)

variable (L : Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)
    (hA : Compatible G (A 2 (Fin 1)))

include L hA

/-- The projector equals the degree-three truncation exactly. The thirteen
omitted cubic decorations vanish on one of the components being glued. -/
theorem classical (i : Index X) :
    vertex X F i (stable 1) = classicalPart X i Z 3 := by
  apply MarkedProjectorDegrees.of_cubic X i F G.single Z hA
  rw [MarkedProjectorDegrees.homogeneous, MarkedCubicFrame.sum_eq L (projector X i)]
  exact MarkedClassicalWeights.cubic X i G.single.L G.single.Z Z hA
    MarkedCubicFrame.columns_codimension

/-- The difference from the full classical graph has degree four. -/
theorem through_three (i : Index X) :
    vertex X F i (stable 1) - full X i Z ∈ (C.H 2 (Fin 1)).degree 4 := by
  rw [classical G L hA]
  simpa only [neg_sub] using ((C.H 2 (Fin 1)).degree 4).neg_mem (unshifted X i Z)

end AxiomaticGW.GKM.MarkedProjectorComparison
