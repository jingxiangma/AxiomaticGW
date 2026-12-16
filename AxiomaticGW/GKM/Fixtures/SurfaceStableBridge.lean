/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.StableBridgeLocalization
public import AxiomaticGW.GKM.Fixtures.SurfaceEdgeReplay
public import AxiomaticGW.GKM.Fixtures.EquivariantCalibrationReplay

/-!
# Stable bridge classes on the three audited surface fans

Every wall admits every positive covering multiplicity over the full
two-character field. The evaluator reads the certified restrictions of the
ordered surface basis at the two ends of that wall.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.SurfaceStableBridge

open CurveConventionCertificate EquivariantCoefficients StableBridgeLocalization
open BlowupQuantumIdempotents (Index)
open HodgeCohFT Matrix

/-- The surface's held curve-coordinate and wall request. -/
def curveRequest : (X : SurfaceTarget) → Request X (X.blowups + 3) (X.blowups + 3)
  | .plane => CurveFrames.Plane.request
  | .hirzebruchOne => CurveFrames.OneBlowup.request
  | .blowupTwo => CurveFrames.TwoBlowups.request

/-- The imported complete oriented wall table. -/
def curveTables : (X : SurfaceTarget) → Tables X (X.blowups + 3) (X.blowups + 3)
  | .plane => CurveReplay.Plane.tables
  | .hirzebruchOne => CurveReplay.OneBlowup.tables
  | .blowupTwo => CurveReplay.TwoBlowups.tables

variable (X : SurfaceTarget)

/-- Each wall is tied to its full effective class and to the same state request. -/
theorem curve_accepted : Accepts (curveRequest X) (curveTables X) := by
  cases X
  · exact CurveReplay.Plane.accepted
  · exact CurveReplay.OneBlowup.accepted
  · exact CurveReplay.TwoBlowups.accepted

/-- The ordered basis and both tangent factors use the checked state table. -/
theorem state_accepted : StateSpaceCertificate.Accepts (curveRequest X).state
    (EquivariantCalibrationReplay.tables X) := by
  cases X
  · exact SurfaceReplay.Plane.accepted
  · exact SurfaceReplay.OneBlowup.accepted
  · exact SurfaceReplay.TwoBlowups.accepted

/-- Every positive cover of every pinned wall has an exact moving coefficient. -/
theorem edge_available (i : Index X) (d : ℕ+) :
    (SurfaceLocalizationEdge.atEdge? (curveTables X) i d).isSome := by
  cases X
  · exact (SurfaceEdgeReplay.all_cover_degrees d).1 i
  · exact (SurfaceEdgeReplay.all_cover_degrees d).2.1 i
  · exact (SurfaceEdgeReplay.all_cover_degrees d).2.2 i

variable {C : StableCurveCohomology Coefficient} (P : PsiClasses C)
    {I : StableCurveIntegration C} (F : SeparatingPushforward C I) (H : HodgeChernPolynomial C)
    {g₁ g₂ : ℕ} {S T : Type} [Fintype S] [Fintype T]

/-- The unintegrated contribution of a specified stable bridge, evaluated on
ordered basis coordinates and carrying the actual curve vector of the map. -/
def contribution (i : Index X) (d : ℕ+) (h₁ : StableArity g₁ (Option S))
    (h₂ : StableArity g₂ (Option T)) (a : S ⊕ T → Index X → Coefficient)
    (powers : S ⊕ T → ℕ) : X.Curve × C.H (g₁ + g₂) (S ⊕ T) :=
  checkedContribution (C₀ := C) (I₀ := I) (curveTables X) i d P F H
    (curve_accepted X) (state_accepted X)
    (edge_available X i d) h₁ h₂ (fun s ↦ (EquivariantCalibrationReplay.tables X).restrictions *ᵥ
      a s) powers

/-- The output class index retains every exceptional coordinate and the
actual covering multiplicity. -/
theorem contribution_degree (i : Index X) (d : ℕ+) (h₁ : StableArity g₁ (Option S))
    (h₂ : StableArity g₂ (Option T)) (a : S ⊕ T → Index X → Coefficient)
    (powers : S ⊕ T → ℕ) :
    (contribution X P F H i d h₁ h₂ a powers).1 = (d : ℕ) • ((curveTables X).edges i).curve := by
  rw [contribution, checked_eq]

end AxiomaticGW.GKM.SurfaceStableBridge
