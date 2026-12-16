/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoWallEuler
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicSingleSource
import AxiomaticGW.GW.Descendants.TopCotangent

/-! # The one-marked classical projector at an exceptional endpoint

The quartic cotangent class has top degree and nonzero integral. Pairing the
classical projector with it recovers the scalar from the one-point geometry.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedProjector

open EquivariantCoefficients EquivariantCalibrationReplay HirzebruchTwoWindow
open GenusTwoLocalizationClass (stable)
open BlowupQuantumIdempotents (Index)
open PrimitiveCubicAction (vertex)
open EllipticClassicalDiagonal (tangent tangent_frame)

variable {C : StableCurveCohomology Coefficient} {P : PsiClasses C}
    {I : StableCurveIntegration C}

private theorem scalar_projector {X : SurfaceTarget}
    {F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C}
    (G : PrimitiveCubicSingleSource.Geometry X F P I) (D : ConnectedDegreeZero C)
    (i : Index X) :
    D.scalar 2 _ (stable 1) (vertex X F i (stable 1)) = (request X).euler i := by
  have h := G.single i 3
  change I.integrate 2 _ (stable 1) (P.psi 2 _ (stable 1) 0 ^ 4 * vertex X F i (stable 1)) =
    PrimitiveCubicSmooth.single X i 4 at h
  have hw := PrimitiveCubicSmooth.single_eq X i 4
  change PrimitiveCubicSmooth.single X i 4 = tangent X i 0 * tangent X i 1 / 1152 at hw
  have hm : P.monomial 2 (Fin 1) (stable 1) (fun _ ↦ 4) = P.psi 2 _ (stable 1) 0 ^ 4 := by
    rw [PsiClasses.monomial, Fin.prod_univ_one]
  have hvol := G.L.integral_eq G.rational.dvv G.rational.volume
    (GenusTwoHodgeGeometricVertex.elliptic_integral G.psi G.rational.elliptic G.rational.volume)
  rw [← hm, mul_comm, I.integrate_mul_top_monomial D (stable 1) P _ _ (by decide +kernel),
    hvol, hw, ← (tangent_frame X i).2] at h
  apply mul_right_cancel₀ (by norm_num : (1 / 1152 : Coefficient) ≠ 0)
  exact h.trans (by rw [← mul_one_div])

local notation "X₁" => SurfaceTarget.hirzebruchOne

/-- In either orientation the scalar is the product of the tangent and normal characters. -/
theorem scalar_vertex
    {F : CurveClassCohFT Coefficient (Fin 4 → Coefficient)
      (SurfaceTarget.Curve X₁) (SurfaceTarget.effective X₁) C}
    (G : PrimitiveCubicSingleSource.Geometry X₁ F P I) (D : ConnectedDegreeZero C)
    (r : Bool) :
    D.scalar 2 _ (stable 1) (vertex X₁ F (if r then 3 else 1) (stable 1)) =
      (wallWeight r : Coefficient) * transverse r := by
  rw [scalar_projector G D, ← pointEuler_near, pointEuler,
    dif_pos (by cases r <;> decide), SurfaceReplay.OneBlowup.accepted.euler_eq]
  cases r <;> rfl

end AxiomaticGW.GKM.HirzebruchTwoMarkedProjector
