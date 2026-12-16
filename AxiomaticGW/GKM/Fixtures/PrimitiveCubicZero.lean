/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.MarkedProjectorComparison
public import AxiomaticGW.GKM.SurfaceFlatHandleTensor
import AxiomaticGW.GKM.Fixtures.PrimitiveCubicComparison

/-! # Curve zero of the primitive cubic frame on the three surface targets

At curve zero the forward matrix is the restriction matrix. The inverse
metric and loop determine the translation, so the order-three tensor uses
precisely the truncated Bernoulli projector in the marked comparison.
-/

public section
namespace AxiomaticGW.GKM.PrimitiveCubicZero

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open GenusTwoLocalizationClass (stable)
open PrimitiveNovikovWindow (frame certified_three euler_classical
  forward_classical loop_classical_three)
open GiventalGraphAction (graphClass graphClass_at_order)
open ClassicalBernoulliLoop (certifiedJet)
open PrimitiveCubicMarkedStrata (classicalPart)
open TautologicalStratum (mem_boundedStrata)
open BlowupQuantumIdempotents (Index)

variable (X : SurfaceTarget)

local notation "V" => Index X → Coefficient
local notation "st" => stable 1

variable {C : StableCurveCohomology Coefficient}

/-- The retained loop suffices even though the moduli dimension is four. -/
private theorem compare {u v : V} {R R' : ℕ → Matrix (Index X) (Index X) Coefficient}
    {T T' : ℕ → V} (J : GiventalJet.Certified 3 u R T) (K : GiventalJet.Certified 3 v R' T')
    (hu : u = v) (hR : ∀ n ≤ 3, R n = R' n) (Z : StrataRealization C 2 (Fin 1))
    (a : Fin 1 → V) : graphClass J 2 Z a = graphClass K 2 Z a := by
  subst v
  have same : GiventalJet.Certified 3 u R' T :=
    J.of_agree (fun k hk ↦ (hR k hk).symm) (fun _ _ ↦ rfl)
  exact graphClass_at_order J K hR (fun k hk ↦ same.translation_unique K ⟨k, by omega⟩) 2 Z a

private theorem projector (Z : StrataRealization C 2 (Fin 1)) (i : Index X) :
    (frame X).flatTensor (certified_three X) 0 (GeneratorProjection.zero_mem_window X) 2 Z
      (fun _ ↦ (tables X).inverse.col i) =
      classicalPart X i Z 3 := by
  rw [GiventalNovikovFrame.Certified.flatTensor_apply,
    GiventalNovikovClassical.surfaceClass_zero, forward_classical]
  simp only [NovikovSeries.coeff_C_zero, PrimitiveCubicAction.restrictions_projector]
  rw [compare X ((certified_three X).classical X.effective) (certifiedJet X 3)
    (euler_classical X) (loop_classical_three X)]
  unfold graphClass GiventalGraphAction.Factors.graphClass classicalPart
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  rw [@mem_boundedStrata (Fin 1) _ (Classical.decEq (Fin 1)), mem_boundedStrata]

variable (P : PsiClasses C) (I : StableCurveIntegration C)
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (G : PrimitiveCubicRealization.Geometry X F P I)
    (A : ∀ g S, [Fintype S] → StrataRealization C g S)
    (L : GiventalKappaRealization.Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)
    (hA : MarkedProjectorComparison.Compatible G (A 2 (Fin 1)))

local notation "packet" => GiventalNovikovFrame.Certified.flatTensor (frame X)
  (certified_three X) 0 (GeneratorProjection.zero_mem_window X) 2 (A 2 (Fin 1))
local notation "graph" v:max => G.single.L.lift (GenusTwoClassicalComparison.graph
  G.single.Z.map X (StateSpaceCertificate.Request.restrictions (request X) *ᵥ v))

include L hA

/-- The full tangent graph equals the curve-zero coefficient of the
order-three packet. The marked projector law already accounts for the
quartic relation, so no positive cotangent test is needed here. -/
theorem zero_eq (v : V) :
    graph v = (packet) (fun _ ↦ v) := by
  rw [← G.single.degreeZero]
  let J := (MultilinearMap.ofSubsingleton Coefficient _ _ (0 : Fin 1)).symm
    (F.omega 2 (Fin 1) st 0)
  let K := (MultilinearMap.ofSubsingleton Coefficient _ _ (0 : Fin 1)).symm (packet)
  let W := (tables X).inverse.mulVecLin
  have he : J.comp W = K.comp W := by
    apply (Pi.basisFun Coefficient (Index X)).ext
    intro i
    simp only [Pi.basisFun_apply, LinearMap.comp_apply, W, mulVecLin_apply, mulVec_single_one]
    exact (MarkedProjectorComparison.classical G L hA i).trans (projector X (A 2 (Fin 1)) i).symm
  have h := DFunLike.congr_fun he ((request X).restrictions *ᵥ v)
  simp only [LinearMap.comp_apply, W, mulVecLin_apply, mulVec_mulVec,
    ← (accepted X).restrictions_eq, (accepted X).inverse_restrictions, one_mulVec] at h
  exact h

end AxiomaticGW.GKM.PrimitiveCubicZero
