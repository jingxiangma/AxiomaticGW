/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GeneratorCalibration
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticClassical
public import AxiomaticGW.GKM.Fixtures.EllipticPairFrame
public import AxiomaticGW.GKM.Fixtures.EllipticPairClassicalEquality

/-! # Classical elliptic classes in a packet retaining a Mori generator

The constant part of a single native projection determines the restriction
matrix, reciprocal norms and both positive loop entries. The translated unit
is forced by certification. Only the second comparison uses the geometric
laws and detection of top degree on the two-marked elliptic space.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GeneratorProjection

open EquivariantCoefficients EquivariantCalibrationReplay Matrix GiventalNovikovClassical
open BlowupQuantumIdempotents (Index Direction)
open SmallQuantumGeneratorComparison (generator)
open EllipticPairStabilization (stable)

variable (X : SurfaceTarget) (d : Direction X) {E : ℕ}
    (hb : generator X d ∈ X.effective.bounded E)
    {g h u : Index X → NovikovSeries X.effective Coefficient}
    {P Q η : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (f : GiventalNovikovFrame.Certified X.effective E g P Q η u)
    (jet : GiventalNovikovJet.Certified X.effective E 2 g h R T)
    (native : Native X d g h P R)
    {C : StableCurveCohomology Coefficient}

include native hb

/-- At a retained generator the zero-curve part of the surface packet is
the Bernoulli graph on the restricted inputs. Only the constant projection
of the native comparison is needed here. -/
theorem packet_zero_bernoulli (Z : StrataRealization C 1 (Fin 2))
    (h₀ : 0 ∈ X.effective.bounded E) (v : Fin 2 → Index X → Coefficient) :
    EllipticPairHodge.packetClass X f jet Z 0 h₀ v =
      GiventalGraphAction.graphClass (ClassicalBernoulliLoop.certifiedJet X 2) 1 Z
        (fun t ↦ (request X).restrictions *ᵥ v t) := by
  have hP : P.map (augmentation X.effective) = (request X).restrictions := by
    funext i j
    have eq := congrArg TrivSqZeroExt.fst (congrFun (congrFun native.basis i) j)
    simp only [Matrix.map_apply, fst_extract, TrivSqZeroExt.fst_map,
      PrimitiveBlowupPacket.forward_fst] at eq
    exact eq
  have he : (fun i ↦ h i 0) = (request X).euler := by
    funext i
    have eq := congrArg TrivSqZeroExt.fst (native.reciprocal i)
    rw [← project_mk X Coefficient d hb, fst_project,
      GiventalNovikovGraphAction.coeffAt_project, TrivSqZeroExt.fst_map] at eq
    refine eq.trans ?_
    change (SemisimpleCalibration.presentation X).request.euler i = _
    rw [SemisimpleCalibration.request_eq]
  have hR : ∀ n ≤ 2, (fun i j ↦ R n i j 0) =
      GiventalJet.matrixCoeff (ClassicalBernoulliLoop.matrix X) n := by
    intro n hn
    rcases show n = 0 ∨ n = 1 ∨ n = 2 by omega with rfl | rfl | rfl
    · exact (jet.classical X.effective).normalized.trans
        (ClassicalBernoulliLoop.certifiedJet X 2).normalized.symm
    · refine Eq.trans ?_ (PrimitiveNovikovWindow.loop_classical_two X 1 hn)
      funext i j
      have eq := congrArg TrivSqZeroExt.fst (congrFun (congrFun native.linear i) j)
      simp only [Matrix.map_apply, fst_extract, TrivSqZeroExt.fst_map] at eq
      exact eq.trans (PrimitiveNovikovWindow.representative_zero X _).symm
    · refine Eq.trans ?_ (PrimitiveNovikovWindow.loop_classical_two X 2 hn)
      funext i j
      have eq := congrArg TrivSqZeroExt.fst (congrFun (congrFun native.second i) j)
      simp only [Matrix.map_apply, fst_extract, TrivSqZeroExt.fst_map] at eq
      exact eq.trans (PrimitiveNovikovWindow.representative_zero X _).symm
  rw [EllipticPairHodge.packetClass, surfaceClass_zero, hP]
  simp only [NovikovSeries.coeff_C_zero]
  exact PrimitiveNovikovWindow.graphClass_of_loop_agree X stable (by decide) Z
    (jet.classical X.effective) (ClassicalBernoulliLoop.certifiedJet X 2)
    (ClassicalBernoulliLoop.certifiedJet X 2) he hR _

/-- Both classical inputs can be arbitrary character-field vectors, in particular
one may be a calibrated two-point column for the retained generator. -/
theorem packet_zero_class
    {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (L : EllipticPairVolumes.Geometry G.forget G.sep G.irr G.psi)
    (H : HodgeCohFT.HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) GenusOnePsi.stableArity).coeff 1 =
      G.psi.psi 1 _ GenusOnePsi.stableArity 0)
    (ops : EllipticPairTopVolumes.Operations G)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2, G.integration.integrate 1 _ stable z = 0 → z = 0)
    (h₀ : 0 ∈ X.effective.bounded E) (v : Fin 2 → Index X → Coefficient) :
    EllipticPairHodge.packetClass X f jet Z 0 h₀ v =
      (SurfaceHodgeCohFT.theory X H).omega 1 _ stable
        (fun t ↦ (request X).restrictions *ᵥ v t) :=
  (packet_zero_bernoulli X d hb f jet native Z h₀ v).trans
    (EllipticPairClassicalComparison.equality X G L H hL ops detect _)

end AxiomaticGW.GKM.GeneratorProjection
