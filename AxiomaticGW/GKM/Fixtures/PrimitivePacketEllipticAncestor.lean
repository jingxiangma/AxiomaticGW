/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveBlowupPacket
public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticGeometry
public import AxiomaticGW.GKM.GiventalTopPairing
public import AxiomaticGW.GKM.PacketDescendant

/-! # The native elliptic cotangent ancestor in the first positive window

Multiplication by the cotangent at the original marking retains the moving
surface insertion in the fundamental stratum. Its trace is computed at the
specified full curve class of the submitted primitive frame.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open BlowupQuantumIdempotents (Index)
open GenusOnePsi (stableArity)

variable (X : SurfaceTarget) (d : Fin (count X)) (j : Index X)
    {C : StableCurveCohomology Coefficient} (Z : StrataRealization C 1 (Fin 1))
    (P : PsiClasses C)
    (hfund : Z.map (StrataModule.basis (TautologicalStratum.fundamental 1 (Fin 1) stableArity)) = 1)

include hfund

/-- The complete primitive surface graph times the labelled cotangent in cohomology. -/
theorem elliptic_surfaceClass_mul_psi (hb : curve X d ∈ X.effective.bounded (bound X)) :
    (frame X).surfaceClass (certified X) (curve X d) hb 1 Z
        (fun _ i ↦ NovikovSeries.C X.effective ((Pi.single j 1 : Index X → Coefficient) i)) *
        P.psi 1 (Fin 1) stableArity 0 =
      (∑ i, PrimitiveElliptic.moving X (direction X d) ((request X).restrictions.col j) i) •
        P.psi 1 (Fin 1) stableArity 0 := by
  have hs : (fun i ↦ NovikovSeries.C X.effective ((Pi.single j 1 : Index X → Coefficient) i)) =
      Pi.single j (1 : NovikovSeries X.effective Coefficient) := by
    funext i
    by_cases hij : i = j
    · subst i
      rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
    · rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij, map_zero]
  rw [GiventalNovikovFrame.Certified.surfaceClass,
    GiventalNovikovGraphAction.elliptic_graphClass_mul_psi _ _ _ stableArity Z hfund, hs,
    Matrix.mulVec_single_one]
  apply congrArg (fun t : Coefficient ↦ t • P.psi 1 (Fin 1) stableArity 0)
  apply Finset.sum_congr rfl
  intro i _
  exact (PrimitiveBlowupPacket.representative_curve X _ d).trans
    (PrimitiveBlowupPacket.forward_snd X i j (direction X d))

/-- Integrating the native graph with one cotangent requires only the elliptic
cotangent relation and the three-point volume of a rational curve. -/
theorem elliptic_ancestor_one (hb : curve X d ∈ X.effective.bounded (bound X))
    (I : StableCurveIntegration C) (N : NonseparatingPushforward C I)
    (hp : P.psi 1 (Fin 1) stableArity 0 =
      (1 / 24 : Coefficient) • N.push 0 (Fin 1) stableArity 1)
    (vol : I.integrate 0 (Option (Option (Fin 1)))
      (StableArity.double_option_iff.mpr stableArity) 1 = 1) :
    PacketDescendant.ancestor (frame X) (certified X) stableArity Z P I (curve X d) hb
        1 (fun _ ↦ Pi.single j 1) =
      (∑ i, PrimitiveElliptic.moving X (direction X d) ((request X).restrictions.col j) i) /
        24 := by
  rw [PacketDescendant.ancestor]
  simp only [PsiClasses.monomial, Fin.prod_univ_one, Pi.one_apply, pow_one]
  rw [elliptic_surfaceClass_mul_psi X d j Z P hfund, hp, map_smul, map_smul, N.integrate_push, vol]
  simp only [smul_eq_mul, mul_one, div_eq_mul_inv, one_mul]

end AxiomaticGW.GKM.PrimitiveNovikovWindow
