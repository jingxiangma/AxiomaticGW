/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GeneratorCalibration
public import AxiomaticGW.GKM.Fixtures.EllipticPairPrimaryTop
public import AxiomaticGW.GKM.GiventalTopPairing

/-! # Top elliptic tests at a retained Mori generator

Multiplication by a top class selects the genus-one trace. Only the two
ordered placements of the generator among the moving columns contribute,
even if the ambient energy quotient also contains decomposable curves.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GeneratorProjection

open EquivariantCoefficients EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Direction Index)
open SmallQuantumGeneratorComparison (generator)
open EllipticPairStabilization (stable)
open EllipticPairHodge (classValue)

variable (X : SurfaceTarget) (d : Direction X)
    {E : ℕ} (hb : generator X d ∈ X.effective.bounded E)
    {g h u : Index X → NovikovSeries X.effective Coefficient}
    {P Q η : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (f : GiventalNovikovFrame.Certified X.effective E g P Q η u)
    (jet : GiventalNovikovJet.Certified X.effective E 2 g h R T)
    (native : Native X d g h P R)
    {C : StableCurveCohomology Coefficient}

open Matrix PrimitiveBlowupPacket
open GiventalNovikovGraphAction (coeffAt coeffAt_project graphClass_mul_top)

include native

private theorem generator_trace (j l : Index X) :
    (∑ i, P i j * P i l) (generator X d) =
      (∑ i, PrimitiveElliptic.moving X d ((request X).restrictions.col j) i *
        (request X).restrictions i l) +
      (∑ i, PrimitiveElliptic.moving X d ((request X).restrictions.col l) i *
        (request X).restrictions i j) := by
  have p (i k : Index X) := congrFun (congrFun native.basis i) k
  simp only [Matrix.map_apply] at p
  change (extract X Coefficient d (∑ i, P i j * P i l)).snd = _
  rw [map_sum, TrivSqZeroExt.snd_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_mul, p, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_map, TrivSqZeroExt.snd_map,
    LinearMap.proj_apply, op_smul_eq_smul, smul_eq_mul, forward_fst, forward_snd]
  ring

/-- All three cotangent tests of total power two agree as classes. -/
theorem packet_fan_top {I : StableCurveIntegration C} {U : ForgetfulPushforward C I}
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    {ψ : PsiClasses C} (H : HodgeCohFT.HodgeChernPolynomial C)
    (L : EllipticPairVolumes.Geometry U F N ψ) (Z : StrataRealization C 1 (Fin 2))
    (hf : Z.map (StrataModule.basis (TautologicalStratum.fundamental 1 _ stable)) = 1)
    (j l : Index X) (a b : ℕ) (ht : a + b = 2) :
    EllipticPairHodge.packetClass X f jet Z (generator X d) hb
        ![Pi.single j 1, Pi.single l 1] * ψ.monomial 1 _ stable ![a, b] =
      classValue X U F ψ H d j l 0 0 * ψ.monomial 1 _ stable ![a, b] := by
  have hx := ψ.monomial_degree 1 _ stable ![a, b]
  simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, ht] at hx
  have hs (k : Index X) :
      (fun i ↦ NovikovSeries.C X.effective ((Pi.single k 1 : Index X → Coefficient) i)) =
        Pi.single k (1 : NovikovSeries X.effective Coefficient) := by
    funext i
    simp only [Pi.single_apply, apply_ite (NovikovSeries.C X.effective), map_one, map_zero]
  rw [EllipticPairPrimaryTop.classValue_mul_top X U F N ψ H L d j l a b ht,
    EllipticPairHodge.packetClass, GiventalNovikovFrame.Certified.surfaceClass,
    graphClass_mul_top _ _ _ stable Z hf _ _ hx]
  apply congrArg (fun v : Coefficient ↦ v • ψ.monomial 1 _ stable ![a, b])
  change coeffAt ⟨generator X d, hb⟩
    ((FixedPointAlgebra.algebra jet.inverseMetricUnit).correlator 1 (Fin 2) _) = _
  rw [FixedPointTFT.correlator_eq]
  simp only [pow_one, Units.inv_mul, one_mul, Fin.prod_univ_two, cons_val_zero, cons_val_one,
    hs, mulVec_single_one, col_apply, ← map_mul, ← map_sum, coeffAt_project]
  exact generator_trace X d native j l

end AxiomaticGW.GKM.GeneratorProjection
