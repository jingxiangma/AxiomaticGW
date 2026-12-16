/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.EllipticCoverStabilization
public import AxiomaticGW.GKM.Fixtures.PrimitivePacketElliptic
public import AxiomaticGW.GKM.GiventalNovikovDivisorWeights

/-! # The complete primitive elliptic class in the moving frame

The four strata of the one-marked elliptic curve contribute the trace, the
unit translation, the inverse leg and the ordered loop. Extract the actual
curve coefficient after multiplication in the first energy window. The two
realized elliptic divisor relations then cancel all three divisor weights.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow

open EquivariantCoefficients EquivariantCalibrationReplay Matrix PrimitiveBlowupPacket
open PrimitiveElliptic GenusOnePsi TautologicalStratum
open GiventalNovikovGraphAction GiventalNovikovJet
open BlowupQuantumIdempotents (Index)

variable (X : SurfaceTarget) (d : Fin (count X)) (j : Index X)
    (hb : curve X d ∈ X.effective.bounded (bound X))

private abbrev input : Fin 1 → Index X → NovikovSeries X.effective Coefficient :=
  fun _ ↦ Pi.single j 1

/-- Moving metric and inverse metric cancel in the retained square-zero window. -/
theorem cancel_norm (i : Index X) :
    extract X Coefficient (seriesNorm X i) * extract X Coefficient (seriesInverseNorm X i) = 1 := by
  rw [seriesNorm, seriesInverseNorm, representative, representative, extract_extend,
    extract_extend, ← map_mul,
    FirstOrderFixedPoints.norm_mul_inverseNorm _ _ _
      (SemisimpleCalibration.presentation X).euler_ne, map_one]

/-- Primitive component of the linear loop at a retained direction. -/
theorem extract_loop (i k : Index X) :
    (extract X Coefficient (seriesLoop X i k)).snd d = linear X (direction X d) 0 i k :=
  (representative_curve X _ d).trans (linear_coefficient X 0 _ i k)

/-- Primitive component of a transported toric basis vector. -/
theorem extract_state (i : Index X) :
    (extract X Coefficient (forwardSeries X i j)).snd d =
      moving X (direction X d) ((request X).restrictions.col j) i :=
  (representative_curve X _ d).trans (forward_snd X i j _)

/-- The constant part of the linear loop is the classical Bernoulli diagonal. -/
theorem loop_zero (i k : Index X) :
    (extract X Coefficient (seriesLoop X i k)).fst =
      Matrix.diagonal (EllipticClassicalDiagonal.diagonal X) i k :=
  (representative_zero X _).trans (linear_constant X 0 i k)

/-- A transported basis vector at curve zero is the original restriction column. -/
theorem state_zero (i : Index X) :
    (extract X Coefficient (forwardSeries X i j)).fst = (request X).restrictions i j :=
  (representative_zero X _).trans (forward_fst X i j)

private theorem fundamental_weight :
    (frame X).surfaceTermWeight (certified X) (curve X d) hb (fundamental 1 _ stableArity)
      (input X j) = ∑ i, moving X (direction X d) ((request X).restrictions.col j) i := by
  rw [GiventalNovikovFrame.Certified.surfaceTermWeight, fundamental_eq_topological]
  change coeffAt ⟨curve X d, hb⟩
    ((FixedPointAlgebra.algebra (certified X).inverseMetricUnit).correlator 1 (Fin 1) _) = _
  rw [FixedPointTFT.correlator_eq]
  simp only [pow_one, Units.inv_mul, one_mul, Fin.prod_univ_one, input, mulVec_single_one,
    col_apply, ← map_sum, coeffAt_project]
  change (extract X Coefficient (∑ i, forwardSeries X i j)).snd d = _
  simp only [map_sum, TrivSqZeroExt.snd_sum, Finset.sum_apply, extract_state]

private theorem kappa_weight :
    (frame X).surfaceTermWeight (certified X) (curve X d) hb (columns 0) (input X j) =
      classicalWeight X (direction X d) ((request X).restrictions.col j) +
      ∑ i, (request X).restrictions i j * (linear X (direction X d) 0 *ᵥ 1) i := by
  rw [kappa_column, kappaGenerator,
    GiventalNovikovFrame.Certified.surface_kappa_divisor_weight_of_loop _ _ _ _ (by decide)]
  simp only [Fin.prod_univ_one, pow_one, input, mulVec_single_one, col_apply, linearLoop]
  change (extract X Coefficient (∑ i, seriesNorm X i * seriesInverseNorm X i *
    (∑ k, seriesLoop X i k) * forwardSeries X i j)).snd d = _
  simp only [map_sum, map_mul, cancel_norm, one_mul, TrivSqZeroExt.snd_sum, Finset.sum_apply,
    TrivSqZeroExt.snd_mul, Pi.add_apply, Pi.smul_apply, op_smul_eq_smul, smul_eq_mul,
    TrivSqZeroExt.fst_sum, loop_zero, state_zero, extract_loop, extract_state, diagonal_apply,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, classicalWeight, mulVec, dotProduct,
    Pi.one_apply, mul_one, Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

private theorem psi_weight :
    (frame X).surfaceTermWeight (certified X) (curve X d) hb (columns 1) (input X j) =
      -(classicalWeight X (direction X d) ((request X).restrictions.col j) +
        ∑ i, (linear X (direction X d) 0 *ᵥ (request X).restrictions.col j) i) := by
  have hc : columns 1 = oneVertex 1 (Fin 1) stableArity 0
      (fun t ↦ if t = 0 then 1 else 0) := by
    simp only [psi_column, fundamental, addLegPsi_oneVertex, ← Pi.zero_def, zero_add]
    rw [show (Pi.single 0 1 : Fin 1 → ℕ) = fun t ↦ if t = 0 then 1 else 0 by
      funext t; exact Pi.single_apply _ _ _]
  rw [hc, GiventalNovikovFrame.Certified.surface_psi_divisor_weight _ _ _ _ (by decide)]
  have empty : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  simp only [empty, Finset.prod_empty, pow_one, input, mulVec_single_one, col_apply, linearLoop,
    mul_one]
  change (extract X Coefficient (∑ i, seriesNorm X i * seriesInverseNorm X i *
    -(∑ k, seriesLoop X i k * forwardSeries X k j))).snd d = _
  simp only [map_sum, map_mul, map_neg, cancel_norm, one_mul, TrivSqZeroExt.snd_sum,
    TrivSqZeroExt.snd_neg, Pi.neg_apply, Finset.sum_apply, TrivSqZeroExt.snd_mul, Pi.add_apply,
    Pi.smul_apply, op_smul_eq_smul, smul_eq_mul, loop_zero, state_zero, extract_loop,
    extract_state, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, classicalWeight, mulVec, dotProduct, col_apply, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  apply congrArg Neg.neg
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem loop_weight :
    (frame X).surfaceTermWeight (certified X) (curve X d) hb (columns 2) (input X j) =
      loopWeight X (direction X d) 0 ((request X).restrictions.col j) := by
  change (frame X).surfaceTermWeight (certified X) (curve X d) hb
    (GiventalNodeFactorization.loop (StableArity.double_option_iff.mpr stableArity)).stratum
      (input X j) = _
  rw [GiventalNovikovFrame.Certified.surface_loop_divisor_weight _ _ _ _ (by decide)]
  simp only [pow_zero, mul_one, Fin.prod_univ_one, input, mulVec_single_one, col_apply,
    linearLoop, loopWeight, loop_automorphisms, Nat.cast_ofNat, map_inv₀, map_ofNat, div_eq_mul_inv]
  apply congrArg (· * _)
  change (extract X Coefficient (∑ i, seriesInverseNorm X i * seriesLoop X i i *
    (seriesNorm X i * forwardSeries X i j))).snd d = _
  have hl (i : Index X) : extract X Coefficient (seriesInverseNorm X i) *
      extract X Coefficient (seriesLoop X i i) * (extract X Coefficient (seriesNorm X i) *
        extract X Coefficient (forwardSeries X i j)) =
      extract X Coefficient (forwardSeries X i j) * extract X Coefficient (seriesLoop X i i) := by
    rw [mul_mul_mul_comm, mul_comm (extract X Coefficient (seriesInverseNorm X i)),
      cancel_norm, one_mul, mul_comm]
  simp only [map_sum, map_mul, hl, TrivSqZeroExt.snd_sum, Finset.sum_apply,
    TrivSqZeroExt.snd_mul, Pi.add_apply, Pi.smul_apply, op_smul_eq_smul, smul_eq_mul,
    loop_zero, state_zero, extract_loop, extract_state, diagonal_apply_eq, classicalWeight,
    Finset.sum_add_distrib]
  rw [add_comm]
  exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (Z : StrataRealization C 1 (Fin 1)) (P : PsiClasses C)
    (F : ForgetfulPushforward C I) (N : NonseparatingPushforward C I)
    (H : EllipticRealization Z P F N)

attribute [local instance] strataRealizationModule

include H in
/-- Realizing the two archived divisor rows identifies κ₁ and the ordered loop. -/
theorem EllipticRealization.divisors :
    P.kappa F 1 (Fin 1) stableArity 1 = P.psi 1 (Fin 1) stableArity 0 ∧
    P.psi 1 (Fin 1) stableArity 0 =
      (1 / 24 : Coefficient) • N.push 0 (Fin 1) stableArity 1 := by
  have hk := GenusOnePsi.evaluated_kappa_eq_psi Z.map H.rows
  rw [H.kappa, H.cotangent] at hk
  have hp := GenusOnePsi.evaluated_relation GenusOnePsiReplay.presentation
    GenusOnePsiReplay.accepted Z.map H.rows
  rw [H.cotangent, ← GenusOnePsi.loop_column, H.loop] at hp
  change P.psi 1 (Fin 1) stableArity 0 = (algebraMap ℚ Coefficient (1 / 24)) • _ at hp
  simp only [map_div₀, map_one, map_ofNat] at hp
  exact ⟨hk, hp⟩

include H in
/-- In the first positive energy window the full elliptic packet is the
moving trace times the fundamental class. The divisor cancellation uses
the two realized genus-one rows, including the ordered self-gluing. -/
theorem elliptic_surfaceClass :
    (frame X).surfaceClass (certified X) (curve X d) hb 1 Z (fun _ ↦ Pi.single j 1) =
      (∑ i, moving X (direction X d) ((request X).restrictions.col j) i) •
        (1 : C.H 1 (Fin 1)) := by
  obtain ⟨hk, hp⟩ := H.divisors
  rw [← calibrated_class _ F N P _ hk hp]
  change ∑ x ∈ @boundedStrata (Fin 1) _ (Classical.decEq _) 1 1,
    (frame X).surfaceTermWeight (certified X) (curve X d) hb x (input X j) •
      Z.map (StrataModule.basis x) = _
  rw [show Classical.decEq (Fin 1) = (inferInstance : DecidableEq (Fin 1)) from
    Subsingleton.elim _ _, EllipticPacketClassical.sum_frame]
  rw [fundamental_weight, kappa_weight, psi_weight, loop_weight, H.fundamental,
    H.kappa, H.cotangent, H.loop, neg_smul, ← sub_eq_add_neg]
  rfl

/-- The one-cotangent descendant before integration. The two summands are the
ancestor and the zero-curve graph with the raised two-point tail insertion. -/
def ellipticDescendantClass : C.H 1 (Fin 1) :=
  (frame X).surfaceClass (certified X) (curve X d) hb 1 Z
      (fun _ i ↦ NovikovSeries.C X.effective ((Pi.single j 1 : Index X → Coefficient) i)) *
      P.psi 1 (Fin 1) stableArity 0 +
    (frame X).surfaceClass (certified X) 0
      (by rw [bounded_frame]; exact Finset.mem_insert_self ..) 1 Z
      (fun _ i ↦ NovikovSeries.C X.effective
        (PrimitivePacketTails.calibration X 1 (curve X d) (Pi.single j 1) i))

/-- Integration recovers the packet's descendant reduction at the original marking. -/
theorem integrate_ellipticDescendantClass (I : StableCurveIntegration C) :
    I.integrate 1 (Fin 1) stableArity (ellipticDescendantClass X d j hb Z P) =
      PacketDescendant.descendant (frame X) (certified X) stableArity Z P I
        (PrimitivePacketTails.calibration X) (by decide) (curve X d) hb 1
        (fun _ ↦ Pi.single j 1) := by
  have h0 : 0 ∈ X.effective.bounded (bound X) := by
    rw [bounded_frame]
    exact Finset.mem_insert_self ..
  rw [PacketDescendant.primitive_one _ _ _ _ _ _ _ _ _ hb h0
    (PrimitiveElliptic.tail_splittings (direction X d)), ellipticDescendantClass, map_add]
  simp only [PacketDescendant.ancestor, PsiClasses.monomial, Fin.prod_univ_one,
    Pi.one_apply, Pi.zero_apply, pow_one, pow_zero, mul_one]

include H in
/-- The tail trace survives in degree zero. The cotangent coefficient is
twenty-four times the complete equivariant descendant. -/
theorem ellipticDescendantClass_eq :
    ellipticDescendantClass X d j hb Z P = EllipticCoverStabilization.normal P
      (∑ i, ((request X).restrictions *ᵥ
        (SemisimpleCalibration.raised X 0 (direction X d)).col j) i)
      (24 * PrimitiveElliptic.descendant X (direction X d) j) := by
  obtain ⟨hk, hp⟩ := H.divisors
  have hc : PrimitivePacketTails.calibration X 1 (curve X d) (Pi.single j 1) =
      (SemisimpleCalibration.raised X 0 (direction X d)).col j :=
    (PrimitivePacketTails.calibration_column X 0 d j).trans
      (PrimitiveEllipticAllPowers.column_native X (direction X d) 0 j)
  rw [ellipticDescendantClass, elliptic_surfaceClass_mul_psi X d j Z P H.fundamental, hc,
    EllipticPacketClassical.surfaceClass_zero_eq_classValue X F N P _ Z
      H.fundamental H.kappa H.cotangent H.loop]
  simp only [NovikovSeries.coeff_C_zero]
  rw [EllipticClassicalDiagonal.classValue_diagonal X F N P _ _ hk hp,
    sub_eq_add_neg, add_left_comm, ← neg_smul, ← add_smul,
    EllipticCoverStabilization.normal, PrimitiveElliptic.descendant,
    EllipticClassicalReplay.primary]
  congr 2
  ring

end AxiomaticGW.GKM.PrimitiveNovikovWindow
