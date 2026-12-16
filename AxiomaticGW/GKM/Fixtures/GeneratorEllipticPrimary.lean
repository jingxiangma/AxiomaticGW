/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GeneratorCalibration
public import AxiomaticGW.GKM.Fixtures.GeneratorQuadraticFactors
public import AxiomaticGW.GKM.Fixtures.PrimitivePacketEllipticClass

/-! # One-marked elliptic primary class at a retained Mori generator

Project the packet to dual numbers before contracting the four strata.
The linear loop multiplies the moving state in the translation, the leg and
the loop, with different choices of the state index. Only the two branches
of the self-gluing contribute a symmetry factor.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GeneratorProjection

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open GenusOnePsi TautologicalStratum GiventalGraphAction
open PrimitiveElliptic PrimitiveBlowupPacket
open SmallQuantumGeneratorComparison (generator)
open BlowupQuantumIdempotents (Index Direction)

variable (X : SurfaceTarget) (d : Direction X) {E : ℕ}
    (hb : generator X d ∈ X.effective.bounded E)
    {g h u : Index X → NovikovSeries X.effective Coefficient}
    {P Q η : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (f : GiventalNovikovFrame.Certified X.effective E g P Q η u)
    (jet : GiventalNovikovJet.Certified X.effective E 2 g h R T)
    (native : Native X d g h P R)
    (j : Index X)

/-- Use the rational algebra of the generator projection for symmetry weights. -/
local instance ellipticDualAlgebra : Algebra ℚ (DualNumber Coefficient) := dualAlgebra Coefficient

local notation "ε" => extract X Coefficient d
local notation "J" => factors X Coefficient d hb jet
local notation "A" => Matrix.col (Matrix.map P ε) j
local notation "a₀" => Matrix.col (StateSpaceCertificate.Request.restrictions (request X)) j
local notation:arg "W " x:arg => TrivSqZeroExt.snd (Factors.stratumCoefficient J x (fun _ ↦ A))

include hb jet in
private theorem cancel (i : Index X) : ε (g i) * ε (h i) = 1 :=
  (mul_comm ..).trans ((laws X Coefficient d hb jet).reciprocal i)

include native

private theorem moving_product (i k t : Index X) :
    (ε (R 1 i k) * A t).snd =
      (if i = k then moving X d a₀ t * EllipticClassicalDiagonal.diagonal X i else 0) +
        a₀ t * linear X d 0 i k := by
  have hr := congrFun (congrFun native.linear i) k
  have hp := congrFun (congrFun native.basis t) j
  simp only [Matrix.map_apply] at hr hp
  simp only [col_apply, Matrix.map_apply, hr, hp, TrivSqZeroExt.snd_mul,
    TrivSqZeroExt.snd_map, TrivSqZeroExt.fst_map, LinearMap.proj_apply, op_smul_eq_smul,
    smul_eq_mul, forward_fst, forward_snd, linear_constant, linear_coefficient, Pi.zero_apply,
    diagonal_apply, ite_mul, zero_mul]
  congr 1
  split <;> ring

private theorem fundamental_weight :
    W (fundamental 1 _ stableArity) = ∑ i, moving X d a₀ i := by
  rw [Factors.fundamental_coefficient]
  simp only [vertex_empty, pow_one, cancel X d hb jet, one_mul, Fin.prod_univ_one, leg_zero,
    TrivSqZeroExt.snd_sum, native.basis, col_apply, Matrix.map_apply, TrivSqZeroExt.snd_map,
    LinearMap.proj_apply, forward_snd]

private theorem kappa_weight :
    W (columns 0) = classicalWeight X d a₀ + ∑ i, a₀ i * (linear X d 0 *ᵥ 1) i := by
  have hd := (columns_codimension 0).le.trans (by decide : 1 ≤ 2)
  rw [kappa_column, kappaGenerator, oneVertex_codimension] at hd
  rw [kappa_column, kappaGenerator, GiventalUnitBoundary.corolla_coefficient _ _ _ _ _ hd]
  simp only [vertex_kappa, pow_one, cancel X d hb jet, one_mul, Fin.prod_univ_one, leg_zero,
    Finset.sum_mul, TrivSqZeroExt.snd_sum, moving_product X d native j, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, classicalWeight, mulVec, dotProduct,
    Pi.one_apply, mul_one, Finset.mul_sum]

private theorem psi_weight :
    W (columns 1) = -(classicalWeight X d a₀ + ∑ i, (linear X d 0 *ᵥ a₀) i) := by
  have hd := (columns_codimension 1).le.trans (by decide : 1 ≤ 2)
  simp only [psi_column, fundamental, addLegPsi_oneVertex, ← Pi.zero_def, zero_add,
    oneVertex_codimension] at hd
  simp only [psi_column, fundamental, addLegPsi_oneVertex, ← Pi.zero_def, zero_add,
    GiventalUnitBoundary.corolla_coefficient _ _ _ _ _ hd, Fin.prod_univ_one, Pi.single_eq_same,
    vertex_empty, pow_one, cancel X d hb jet, one_mul, leg_one, Finset.sum_neg_distrib,
    TrivSqZeroExt.snd_neg, TrivSqZeroExt.snd_sum, moving_product X d native j,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, classicalWeight,
    mulVec, dotProduct]
  apply congrArg Neg.neg
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem loop_weight : W (columns 2) = loopWeight X d 0 a₀ := by
  have half : algebraMap ℚ (DualNumber Coefficient) (2 : ℚ)⁻¹ =
      TrivSqZeroExt.inl (algebraMap ℚ Coefficient (2 : ℚ)⁻¹) := rfl
  change W ((GiventalNodeFactorization.loop
    (StableArity.double_option_iff.mpr stableArity)).stratum) = _
  rw [GiventalNodeFactorization.loop_coefficient _ (by decide), half, TrivSqZeroExt.snd_mul,
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, op_smul_eq_smul, smul_zero, add_zero,
    smul_eq_mul, map_inv₀, map_ofNat, loopWeight, loop_automorphisms, Nat.cast_ofNat,
    div_eq_inv_mul, TrivSqZeroExt.snd_sum]
  simp only [edge_zero, vertex_empty, pow_zero, mul_one, Fin.prod_univ_one, leg_zero,
    mul_assoc, ← mul_assoc (ε (h _)) (ε (g _)), (laws X Coefficient d hb jet).reciprocal,
    one_mul, moving_product X d native j, if_true, Finset.sum_add_distrib, classicalWeight]

/-- The entire primary class, including the moving fundamental coefficient,
equals the projected primitive graph. The four stratum identifications suffice
before any elliptic divisor relation or volume formula is applied. -/
theorem elliptic_primary {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (Z : StrataRealization C 1 (Fin 1)) (ψ : PsiClasses C)
    (F : ForgetfulPushforward C I) (N : NonseparatingPushforward C I)
    (H : PrimitiveNovikovWindow.EllipticRealization Z ψ F N) :
    f.surfaceClass jet (generator X d) hb 1 Z (fun _ ↦ Pi.single j 1) =
      PrimitiveElliptic.classValue X d F N ψ 0 a₀ := by
  rw [GiventalNovikovFrame.Certified.surfaceClass, graphClass X Coefficient d hb jet,
    Factors.class_at_dimension _ _ stableArity (by decide),
    show Classical.decEq (Fin 1) = (inferInstance : DecidableEq (Fin 1)) from Subsingleton.elim _ _]
  simp only [mulVec_single_one]
  change ∑ x ∈ boundedStrata (Fin 1) 1 1, W x • Z.map (StrataModule.basis x) = _
  rw [EllipticPacketClassical.sum_frame, fundamental_weight X d hb jet native j,
    kappa_weight X d hb jet native j, psi_weight X d hb jet native j,
    loop_weight X d hb jet native j, H.fundamental, H.kappa, H.cotangent, H.loop,
    neg_smul, ← sub_eq_add_neg]
  rfl

end AxiomaticGW.GKM.GeneratorProjection
