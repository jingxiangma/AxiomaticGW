/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubicHodge
public import AxiomaticGW.GKM.Fixtures.SurfaceHodgeCohFT
public import AxiomaticGW.GKM.Fixtures.SurfaceGenusTwoGeometry

/-! # Unmarked genus-two Hodge classes in the cubic Bernoulli frame

The two tangent characters contribute a single Euler factor and two normalized
dual Hodge polynomials. The quadratic term uses the Mumford square relation.
The cubic term can be integrated independently by the two ordered boundary maps.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.UnmarkedGenusTwoHodge

open EquivariantCoefficients EquivariantCalibrationReplay HodgeCohFT
open EllipticClassicalDiagonal (diagonal tangent tangent_frame tangent_ne_zero)
open GenusTwoClassicalCubic (cubicLog)
open BlowupQuantumIdempotents (Index)
open SurfaceHodgeCohFT (tangentUnit)
open GiventalEllipticTwoFrame (handleStable)
open PrimitiveNovikovWindow (GenusTwoGeometry UnitGeometry)
open StrataModule (basis)
open scoped TensorProduct

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    (H : HodgeChernPolynomial C)

local notation "s" => GiventalGenusTwoHandle.stable (Fin 0)

/-- The first Chern class on the unmarked space. -/
def first : C.H 2 (Fin 0) := (H.total 2 _ s).coeff 1

/-- The second Chern class on the unmarked space. -/
def second : C.H 2 (Fin 0) := (H.total 2 _ s).coeff 2

/-- The linear Hodge term has codimension one. -/
theorem first_degree : first H ∈ (C.H 2 (Fin 0)).degree 1 := H.homogeneous 2 _ s 1

/-- The second Chern class has codimension two. -/
theorem second_degree : second H ∈ (C.H 2 (Fin 0)).degree 2 := H.homogeneous 2 _ s 2

/-- The product of the two positive Chern classes is in top codimension. -/
theorem first_second_degree : first H * second H ∈ (C.H 2 (Fin 0)).degree 3 :=
  SetLike.mul_mem_graded (first_degree H) (second_degree H)

private theorem product (u v : Coefficient) :
    (evaluate H u).value 2 _ s * (evaluate H v).value 2 _ s =
      1 + (u + v) • first H + (u ^ 2 + v ^ 2) • second H +
        (u * v) • first H ^ 2 + (u * v * (u + v)) • (first H * second H) := by
  have hz : second H * second H = 0 :=
    C.eq_zero_of_dimension_lt 2 _ s _ _ (SetLike.mul_mem_graded
      (second_degree H) (second_degree H)) (by decide)
  rw [evaluate_genus_two, evaluate_genus_two, ← first, ← second]
  simp only [Algebra.smul_def, map_mul, map_add, map_pow]
  linear_combination (algebraMap Coefficient (C.H 2 (Fin 0)) u ^ 2 *
    algebraMap Coefficient (C.H 2 (Fin 0)) v ^ 2) * hz

private theorem weights (i : Index X) :
    let u := -(tangent X i 0)⁻¹
    let v := -(tangent X i 1)⁻¹
    u + v = 12 * diagonal X i ∧
      u * v * (u + v) = 576 * diagonal X i ^ 3 + 120 * cubicLog X i := by
  dsimp only
  rw [diagonal, (tangent_frame X i).1, (tangent_frame X i).2, cubicLog,
    ClassicalBernoulliLoop.logWeight_three]
  constructor <;> field_simp [tangent_ne_zero X i 0, tangent_ne_zero X i 1] <;> ring

private theorem raw (a : Fin 0 → Index X → Coefficient) :
    (SurfaceHodgeCohFT.theory X H).omega 2 _ s a =
      ∑ i, (request X).euler i •
        (1 + (12 * diagonal X i) • first H +
          ((tangent X i 0)⁻¹ ^ 2 + (tangent X i 1)⁻¹ ^ 2) • second H +
          ((tangent X i 0)⁻¹ * (tangent X i 1)⁻¹) • first H ^ 2 +
          (576 * diagonal X i ^ 3 + 120 * cubicLog X i) • (first H * second H)) := by
  rw [SurfaceHodgeCohFT.theory, theory_genus_two]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.prod_univ_zero, one_mul, Fin.prod_univ_two, Units.val_mul, Fin.prod_univ_two,
    Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, (tangent_frame X i).2]
  change (tangent X i 0 * tangent X i 1) •
    ((evaluate H (-(tangent X i 0)⁻¹)).value 2 _ s *
      (evaluate H (-(tangent X i 1)⁻¹)).value 2 _ s) = _
  rw [product, (weights X i).2, (weights X i).1, neg_sq, neg_sq, neg_mul_neg]

/-- The full class in Bernoulli logarithm coordinates. Only the
codimension-two term needs the Mumford square relation. -/
theorem expansion (hM : first H ^ 2 = 2 * second H)
    (a : Fin 0 → Index X → Coefficient) :
    (SurfaceHodgeCohFT.theory X H).omega 2 _ s a =
      ∑ i, (request X).euler i •
        (1 + (12 * diagonal X i) • first H + (72 * diagonal X i ^ 2) • first H ^ 2 +
          (576 * diagonal X i ^ 3 + 120 * cubicLog X i) • (first H * second H)) := by
  rw [raw]
  apply Finset.sum_congr rfl
  intro i _
  have h : (tangent X i 0)⁻¹ ^ 2 + (tangent X i 1)⁻¹ ^ 2 +
      2 * ((tangent X i 0)⁻¹ * (tangent X i 1)⁻¹) = 2 * (72 * diagonal X i ^ 2) := by
    have hq := congrArg (fun x : Coefficient ↦ x ^ 2) (weights X i).1
    linear_combination hq
  rw [hM, eq_sub_of_add_eq h]
  congr 1
  simp only [Algebra.smul_def, map_sub, map_mul, map_ofNat]
  ring

local notation "t" => handleStable
local notation "e₀" => Equiv.symm (finSumFinEquiv : Fin 0 ⊕ Fin 0 ≃ Fin 0)

/-- On the nonseparating divisor the normalization has rank one. -/
theorem handle_second : C.nonseparating 1 _ s (second H) = 0 := by
  change (C.nonseparating 1 _ s).toRingHom _ = _
  rw [second, ← Polynomial.coeff_map, H.nonseparating 1 _ s]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (H.rank 1 _ _) (by decide))

/-- On the separating divisor the top Chern class is the exterior product
of the first Chern classes of the two elliptic Hodge lines. -/
theorem separating_second :
    GiventalGenusTwoSeparating.pull C (second H) =
      (H.total 1 _ t).coeff 1 ⊗ₜ[Coefficient] (H.total 1 _ t).coeff 1 := by
  have hr := congrArg (fun f ↦ Polynomial.coeff f 2)
    (H.rename 2 _ _ s (handleStable.separating t) e₀)
  rw [Polynomial.coeff_map] at hr
  change C.separating 1 1 _ _ t t ((C.rename 2 _ _ s _ e₀).toAlgHom.toRingHom _) = _
  rw [second, hr]
  change (C.separating 1 1 _ _ t t).toRingHom _ = _
  have hz : (H.total 1 _ t).coeff 2 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (H.rank 1 _ t) (by decide))
  rw [← Polynomial.coeff_map, H.separating 1 1 _ _ t t, Polynomial.coeff_mul,
    show Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(2, 0), (1, 1), (0, 2)} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Polynomial.coeff_map, hz, map_zero, zero_mul, mul_zero, zero_add, add_zero,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    one_mul]

open GiventalGenusTwoBoundary (irr sep)

variable {Z : ∀ l V, [Fintype V] → StrataRealization C l V}
    {G : GiventalSmallSplits.Geometry Z} (J : GenusTwoGeometry G) (U : UnitGeometry G)

local notation "M" => Z 2 (Fin 0)
local notation "I" => G.elliptic.integration
local notation "F" => G.elliptic.sep
local notation "N" => G.elliptic.irr
local notation "P" => G.elliptic.psi

variable (hirr : (Z 2 (Fin 0)).map (basis GiventalGenusTwoBoundary.irr) =
      G.elliptic.irr.push 1 (Fin 0) (GiventalGenusTwoHandle.stable (Fin 0)) 1)
    (hsep : C.rename 2 (Fin 0) (Fin 0 ⊕ Fin 0) (GiventalGenusTwoHandle.stable (Fin 0))
      (handleStable.separating handleStable) (finSumFinEquiv : Fin 0 ⊕ Fin 0 ≃ Fin 0).symm
      ((Z 2 (Fin 0)).map (basis GiventalGenusTwoBoundary.sep)) =
      G.elliptic.sep.push 1 1 (Fin 0) (Fin 0) handleStable handleStable 1)

include U in
private theorem elliptic :
    (I).integrate 1 _ t ((J.chern.total 1 _ t).coeff 1) = 1 / 24 := by
  rw [← J.chern.rename 1 _ _ GenusOnePsi.stableArity t (finSuccEquiv 0),
    Polynomial.coeff_map, J.ellipticHodge]
  change (I).integrate 1 _ t (C.rename 1 _ _ _ _ _ _) = _
  rw [(P).rename_psi, finSuccEquiv_zero]
  have h := EllipticPairVolumes.integral G.elliptic.forget F N P U.ellipticVolumes t
    (Pi.single none 1) 0 (by decide)
  rw [(P).monomial_single, pow_one, pow_zero, mul_one, show EllipticPairVolumes.moment
    (Pi.single none 1 : Option (Fin 0) → ℕ) 0 = 1 by decide, Nat.cast_one] at h
  exact h

/-- The ordered boundary convention doubles the usual Picard discriminant. -/
theorem discriminant :
    (20 : Coefficient) • first J.chern =
      (M).map (basis irr) + (2 : Coefficient) • (M).map (basis sep) := by
  rw [J.picard.irr_eq, J.picard.sep_eq, J.ambientHodge, first]
  simp only [Algebra.smul_def, map_ofNat]
  ring

include U hirr hsep

/-- The irreducible boundary contributes zero and the separating boundary
contributes the product of the two elliptic volumes. -/
theorem top :
    (I).integrate 2 _ s (first J.chern * second J.chern) = 1 / 5760 := by
  have h₁ : (I).integrate 2 _ s (second J.chern * (M).map (basis irr)) = 0 := by
    rw [hirr, (N).integrate_mul_push 1, handle_second, zero_mul, map_zero]
  have h₂ : (I).integrate 2 _ s (second J.chern * (M).map (basis sep)) =
      (1 / 24) * (1 / 24) := by
    rw [← (I).integrate_rename 2 _ _ s (handleStable.separating t) e₀, map_mul, hsep,
      (F).integrate_mul_push 1 1, mul_one]
    change (I).tensorIntegral 1 1 _ _ t t (GiventalGenusTwoSeparating.pull C _) = _
    rw [separating_second, (I).tensorIntegral_tmul, elliptic J U]
  apply mul_left_cancel₀ (show (20 : Coefficient) ≠ 0 by norm_num)
  rw [← smul_eq_mul, ← map_smul, mul_comm (first J.chern), ← mul_smul_comm,
    discriminant, mul_add, mul_smul_comm, map_add, map_smul, h₁, h₂, smul_eq_mul]
  norm_num

/-- The Mumford square identifies the cubic volume with twice the
integral of the product of the positive Chern classes. -/
theorem cube (hM : first J.chern ^ 2 = 2 * second J.chern) :
    (I).integrate 2 _ s (first J.chern ^ 3) = 1 / 2880 := by
  rw [pow_succ, hM, mul_assoc, mul_comm (second J.chern), two_mul, map_add, top J U hirr hsep]
  norm_num

/-- The integrated cubic coefficient is independent of the Mumford square.
Every lower-degree summand drops out by dimension. -/
theorem integral (a : Fin 0 → Index X → Coefficient) :
    (I).integrate 2 _ s ((SurfaceHodgeCohFT.theory X J.chern).omega 2 _ s a) =
      ∑ i, (request X).euler i * (576 * diagonal X i ^ 3 + 120 * cubicLog X i) / 5760 := by
  rw [raw, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h₁ := first_degree J.chern
  have h₂ := second_degree J.chern
  simp only [map_smul, map_add, smul_eq_mul, pow_two (first J.chern),
    (I).integrate_of_degree_ne 2 _ s 0 1 SetLike.GradedOne.one_mem (by decide),
    (I).integrate_of_degree_ne 2 _ s _ _ h₁ (by decide),
    (I).integrate_of_degree_ne 2 _ s _ _ h₂ (by decide),
    (I).integrate_of_degree_ne 2 _ s _ _ (SetLike.mul_mem_graded h₁ h₁) (by decide),
    top J U hirr hsep, mul_zero, zero_add]
  ring

end AxiomaticGW.GKM.UnmarkedGenusTwoHodge
