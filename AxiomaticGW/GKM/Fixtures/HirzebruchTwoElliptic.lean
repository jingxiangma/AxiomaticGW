/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoWindow
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticContractionFactors
public import AxiomaticGW.GKM.Fixtures.PrimitivePacketEllipticHigher
public import AxiomaticGW.GKM.GiventalRefinementPacket
public import AxiomaticGW.GKM.SurfaceFlatHandleTensor
public import AxiomaticGW.GKM.EllipticCoverStabilization

/-! # One-marked genus-one primary class at twice the exceptional curve

The degree-two contribution of the frame times the linear loop includes the
product of their two exceptional coefficients. Only the fundamental stratum
and the three divisor strata survive on the one-marked elliptic space.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open EquivariantCoefficients Matrix GenusOnePsi TautologicalStratum
open GiventalNovikovGraphAction GiventalNovikovEdge
open GiventalGraphAction (Factors)
open SurfaceQuadratic.QuadraticContraction
open EllipticCoverStabilization (normal)
open PrimitiveNovikovWindow (EllipticRealization)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D₁" => SurfaceTarget.effective X
local notation "M" => Matrix (Fin 4) (Fin 4) (NovikovSeries D₁ Coefficient)

/-- The double exceptional coefficient of the genus-one topological trace. -/
def doubleTrace (P : M) (j : Fin 4) : Coefficient :=
  ∑ i, P i j ![2, 0]

/-- The three possible distributions of twice the exceptional class between the
linear loop and the input frame. The two frame indices need not coincide. -/
def doubleConvolution (P : M) (R : ℕ → M) (i k t j : Fin 4) : Coefficient :=
  R 1 i k 0 * P t j ![2, 0] + R 1 i k ![1, 0] * P t j ![1, 0] + R 1 i k ![2, 0] * P t j 0

/-- Translation minus leg correction plus the self-gluing. The ordered loop
has class 24ψ and a symmetry factor of one half. -/
def doublePsi (P : M) (R : ℕ → M) (j : Fin 4) : Coefficient :=
  (∑ i, ∑ k, (doubleConvolution P R i k i j - doubleConvolution P R i k k j)) +
    12 * ∑ i, doubleConvolution P R i i i j

variable {g h u : Fin 4 → NovikovSeries D₁ Coefficient}
    {P Q η : M} {R : ℕ → M}
    {T : ℕ → Fin 4 → NovikovSeries D₁ Coefficient}
    (f : GiventalNovikovFrame.Certified D₁ 2 g P Q η u)
    (jet : GiventalNovikovJet.Certified D₁ 2 2 g h R T)

/-- The rational symmetry weights in the energy-two coefficient ring. -/
local instance : Algebra ℚ (Coefficients D₁ Coefficient 2) := rationalAlgebra D₁ Coefficient 2

local notation "π" => project D₁ 2
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)

private theorem conv (P : M) (R : ℕ → M) (i k t j : Fin 4) :
    NovikovSeries.coeff D₁ β (R 1 i k * P t j) = doubleConvolution P R i k t j := by
  rw [NovikovSeries.coeff_mul, double_splittings, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, doubleConvolution, add_assoc]
  rfl

include jet in
private theorem cancel (i : Fin 4) : π (g i) * π (h i) = 1 :=
  (mul_comm ..).trans (reciprocal X jet i)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (Z : StrataRealization C 1 (Fin 1)) (ψ : PsiClasses C)
    (U : ForgetfulPushforward C I) (N : NonseparatingPushforward C I)
    (H : EllipticRealization Z ψ U N)

section Weights
variable (j : Fin 4)
local notation:arg "W " x:arg => coeffAt (Subtype.mk β double_mem)
  (Factors.stratumCoefficient (factors jet) x (fun _ ↦ Matrix.col P j))

private theorem fundamental_weight :
    W (fundamental 1 _ stableArity) = doubleTrace P j := by
  rw [Factors.fundamental_coefficient]
  simp only [vertex_empty X jet, pow_one, cancel jet, one_mul, Fin.prod_univ_one, leg_zero,
    col_apply, ← map_sum, coeffAt_project]
  change NovikovSeries.coeff D₁ β (∑ i, P i j) = _
  simp only [map_sum, NovikovSeries.coeff_apply, doubleTrace]

private theorem kappa_weight :
    W (columns 0) = ∑ i, ∑ k, doubleConvolution P R i k i j := by
  have hd := (columns_codimension 0).le.trans (by decide : 1 ≤ 2)
  rw [kappa_column, kappaGenerator, oneVertex_codimension] at hd
  rw [kappa_column, kappaGenerator, GiventalUnitBoundary.corolla_coefficient _ _ _ _ _ hd]
  simp only [vertex_kappa X jet, pow_one, cancel jet, one_mul, Fin.prod_univ_one, leg_zero,
    col_apply, SurfaceQuadratic.projectedLoop, Matrix.map_apply, Finset.sum_mul, ← map_mul,
    ← map_sum, coeffAt_project]
  change NovikovSeries.coeff D₁ β (∑ i, ∑ k, R 1 i k * P i j) = _
  simp only [map_sum, conv]

private theorem psi_weight :
    W (columns 1) = -(∑ i, ∑ k, doubleConvolution P R i k k j) := by
  have hd := (columns_codimension 1).le.trans (by decide : 1 ≤ 2)
  simp only [psi_column, fundamental, addLegPsi_oneVertex, ← Pi.zero_def, zero_add,
    oneVertex_codimension] at hd
  simp only [psi_column, fundamental, addLegPsi_oneVertex, ← Pi.zero_def, zero_add,
    GiventalUnitBoundary.corolla_coefficient _ _ _ _ _ hd, Fin.prod_univ_one, Pi.single_eq_same,
    vertex_empty X jet, pow_one, cancel jet, one_mul, GiventalUnitBoundary.leg_one jet (by decide),
    col_apply, Finset.sum_neg_distrib, ← map_mul, ← map_sum, ← map_neg, coeffAt_project]
  change NovikovSeries.coeff D₁ β (-(∑ i, ∑ k, R 1 i k * P k j)) = _
  simp only [map_neg, map_sum, conv]

private theorem loop_weight :
    W (columns 2) = (∑ i, doubleConvolution P R i i i j) / 2 := by
  change W ((GiventalNodeFactorization.loop
    (StableArity.double_option_iff.mpr stableArity)).stratum) = _
  rw [GiventalNodeFactorization.loop_coefficient _ (by decide), mul_comm,
    GiventalRefinementPacket.coeffAt_rational_mul, map_inv₀, map_ofNat, ← div_eq_mul_inv]
  congr 1
  simp only [edge_zero X jet, vertex_empty X jet, pow_zero, mul_one, Fin.prod_univ_one, leg_zero,
    mul_assoc, ← mul_assoc (π (h _)) (π (g _)), reciprocal X jet, one_mul]
  simp only [SurfaceQuadratic.projectedLoop, Matrix.map_apply, col_apply, ← map_mul, ← map_sum,
    coeffAt_project]
  change NovikovSeries.coeff D₁ β (∑ i, R 1 i i * P i j) = _
  simp only [map_sum, conv]

include H in
/-- For each flat basis state, the complete primary class is determined by
the finite trace and the three convolutions above. -/
theorem double_primary_column :
    f.flatTensor jet β double_mem 1 Z (fun _ ↦ Pi.single j 1) =
      normal ψ (doubleTrace P j) (doublePsi P R j) := by
  have hs : (fun i ↦ NovikovSeries.C D₁ ((Pi.single j 1 : Fin 4 → Coefficient) i)) =
      Pi.single j (1 : NovikovSeries D₁ Coefficient) := by
    funext i
    simp only [Pi.single_apply, apply_ite (NovikovSeries.C D₁), map_one, map_zero]
  obtain ⟨hk, hp⟩ := H.divisors
  have hl : N.push 0 (Fin 1) stableArity 1 =
      (24 : Coefficient) • ψ.psi 1 (Fin 1) stableArity 0 := by
    rw [hp, smul_smul]
    norm_num
  rw [f.flatTensor_apply, GiventalNovikovFrame.Certified.surfaceClass, graphClass,
    Factors.class_at_dimension _ _ stableArity (by decide),
    show Classical.decEq (Fin 1) = (inferInstance : DecidableEq (Fin 1)) from Subsingleton.elim _ _]
  simp only [hs, mulVec_single_one]
  change ∑ x ∈ boundedStrata (Fin 1) 1 1, W x • Z.map (StrataModule.basis x) = _
  rw [EllipticPacketClassical.sum_frame, fundamental_weight jet j,
    kappa_weight jet j, psi_weight jet j, loop_weight jet j,
    H.fundamental, H.kappa, H.cotangent, H.loop, hk, hl, normal, smul_smul,
    add_assoc, add_assoc, ← add_smul, ← add_smul]
  congr 2
  simp only [doublePsi, Finset.sum_sub_distrib]
  ring

end Weights

include H

/-- The primary tensor on any flat state, with only the four finite column
coefficients left to evaluate. -/
theorem double_primary (a : Fin 4 → Coefficient) :
    f.flatTensor jet β double_mem 1 Z (fun _ ↦ a) =
      normal ψ (∑ j, a j * doubleTrace P j) (∑ j, a j * doublePsi P R j) := by
  let linear := (f.flatTensor jet β double_mem 1 Z).toLinearMap 0 0
  have eval (v : Fin 4 → Coefficient) :
      linear v = f.flatTensor jet β double_mem 1 Z (fun _ ↦ v) := by
    unfold linear
    rw [MultilinearMap.toLinearMap_apply]
    congr 1
    funext i
    fin_cases i
    rfl
  have basis : ∑ j, a j • (Pi.single j 1 : Fin 4 → Coefficient) = a := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  conv_lhs => rw [← eval, ← basis, map_sum]
  simp only [map_smul]
  simp only [eval, double_primary_column f jet Z ψ U N H, normal, smul_add,
    smul_smul, Finset.sum_add_distrib, Finset.sum_smul]

/-- Integration pairs only the cotangent coefficient with the ordered-loop volume. -/
theorem double_integral (a : Fin 4 → Coefficient) :
    I.integrate 1 (Fin 1) stableArity (f.flatTensor jet β double_mem 1 Z (fun _ ↦ a)) =
      (∑ j, a j * doublePsi P R j) / 24 := by
  rw [double_primary f jet Z ψ U N H, EllipticCoverStabilization.integrate_normal ψ H.integrate_psi]

/-- A replay may supply the four trace entries and the four cotangent entries
independently. Checking them on the basis suffices for the full class. -/
theorem double_primary_of_columns (trace top : Fin 4 → Coefficient)
    (htrace : ∀ j, doubleTrace P j = trace j) (htop : ∀ j, doublePsi P R j = top j)
    (a : Fin 4 → Coefficient) :
    f.flatTensor jet β double_mem 1 Z (fun _ ↦ a) =
      normal ψ (∑ j, a j * trace j) (∑ j, a j * top j) := by
  rw [double_primary f jet Z ψ U N H]
  simp only [htrace, htop]

end AxiomaticGW.GKM.HirzebruchTwoWindow
