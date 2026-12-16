/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfaceGenusTwoSeparatingGeometry

/-! # Genus-two frame on the product of elliptic components

The raw separating divisor retains the order-two exchange of components.
The eight degree-two classes are reduced by the held relation rows prior
to restriction. Only the cross term of the square survives.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoSeparating

open GiventalGenusTwoHandle (stable)
open GiventalEllipticTwoFrame (handleStable)
open GiventalGenusTwoBoundary (kappa irr sep separatingMass Relations)
open GiventalGenusTwoHandleMoments (column_two column_square one_kappa)
open TautologicalStratum AdmcyclesGenusTwo
open StrataModule (basis)
open scoped TensorProduct

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C} {U : ForgetfulPushforward C I}
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    {P : PsiClasses C} {Z : StrataRealization C 2 (Fin 0)} (G : Geometry U F N P Z)

local notation "s" => stable (Fin 0)
local notation "ξ" => P.psi 1 (Option (Fin 0)) handleStable none
local notation "u" => (1 : C.H 1 (Option (Fin 0)))

include G

/-- The logarithmic kappa divisor restricts to the sum of the two cotangents. -/
theorem kappa_eq :
    pull C (Z.map (basis kappa)) = ξ ⊗ₜ[K] u + u ⊗ₜ[K] ξ := by
  rw [kappa, Z.map_kappaGenerator G.ops.first U P s 1 (G.ops.corolla.kappaGenerator 1)
    G.ops.first_psi G.ops.first_one, kappa_pull U P G.composition G.laws.baseChange G.dual,
    PNat.one_coe, one_kappa G.laws]

/-- Each component contributes its ordered elliptic loop. -/
theorem irr_eq :
    pull C (Z.map (basis irr)) = (24 : ℕ) • (ξ ⊗ₜ[K] u + u ⊗ₜ[K] ξ) := by
  rw [G.picard.irr_eq, map_sub, map_smul, map_smul, G.hodge, kappa_eq G,
    ← sub_smul, ← map_sub, show (28 : ℚ) - 4 = 24 by norm_num, map_ofNat]
  exact Nat.cast_smul_eq_nsmul K 24 _

/-- The ordered self-intersection is minus twice the sum of cotangents. -/
theorem sep_eq :
    pull C (Z.map (basis sep)) = -((2 : ℕ) • (ξ ⊗ₜ[K] u + u ⊗ₜ[K] ξ)) := by
  rw [G.picard.sep_eq, map_sub, map_smul, map_smul, G.hodge, kappa_eq G,
    ← sub_smul, ← map_sub, show (2 : ℚ) - 4 = -2 by norm_num, map_neg, map_ofNat, neg_smul]
  exact congrArg Neg.neg (Nat.cast_smul_eq_nsmul K 2 _)

/-- Realization by the forgotten auxiliary marking gives zero for the first column. -/
theorem column_two_eq : pull C (Z.map (basis (columns 0))) = 0 := by
  rw [column_two, Z.map_kappaGenerator G.ops.first U P s 2 (G.ops.corolla.kappaGenerator 2)
    G.ops.first_psi G.ops.first_one]
  exact kappa_two_pull U P G.composition G.laws.baseChange G.dual

/-- The second column is the product of logarithmic kappas, realized using
the resolved square of the two forgetful operations. -/
theorem column_square_eq :
    pull C (Z.map (basis (columns 1))) = (2 : ℕ) • (ξ ⊗ₜ[K] ξ) := by
  have hc := Z.map_two_kappa_corolla G.ops.first G.ops.second U F N P G.laws.psiForget
    G.laws.square G.laws.tail G.laws.sectionLaw s 1 1 G.ops.corolla G.ops.second_kappa
    G.ops.first_psi G.ops.second_psi G.ops.first_one G.ops.second_one
  rw [← Finsupp.single_add] at hc
  change Z.map (basis (oneVertex 2 _ s (Finsupp.single 1 2) 0)) =
    P.kappa U 2 _ s 1 * P.kappa U 2 _ s 1 at hc
  rw [column_square, hc, ← pow_two]
  exact kappa_square_pull U P G.composition G.laws.baseChange G.dual (one_kappa G.laws)

/-- Class-valued restriction of every held codimension-two column, prior
to graph automorphism division or the two elliptic integrals. -/
theorem column_eq (hz : Relations Z) (i : Fin 8) :
    pull C (Z.map (basis (columns i))) = algebraMap ℚ K (separatingMass i) • (ξ ⊗ₜ[K] ξ) := by
  rw [GiventalGenusTwoBoundary.column_eq Z hz i, map_add, map_smul, map_smul,
    column_two_eq G, column_square_eq G, smul_zero, zero_add,
    GiventalGenusTwoBoundary.separatingMass_eq, map_mul, map_ofNat, mul_comm, mul_smul,
    two_smul, two_smul, smul_add]

end AxiomaticGW.GKM.GiventalGenusTwoSeparating
