/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairRaw
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairCycle

/-! # Smoothing series for an elliptic end or a rational four-point component

The local lists retain ordered flag exponents. Terms beyond the vertex
dimension vanish in cohomology before any pushforward or integration.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairStabilization (stable)
open EllipticPairVolumes (ellipticBoundary boundary_degree)
open StableBridgeLocalization (flag)

local notation "cut" => StableArity.double_option_iff.mpr stable

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (N : NonseparatingPushforward C I) (P : PsiClasses C)

private theorem single_list (m : ℕ) :
    localPowers 1 1 m =
      ((List.range (m + 1 + 1)).map fun k ↦ (0, [k])) ++
      ((List.range (m + 1)).map fun k ↦ (1, [k])) := by
  simp only [localPowers, Nat.one_ne_zero, if_false, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Nat.sub_zero, Nat.add_sub_cancel,
    profiles, List.map_cons, List.map_nil, ← List.map_eq_flatMap,
    List.map_map, Function.comp_def]

/-- The marked elliptic end contributes its Hodge factor and one smoothing pole. -/
theorem single_series {S : Type} [Fintype S] (s : StableArity 1 S) (i : S)
    (m : ℕ) (hd : StableArity.dimension 1 S = m + 1) (H : Coefficient) (z : Coefficientˣ) :
    ((localPowers 1 1 m).map fun a ↦ ((-H) ^ a.1 / (z : Coefficient) ^ (a.2.sum + 1)) •
      (ellipticBoundary N s ^ a.1 * P.psi 1 _ s i ^ a.2[0]!)).sum =
      (1 - H • ellipticBoundary N s) * flag P s i z := by
  have hz : ellipticBoundary N s * P.psi 1 _ s i ^ (m + 1) = 0 := by
    apply C.eq_zero_of_dimension_lt 1 _ s _ _ (SetLike.mul_mem_graded (boundary_degree N s)
      (SetLike.pow_mem_graded (m + 1) (P.psi_degree 1 _ s i)))
    simp only [smul_eq_mul, mul_one, hd]
    omega
  simp only [single_list, List.map_append, List.map_map, Function.comp_def, List.sum_append,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, List.sum_cons,
    List.sum_nil, add_zero, pow_zero, pow_one, one_mul, flag, hd,
    Units.val_inv_eq_inv_val, inv_pow, div_eq_mul_inv, sub_mul,
    show ∀ k : ℕ, [k][0]! = k from fun _ ↦ rfl]
  rw [sub_eq_add_neg]
  congr 1
  rw [Finset.sum_range_succ _ (m + 1)]
  simp only [mul_add, smul_mul_assoc, mul_smul_comm, hz, smul_zero, add_zero,
    Finset.mul_sum, smul_smul, neg_mul, neg_smul, Finset.sum_neg_distrib, mul_comm H]

/-- The rational center retains the constant and both ordered single-branch terms. -/
theorem four_series (z : Coefficientˣ) :
    ((localPowers 0 2 2).map fun a ↦ (1 / (z : Coefficient) ^ (a.2.sum + 2)) •
      (P.psi 0 _ cut none ^ a.2[0]! * P.psi 0 _ cut (some none) ^ a.2[1]!)).sum =
      fourFlags P z := by
  have hz : P.psi 0 _ cut none * P.psi 0 _ cut (some none) = 0 :=
    C.eq_zero_of_dimension_lt 0 _ cut _ _
      (SetLike.mul_mem_graded (P.psi_degree 0 _ cut none)
        (P.psi_degree 0 _ cut (some none))) (by decide)
  rw [show localPowers 0 2 2 = [(0, [0, 0]), (0, [0, 1]), (0, [1, 0])] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, fourFlags,
    flag, show StableArity.dimension 0 (Option (Option (Fin 2))) = 1 by decide,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Units.val_inv_eq_inv_val, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hz, one_mul,
    mul_one, smul_zero, smul_add, smul_smul,
    show ∀ a b : ℕ, [a, b][0]! = a from fun _ _ ↦ rfl,
    show ∀ a b : ℕ, [a, b][1]! = b from fun _ _ ↦ rfl]
  rw [add_assoc]
  apply congrArg₂ (· + ·)
  · congr 1
    ring
  · rw [add_comm]
    apply congrArg₂ (· + ·) <;> congr 1 <;> ring

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked
