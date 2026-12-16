/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedDegree
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedExpansion

/-! # Grading the elliptic components of the exceptional double

Every node costs one codimension. Separate the two elliptic factors before
their tensor product, retaining the ordering with the marked component on
the left. In a chain with a surviving rational component the first push
costs a further codimension.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedNodeLayers

open EquivariantCoefficients (Coefficient)
open HirzebruchTwoMarkedDegree (part part_eq)
open LoopSeparatingGysin (markedStable unmarkedStable LoopLabels separatingPush
  separatingTransport loopPush)
open PsiBoundaryExpansion (tailPush tailMainStable tailStable)
open scoped TensorProduct

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (S : SeparatingPushforward C I) (N : NonseparatingPushforward C I)
    {A : Type} [Fintype A]

/-- Homogeneous component on the elliptic normalization, before pushing. -/
def piece (n : ℕ) : C.H 1 A →ₗ[Coefficient] C.H 1 A :=
  GradedAlgebra.proj (C.H 1 A).degree n

theorem piece_eq (n : ℕ) {k : ℕ} {x : C.H 1 A} (hx : x ∈ (C.H 1 A).degree k) :
    piece n x = if k = n then x else 0 := by
  split
  · next h => subst k; exact DirectSum.decompose_of_mem_same _ hx
  · next h => exact DirectSum.decompose_of_mem_ne _ hx h

theorem product (a b : C.H 1 A) (n : ℕ) :
    piece n (a * b) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, piece ij.1 a * piece ij.2 b := by
  simp only [piece, GradedAlgebra.proj_apply, DirectSum.decompose_mul,
    DirectSum.coe_mul_apply_eq_sum_antidiagonal]

/-- The two input gradings sum to the output grading less one. -/
theorem split_node (a : C.H 1 (Option (Fin 1))) (b : C.H 1 (Option (Fin 0))) (n : ℕ) :
    part (n+1) (separatingPush S (a ⊗ₜ[Coefficient] b)) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        separatingPush S (piece ij.1 a ⊗ₜ[Coefficient] piece ij.2 b) := by
  induction a using DirectSum.Decomposition.inductionOn (C.H 1 (Option (Fin 1))).degree with
  | zero => simp only [map_zero, TensorProduct.zero_tmul, Finset.sum_const_zero]
  | add a c ha hc =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, ha, hc]
  | @homogeneous k a =>
    induction b using DirectSum.Decomposition.inductionOn (C.H 1 (Option (Fin 0))).degree with
    | zero => simp only [map_zero, TensorProduct.tmul_zero, Finset.sum_const_zero]
    | add b c hb hc =>
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hb, hc]
    | @homogeneous j b =>
      have h : separatingPush S (a.val ⊗ₜ[Coefficient] b.val) ∈
          (C.H 2 (Fin 1)).degree (k + j + 1) := by
        simp only [separatingPush, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
          separatingTransport]
        apply C.rename_degree
        exact S.push_degree 1 1 _ _ markedStable unmarkedStable _ _
          (tmul_mem_tensorDegree _ _ a.property b.property)
      rw [part_eq (n+1) h]
      have vanish (ij : ℕ × ℕ) (hne : ij ≠ (k, j)) :
          separatingPush S (piece ij.1 a.val ⊗ₜ[Coefficient] piece ij.2 b.val) = 0 := by
        by_cases ha : k = ij.1
        · have hb : j ≠ ij.2 := fun hb ↦ hne (Prod.ext ha.symm hb.symm)
          rw [piece_eq _ b.property, if_neg hb, TensorProduct.tmul_zero, map_zero]
        rw [piece_eq _ a.property, if_neg ha, TensorProduct.zero_tmul, map_zero]
      by_cases hk : k + j = n
      · rw [if_pos (by omega), Finset.sum_eq_single_of_mem (k,j)
          (Finset.HasAntidiagonal.mem_antidiagonal.mpr hk) (fun ij _ hne ↦ vanish ij hne),
          piece_eq _ a.property, piece_eq _ b.property, if_pos rfl, if_pos rfl]
      rw [if_neg (by omega)]
      exact (Finset.sum_eq_zero (fun ij hij ↦ vanish ij (by
        rintro rfl
        exact hk (Finset.HasAntidiagonal.mem_antidiagonal.mp hij)))).symm

theorem loop_node (a : C.H 1 LoopLabels) (n : ℕ) :
    part (n+1) (loopPush N a) = loopPush N (piece n a) := by
  induction a using DirectSum.Decomposition.inductionOn (C.H 1 LoopLabels).degree with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | @homogeneous k a =>
    have h : loopPush N a.val ∈ (C.H 2 (Fin 1)).degree (k + 1) :=
      N.push_degree 1 _ (GenusTwoLocalizationClass.stable 1) _ _ a.property
    rw [part_eq (n+1) h, piece_eq n a.property]
    split_ifs <;> first | rfl | exact (map_zero _).symm | omega

/-- The trivalent rational component carries the marking. It is attached
before the final nonseparating or separating push. -/
theorem tail_node [DecidableEq A] (s : StableArity 1 A) (l : A) (a : C.H 1 A) (n : ℕ) :
    piece n (tailPush S s l a) =
      if n = 0 then 0 else tailPush S s l (piece (n-1) a) := by
  induction a using DirectSum.Decomposition.inductionOn (C.H 1 A).degree with
  | zero => simp only [map_zero, ite_self]
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, map_add, map_add]
    split <;> simp only [add_zero]
  | @homogeneous k a =>
    have h : tailPush S s l a.val ∈ (C.H 1 (Option A)).degree (k + 1) := by
      simp only [tailPush, LinearMap.comp_apply, LinearMap.flip_apply,
        AlgEquiv.toLinearMap_apply, TensorProduct.mk_apply]
      apply C.rename_degree
      apply S.push_degree 1 0 _ _ (tailMainStable s l) tailStable
      exact tmul_mem_tensorDegree _ _ (i := k) (j := 0)
        (C.rename_degree _ _ _ _ _ _ _ _ a.property) SetLike.GradedOne.one_mem
    rw [piece_eq n h, piece_eq (n-1) a.property]
    split_ifs <;> first | rfl | exact (map_zero _).symm | omega

end AxiomaticGW.GKM.HirzebruchTwoMarkedNodeLayers
