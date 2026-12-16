/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedDegree
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedExpansion

/-! # The divisor terms of the elliptic boundary at twice the exceptional class

After the last gluing, only degree zero on the normalization contributes to
a divisor. Slots 11 and 14 retain a trivalent rational component and therefore
have two nodes. The two elliptic centers in slots 8 and 9 contribute the
constant term of the auxiliary flag series with the outgoing character at
the opposite end of the wall.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedBoundaryLinear

open EquivariantCoefficients (Coefficient)
open HirzebruchTwoWindow (wallWeight)
open HirzebruchTwoMarkedBoundary (glue stabilized)
open HirzebruchTwoMarkedDegree (part part_eq)
open HirzebruchTwoMarkedExpansion (boundary boundary_eq twist)
open HirzebruchTwoMarkedFlags (pole)
open HirzebruchTwoMarkedEllipticFlags (series series_marked series_unmarked)
open LoopSeparatingGysin (markedStable unmarkedStable LoopLabels separatingPush
  separatingTransport loopPush)
open PsiBoundaryExpansion (tailPush tailMainStable tailStable)
open scoped TensorProduct

local notation "X" => SurfaceTarget.hirzebruchOne

/-- Multipliers of the raw one-node pushes, before graph and deck factors. -/
def coefficient (r : Bool) : Fin 8 → Coefficient :=
  let w := (wallWeight r : Coefficient)
  ![1, -2 / w, -3 / w, 1, 0, 1, 1, 0]

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (P : PsiClasses C) (S : SeparatingPushforward C I) (N : NonseparatingPushforward C I)
    {A : Type} [Fintype A]

-- Keep the degree-zero component in the original elliptic cohomology algebra.
private def constant : C.H 1 A →ₐ[Coefficient] C.H 1 A where
  __ := GradedRing.projZeroRingHom (C.H 1 A).degree
  commutes' r := congrArg Subtype.val ((EvenGradedAlgebra.projZeroAlgHom (C.H 1 A)).commutes r)

private theorem constant_eq {k : ℕ} {z : C.H 1 A} (hz : z ∈ (C.H 1 A).degree k) :
    constant z = if k = 0 then z else 0 := by
  split
  · next h => subst k; exact DirectSum.decompose_of_mem_same _ hz
  · next h => exact DirectSum.decompose_of_mem_ne _ hz h

private theorem split_part (a : C.H 1 (Option (Fin 1))) (b : C.H 1 (Option (Fin 0))) :
    part (C := C) 1 (separatingPush S (a ⊗ₜ[Coefficient] b)) =
      separatingPush S (constant a ⊗ₜ[Coefficient] constant b) := by
  induction a using DirectSum.Decomposition.inductionOn (C.H 1 (Option (Fin 1))).degree with
  | zero => rw [map_zero, TensorProduct.zero_tmul, TensorProduct.zero_tmul, map_zero, map_zero]
  | add a c ha hc =>
    rw [TensorProduct.add_tmul, map_add, map_add, ha, hc, map_add, TensorProduct.add_tmul, map_add]
  | @homogeneous k a =>
    induction b using DirectSum.Decomposition.inductionOn (C.H 1 (Option (Fin 0))).degree with
    | zero => rw [map_zero, TensorProduct.tmul_zero, TensorProduct.tmul_zero, map_zero, map_zero]
    | add b c hb hc =>
      rw [TensorProduct.tmul_add, map_add, map_add, hb, hc, map_add,
        TensorProduct.tmul_add, map_add]
    | @homogeneous j b =>
      have h : separatingPush S (a.val ⊗ₜ[Coefficient] b.val) ∈
          (C.H 2 (Fin 1)).degree (k + j + 1) := by
        simp only [separatingPush, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
          separatingTransport]
        apply C.rename_degree
        exact S.push_degree 1 1 _ _ markedStable unmarkedStable _ _
          (tmul_mem_tensorDegree _ _ a.property b.property)
      rw [part_eq (C := C) 1 h, constant_eq a.property, constant_eq b.property]
      by_cases hk : k = 0
      · rw [if_pos hk]
        by_cases hj : j = 0
        · rw [if_pos hj, if_pos (by omega)]
        rw [if_neg hj, if_neg (by omega), TensorProduct.tmul_zero, map_zero]
      rw [if_neg hk, if_neg (by omega), TensorProduct.zero_tmul, map_zero]

private theorem loop_part (a : C.H 1 LoopLabels) :
    part (C := C) 1 (loopPush N a) = loopPush N (constant a) := by
  induction a using DirectSum.Decomposition.inductionOn (C.H 1 LoopLabels).degree with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | @homogeneous k a =>
    have h : loopPush N a.val ∈ (C.H 2 (Fin 1)).degree (k + 1) :=
      N.push_degree 1 _ (GenusTwoLocalizationClass.stable 1) _ _ a.property
    rw [part_eq (C := C) 1 h, constant_eq a.property]
    by_cases hk : k = 0
    · rw [if_pos hk, if_pos (by omega)]
    rw [if_neg hk, if_neg (by omega), map_zero]

private theorem constant_tail [DecidableEq A] (s : StableArity 1 A) (l : A) (x : C.H 1 A) :
    constant (tailPush S s l x) = 0 := by
  induction x using DirectSum.Decomposition.inductionOn (C.H 1 A).degree with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | @homogeneous k x =>
    have h : tailPush S s l x ∈ (C.H 1 (Option A)).degree (k + 1) := by
      simp only [tailPush, LinearMap.comp_apply, LinearMap.flip_apply,
        AlgEquiv.toLinearMap_apply, TensorProduct.mk_apply]
      apply C.rename_degree
      apply S.push_degree 1 0 _ _ (tailMainStable s l) tailStable
      exact tmul_mem_tensorDegree _ _ (i := k) (j := 0)
        (C.rename_degree _ _ _ _ _ _ _ _ x.property) SetLike.GradedOne.one_mem
    rw [constant_eq h, if_neg (Nat.succ_ne_zero k)]

private theorem constant_twist (i : Fin 4) (s : StableArity 1 A) :
    constant (twist N i s) = 1 := by
  rw [twist, map_sub, map_one, map_smul, constant_eq (EllipticPairVolumes.boundary_degree N s),
    if_neg (by decide), smul_zero, sub_zero]

private theorem constant_psi (s : StableArity 1 A) (l : A) :
    constant (P.psi 1 _ s l) = 0 := by
  rw [constant_eq (P.psi_degree 1 _ s l), if_neg (by decide)]

private theorem constant_pole (s : StableArity 1 A) (l : A) (w : Coefficientˣ) :
    constant (pole P s l w) = 1 := by
  rw [pole, map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · rw [pow_zero, pow_zero, one_smul, map_one]
  · intro k _ hk
    rw [map_smul, map_pow, constant_psi, zero_pow hk, smul_zero]

variable {P S N} {U : ForgetfulPushforward C I} (L : EllipticPairVolumes.Geometry U S N P)

include L in
private theorem constant_unmarked (w : Coefficientˣ) :
    constant (series U P unmarkedStable (-w)) = (-2 / (w : Coefficient)) •
      (1 : C.H 1 (Option (Fin 0))) := by
  rw [series_unmarked L, map_add, map_smul, map_one, map_smul, constant_psi, smul_zero,
    add_zero, Units.val_neg, inv_neg, mul_neg, div_eq_mul_inv, neg_mul]

include L in
private theorem constant_marked (w : Coefficientˣ) :
    constant (series U P markedStable (-w)) = (-3 / (w : Coefficient)) •
      (1 : C.H 1 (Option (Fin 1))) := by
  have h₁ := constant_eq (P.kappa_degree U 1 _ markedStable 1)
  have h₂ := constant_eq (P.kappa_degree U 1 _ markedStable 2)
  simp only [series_marked L, map_add, map_smul, map_one, map_mul, map_pow, constant_psi,
    h₁, h₂, if_neg (by decide : 1 ≠ (0 : ℕ)), if_neg (by decide : 2 ≠ (0 : ℕ)),
    zero_pow (by decide : 2 ≠ 0), mul_zero, smul_zero, add_zero, Units.val_neg,
    inv_neg, mul_neg, div_eq_mul_inv, neg_mul]

include L in
/-- Only the one-node gluings survive in the divisor projection.
The two elliptic centers see the negative wall character. -/
theorem boundary_linear (r : Bool) (i : Fin 8) :
    part (C := C) 1 (boundary P U S N r i) =
      coefficient r i • (if i.val < 6 then separatingPush S (1 ⊗ₜ[Coefficient] 1)
        else loopPush N 1) := by
  fin_cases i <;>
    simp +decide only [boundary, glue, coefficient, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val,
      ↓reduceIte, split_part, loop_part, constant_tail, map_mul, constant_twist, constant_pole,
      constant_unmarked L, constant_marked L, mul_one, one_mul, TensorProduct.zero_tmul,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_zero, map_smul, one_smul, zero_smul]

variable {F : CurveClassCohFT Coefficient (Fin 4 → Coefficient) (X).Curve (X).effective C}
    (G : PrimitiveCubicRealization.Geometry X F P I)
    (hd : ∀ i, HirzebruchTwoMarkedElliptic.Disjoint F i)

include hd in
/-- The divisor component of every stabilized elliptic split and cycle,
before multiplying by the moving graph coefficient and insertion. -/
theorem linear (r : Bool) (i : Fin 8) :
    part (C := C) 1 (stabilized G.elliptic.forget P G.elliptic.sep G.elliptic.irr F r i) =
      coefficient r i • (if i.val < 6 then separatingPush G.elliptic.sep (1 ⊗ₜ[Coefficient] 1)
        else loopPush G.elliptic.irr 1) := by
  rw [boundary_eq G hd, boundary_linear G.elliptic.curves]

end AxiomaticGW.GKM.HirzebruchTwoMarkedBoundaryLinear
