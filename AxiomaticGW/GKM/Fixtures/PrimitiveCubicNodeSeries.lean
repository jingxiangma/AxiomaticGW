/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicNode
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicFlag
public import AxiomaticGW.GKM.StableBridgeLocalization
import Mathlib.Tactic.Module

/-! # The two smoothing factors of a marked elliptic split

The left flag has two available cotangent powers and the right flag has
one. The three divided differences retain all terms except the product
of the two top powers, which the separating pushforward sends to degree four.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicNodeSeries

open LoopSeparatingGysin
open PrimitiveCubicNode (node)
open scoped TensorProduct

variable {R : Type*} [Field R] [Algebra ℚ R]
    {C : StableCurveCohomology R} {I : StableCurveIntegration C}
    (P : PsiClasses C) (S : SeparatingPushforward C I)
    (x : C.H 1 (Option (Fin 1))) (y : C.H 1 (Option (Fin 0))) (w : R)

/-- Glue the two finite smoothing series at opposite tangent characters.
The old marking stays on the left component. -/
def series : C.H 2 (Fin 1) :=
  separatingPush S
    ((∑ k ∈ Finset.range 3, (w ^ (k + 1))⁻¹ • (P.psi 1 _ markedStable none ^ k * x)) ⊗ₜ[R]
      (∑ k ∈ Finset.range 2, ((-w) ^ (k + 1))⁻¹ • (P.psi 1 _ unmarkedStable none ^ k * y)))

/-- The two factors are exactly those of the ordered localization bridge,
transported to the single retained marking. -/
theorem bridge_eq (u : Rˣ) :
    separatingTransport C
      (StableBridgeLocalization.bridge P S markedStable unmarkedStable u x y) =
      series P S x y (u : R) := by
  simp only [StableBridgeLocalization.bridge, StableBridgeLocalization.flag,
    series, separatingPush, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    show StableArity.dimension 1 (Option (Fin 1)) + 1 = 3 by decide,
    show StableArity.dimension 1 (Option (Fin 0)) + 1 = 2 by decide,
    Finset.sum_mul, smul_mul_assoc, mul_comm x, mul_comm y, Units.val_inv_eq_inv_val,
    Units.val_neg, inv_pow]

/-- The sole extra term has two powers on the left and one on the right.
Its positive sign comes from the even power of the right character. -/
theorem remainder :
    series P S x y w - (∑ m : Fin 3, (-(w ^ (m.val + 2))⁻¹) • node P S x y m) =
      (w ^ 5)⁻¹ • separatingPush S
        ((P.psi 1 _ markedStable none ^ 2 * x) ⊗ₜ[R] (P.psi 1 _ unmarkedStable none ^ 1 * y)) := by
  have hz := StableBridgeLocalization.psi_pow_zero P unmarkedStable none 2 (by decide)
  simp only [series, Fin.sum_univ_three, node, Fin.val_zero, Fin.val_one, Fin.val_two,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceAdd,
    Nat.reduceSub, hz, zero_mul, TensorProduct.tmul_zero, map_zero, smul_zero, add_zero,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul_smul, map_add, map_smul,
    ← inv_pow, inv_neg]
  module

/-- For a nonzero localization weight the three node classes agree with
the smoothing series through codimension three. The two vertex insertions
may have arbitrary degrees. -/
theorem series_sub (_hw : w ≠ 0) :
    series P S x y w - (∑ m : Fin 3, (-(w ^ (m.val + 2))⁻¹) • node P S x y m) ∈
      (C.H 2 (Fin 1)).degree 4 := by
  rw [remainder]
  apply Submodule.smul_mem
  simp only [separatingPush, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, separatingTransport]
  apply C.rename_degree
  have hx := PrimitiveCubicFlag.top P markedStable none 2 (by decide) x
  have hy := PrimitiveCubicFlag.top P unmarkedStable none 1 (by decide) y
  apply S.push_degree 1 1 (Fin 1) (Fin 0) markedStable unmarkedStable 3
  exact tmul_mem_tensorDegree (C.H 1 (Option (Fin 1))) (C.H 1 (Option (Fin 0)))
    (i := 2) (j := 1) hx hy

end AxiomaticGW.GKM.PrimitiveCubicNodeSeries
