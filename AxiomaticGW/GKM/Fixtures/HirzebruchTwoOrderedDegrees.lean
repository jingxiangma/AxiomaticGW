/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFan

/-! # Integration of a list in its original exchange order

The weight is the source degree multiplied by 24. The integrand can
depend on the entire encoded record, including its coefficient.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open EquivariantCoefficients

/-- Every weight is attached to the same entry as the scalar coefficient.
The two lists in the numerical contraction have the same source. -/
theorem integrate_ordered {A B V : Type} [AddCommMonoid V] [Module Coefficient V]
    (I : V →ₗ[Coefficient] Coefficient) (orders : List A) (encode : A → B)
    (c : B → Coefficient) (push : B → V) (weight : A → ℕ)
    (hv : ∀ a ∈ orders, I (push (encode a)) * 24 = (weight a : Coefficient)) :
    I (((orders.map encode).map fun p ↦ c p • push p).sum) =
      (List.zipWith (fun p (n : ℕ) ↦ c p * (n : Coefficient)) (orders.map encode)
        (orders.map weight)).sum / 24 := by
  rw [eq_div_iff (by norm_num : (24 : Coefficient) ≠ 0), List.zipWith_map, List.zipWith_self]
  change (LinearMap.mulRight Coefficient 24) (I _) = _
  simp only [map_list_sum, List.map_map, Function.comp_def, LinearMap.mulRight_apply,
    map_smul, smul_eq_mul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  rw [mul_assoc, hv a ha]

end AxiomaticGW.GKM.HirzebruchTwoWindow
