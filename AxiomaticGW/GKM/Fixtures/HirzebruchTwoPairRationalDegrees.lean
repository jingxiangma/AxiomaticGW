/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairMiddleSeries

/-! # Degrees of the rational middle and ordered cycle terms

In slot eight the two factors must separately have top degree. In the two
cycle slots the integration is rational and the factor 24 only changes
the unit in which the integral is expressed. The graph symmetry is external.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients PsiBoundaryExpansion
open EllipticPairStabilization (stable)
open EllipticPairVolumes (Geometry ellipticBoundary integral moment)
open GiventalEllipticTwoFrame (handleStable labels)
open StableArity (zero_option_fin_two)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    (L : Geometry U F N P)

local notation "cut" => StableArity.double_option_iff.mpr stable

include L

private theorem split_volume : I.integrate 0 _ cut (splitPoint F) = 1 := by
  have v : I.integrate 0 _ zero_option_fin_two 1 = 1 := by
    let e : Option (Fin 2) ≃ Option Bool := Fintype.equivOfCardEq (by decide)
    rw [← I.integrate_rename 0 _ _ zero_option_fin_two tailStable e, map_one, L.vol]
  rw [splitPoint, I.integrate_rename, WDVV.boundaryClass, I.integrate_rename,
    F.integrate_push 0 0, I.tensorIntegral_tmul, v, one_mul]

/-- Slot 19 has an ordered loop on the point of the four-point curve
with one original marking on each trivalent component. -/
theorem split_degree :
    I.integrate 1 _ stable (N.push 0 _ stable (splitPoint F)) * 24 = 24 := by
  rw [N.integrate_push 0, split_volume L, one_mul]

private theorem four_degree (a b : ℕ) :
    I.integrate 0 _ cut (P.psi 0 _ cut none ^ a * P.psi 0 _ cut (some none) ^ b) =
      if a + b = 1 then 1 else 0 := by
  by_cases ht : a + b = 1
  · have h (i : Option (Option (Fin 2))) : I.integrate 0 _ cut (P.psi 0 _ cut i) = 1 := by
      have hψ : P.psi 0 _ cut i = splitPoint F := by
        rw [splitPoint, ← FourPointDivisors.kappa_eq_boundary L.Q N P L.K L.hK L.T 1,
          FourPointDivisors.kappa_eq_psi L.Q N P L.K L.hK L.T (labels.symm i),
          P.rename_psi, labels.apply_symm_apply]
      rw [hψ, split_volume L]
    rw [if_pos ht]
    rcases (by omega : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [pow_one, pow_zero, one_mul, mul_one, h]
  rw [if_neg ht]
  apply I.integrate_of_degree_ne 0 _ cut _ _ (SetLike.mul_mem_graded
    (SetLike.pow_mem_graded a (P.psi_degree 0 _ cut none))
    (SetLike.pow_mem_graded b (P.psi_degree 0 _ cut (some none))))
  simpa only [smul_eq_mul, mul_one, show StableArity.dimension 0 (Option (Option (Fin 2))) = 1
    by decide] using ht

/-- Slot 18 has both original markings on one rational vertex. -/
theorem cycle_degree (a b : ℕ) :
    I.integrate 1 _ stable (N.push 0 _ stable
      (P.psi 0 _ cut none ^ a * P.psi 0 _ cut (some none) ^ b)) * 24 =
      if a + b = 1 then 24 else 0 := by
  rw [N.integrate_push 0, four_degree L, ite_mul, one_mul, zero_mul]

/-- Slot 8 contributes the product of the two independent vertex degrees. -/
theorem middle_degree (h k a b : ℕ) (hh : h ≤ 1) :
    I.integrate 1 _ stable (middleTerm U F N P (h, [k]) [a, b]) * 24 =
      if h + k = 1 ∧ a + b = 1 then 1 else 0 := by
  have he := integral U F N P L handleStable (fun _ ↦ k) h (by decide)
  simp only [PsiClasses.monomial, Fintype.prod_option, Fin.prod_univ_zero, mul_one,
    moment, Fintype.sum_option, Fin.sum_univ_zero, add_zero, Fintype.card_option,
    Fintype.card_fin, hh, true_and, Nat.zero_add, show 1 ≠ (3 : ℕ) by decide, false_and,
    ↓reduceIte, Nat.add_comm k h] at he
  rw [middleTerm, I.integrate_rename, F.integrate_push 1 0, I.tensorIntegral_tmul,
    U.integrate_push, four_degree L, show [k][0]! = k by rfl, show [a, b][0]! = a by rfl,
    show [a, b][1]! = b by rfl, mul_comm _ (P.psi _ _ _ _ ^ k), he]
  split_ifs <;> first | omega | norm_num

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked
