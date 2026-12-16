/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticTwoGeometricSewing
public import AxiomaticGW.GKM.EllipticPairStabilization
public import AxiomaticGW.GKM.StableBridgeLocalization

/-! # The rational four-point terms of the double exceptional cover

The two smoothing poles at the rational center of the chain also occur
at the four-valent vertex of the cycle. Forgetting a branch or gluing the
ordered loop acts on the same class. For the cycle with separated markings
the two trivalent vertices instead give a single labelled WDVV point.
The graph symmetry and covering factors remain external.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients PsiBoundaryExpansion
open EllipticPairStabilization (stable)
open EllipticPairVolumes (Geometry ellipticBoundary moment)
open StableBridgeLocalization (flag psi_pow_zero)
open StableArity (zero_option_fin_two)
open GiventalEllipticTwoFrame (labels)
open scoped TensorProduct

local notation "cut" => StableArity.double_option_iff.mpr stable
local notation "four" => WDVV.stableArity

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}

/-- The two smoothing denominators with identical tangent weight. -/
def fourFlags (P : PsiClasses C) (z : Coefficientˣ) : C.H 0 (Option (Option (Fin 2))) :=
  flag P cut none z * flag P cut (some none) z

/-- A pair of three-point components, with a marking and a loop branch on each. -/
def splitPoint (F : SeparatingPushforward C I) : C.H 0 (Option (Option (Fin 2))) :=
  C.rename 0 _ _ four cut labels (WDVV.boundaryClass F 1)

/-- Verify the ordered branches and the old marking on each side of the node. -/
theorem split_labels :
    let e := (WDVV.labels 1).trans labels
    e (.inl 0) = none ∧ e (.inl 1) = some (some 0) ∧
      e (.inr 0) = some none ∧ e (.inr 1) = some (some 1) := by decide +kernel

variable {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (L : Geometry G.forget G.sep G.irr G.psi)

private theorem psi_split (i : Option (Option (Fin 2))) :
    G.psi.psi 0 _ cut i = splitPoint G.sep := by
  rw [splitPoint, ← FourPointDivisors.kappa_eq_boundary G.square G.irr G.psi G.psiForget
    G.tail G.sectionLaw 1, FourPointDivisors.kappa_eq_psi G.square G.irr G.psi G.psiForget
    G.tail G.sectionLaw (labels.symm i), G.psi.rename_psi, labels.apply_symm_apply]

/-- The two poles have just a constant and a point term on the rational curve. -/
theorem fourFlags_eq (z : Coefficientˣ) :
    fourFlags G.psi z = (1 / (z : Coefficient) ^ 2) • (1 : C.H 0 (Option (Option (Fin 2)))) +
      (2 / (z : Coefficient) ^ 3) • splitPoint G.sep := by
  have hsq : splitPoint G.sep * splitPoint G.sep = 0 := by
    rw [← psi_split G none, ← pow_two]
    exact psi_pow_zero G.psi cut none 2 (by decide)
  simp only [fourFlags, flag, show StableArity.dimension 0 (Option (Option (Fin 2))) = 1 by decide,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, psi_split,
    Units.val_inv_eq_inv_val, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hsq, one_mul,
    mul_one, smul_zero, add_zero, smul_add, smul_smul]
  rw [add_assoc, ← add_smul]
  apply congrArg₂ (· + ·) <;> congr 1 <;> ring

include L in
private theorem rational :
    G.integration.integrate 0 _ zero_option_fin_two 1 = 1 := by
  let e : Option (Fin 2) ≃ Option Bool := Fintype.equivOfCardEq (by decide)
  rw [← G.integration.integrate_rename 0 _ _ zero_option_fin_two tailStable e, map_one, L.vol]

include L in
private theorem integral_splitPoint :
    G.integration.integrate 0 _ cut (splitPoint G.sep) = 1 := by
  rw [splitPoint, G.integration.integrate_rename, WDVV.boundaryClass,
    G.integration.integrate_rename, G.sep.integrate_push 0 0,
    G.integration.tensorIntegral_tmul, rational G L, one_mul]

include L in
/-- The raw rational integral before inserting the weight of the other components. -/
theorem integral_fourFlags (z : Coefficientˣ) :
    G.integration.integrate 0 _ cut (fourFlags G.psi z) = 2 / (z : Coefficient) ^ 3 := by
  have h₁ : G.integration.integrate 0 _ cut 1 = 0 :=
    G.integration.integrate_of_degree_ne 0 _ cut 0 1 SetLike.GradedOne.one_mem (by decide)
  rw [fourFlags_eq, map_add, map_smul, map_smul, h₁, integral_splitPoint G L, smul_zero,
    zero_add, smul_eq_mul, mul_one]

local notation "three" => zero_option_fin_two
local notation "κ" => G.psi.kappa G.forget 0 _ three 0

/-- Forgetting the added fourth marking shows that the restriction of κ₀−1
to two trivalent components is κ₀ on the first one. -/
private theorem restrict_kappa :
    C.separating 0 0 (Fin 2) (Fin 2) three three
        (G.psi.kappa G.forget 0 _ ((three).separating three) 0 - 1) =
      κ ⊗ₜ[Coefficient] (1 : C.H 0 (Option (Fin 2))) := by
  let i := (none : Option (Fin 2))
  let s := tailMainStable three i
  have h := congrArg (tailRestriction C three i)
    (G.square.forget_kappa G.irr G.psi G.psiForget G.tail G.sectionLaw 0 _ three 0)
  rw [G.sectionLaw, G.psi.kappa_rename, pow_zero, map_sub, map_one,
    ← G.psi.kappa_rename G.forget 0 _ _ (s.separating tailStable) (three).option
      (tailLabels i) 0] at h
  simp only [tailRestriction, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    AlgEquiv.symm_apply_apply] at h
  let e : {j : Option (Fin 2) // j ≠ i} ≃ Fin 2 := Fintype.equivOfCardEq (by decide +kernel)
  let f : Bool ≃ Fin 2 := Fintype.equivOfCardEq (by decide)
  have hn := DFunLike.congr_fun (C.separating_natural 0 0 _ _ _ _ s tailStable three three e f)
    (G.psi.kappa G.forget 0 _ (s.separating tailStable) 0 - 1)
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at hn
  rw [map_sub (C.separating ..), map_one (C.separating ..), ← h,
    Algebra.TensorProduct.map_tmul, AlgEquiv.toAlgHom_apply, G.psi.kappa_rename,
    map_one, map_sub, G.psi.kappa_rename, map_one] at hn
  exact hn.symm

include L in
private theorem kappa_trivalent : κ = 1 := by
  have hv : G.integration.integrate 0 _ three κ = 1 := by
    rw [PsiClasses.kappa, pow_one, G.forget.integrate_push, psi_split G, integral_splitPoint G L]
  have hs := DFunLike.congr_fun (C.separating_swap 0 0 _ _ three three)
    (G.psi.kappa G.forget 0 _ ((three).separating three) 0 - 1)
  change Algebra.TensorProduct.comm Coefficient _ _
    (C.separating 0 0 _ _ three three _) =
    C.separating 0 0 _ _ three three (C.rename 0 _ _ _ _ (Equiv.sumComm _ _)
      (G.psi.kappa G.forget 0 _ ((three).separating three) 0 - 1)) at hs
  rw [restrict_kappa G, Algebra.TensorProduct.comm_tmul, map_sub, G.psi.kappa_rename,
    map_one, restrict_kappa G] at hs
  have h := congrArg (TensorProduct.lid Coefficient (C.H 0 (Option (Fin 2))) ∘
    TensorProduct.map (G.integration.integrate 0 _ three) LinearMap.id) hs
  simpa only [Function.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    TensorProduct.lid_tmul, rational G L, hv, one_smul] using h

include L in
/-- Forgetting the distal flag leaves the rational three-point component in slot 8. -/
theorem forget_fourFlags (z : Coefficientˣ) :
    G.forget.push 0 _ three (fourFlags G.psi z) =
      (2 / (z : Coefficient) ^ 3) • (1 : C.H 0 (Option (Fin 2))) := by
  have hk := kappa_trivalent G L
  rw [PsiClasses.kappa, pow_one, psi_split] at hk
  rw [fourFlags_eq, map_add, map_smul, map_smul, hk, G.forget.push_eq_zero_of_degree_zero
    0 _ three 1 SetLike.GradedOne.one_mem, smul_zero, zero_add]

variable (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2,
    G.integration.integrate 1 _ stable z = 0 → z = 0)

include L detect in
/-- The separated markings give the raw ordered two-node point in slot 19. -/
theorem push_splitPoint :
    G.irr.push 0 (Fin 2) stable (splitPoint G.sep) =
      (24 : Coefficient) • (G.psi.psi 1 _ stable 0 ^ 2) := by
  have h := EllipticPairVolumes.integral G.forget G.sep G.irr G.psi L stable
    (Pi.single 0 2) 0 (by decide)
  rw [G.psi.monomial_single, pow_zero, mul_one, show moment
    (Pi.single 0 2 : Fin 2 → ℕ) 0 = 1 by decide, Nat.cast_one] at h
  apply sub_eq_zero.mp
  apply detect
  · apply Submodule.sub_mem
    · rw [← psi_split G none]
      exact G.irr.push_degree 0 _ stable 1 _ (G.psi.psi_degree 0 _ cut none)
    · apply Submodule.smul_mem
      rw [pow_two]
      exact SetLike.mul_mem_graded (G.psi.psi_degree 1 _ stable 0) (G.psi.psi_degree 1 _ stable 0)
  rw [map_sub, G.irr.integrate_push 0, integral_splitPoint G L, map_smul, smul_eq_mul, h]
  norm_num

include L detect in
/-- With both markings on one vertex the ordered cycle in slot 18 has
both a divisor and a point contribution. -/
theorem push_fourFlags (z : Coefficientˣ) :
    G.irr.push 0 (Fin 2) stable (fourFlags G.psi z) =
      (24 / (z : Coefficient) ^ 2) • ellipticBoundary G.irr stable +
      (48 / (z : Coefficient) ^ 3) • (G.psi.psi 1 _ stable 0 ^ 2) := by
  rw [fourFlags_eq, map_add, map_smul, map_smul, push_splitPoint G L detect,
    ellipticBoundary, smul_smul, smul_smul]
  apply congrArg₂ (· + ·) <;> congr 1 <;> ring

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked
