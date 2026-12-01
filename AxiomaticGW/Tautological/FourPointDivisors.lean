/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Tautological.ForgetfulKappa
public import AxiomaticGW.Tautological.PsiBoundaryExpansion
public import AxiomaticGW.Tautological.WDVVRealization

/-! # Cotangent, kappa and boundary divisor classes on the four-point rational curve

The kappa pullback from the three-point space is zero by dimension. Its correction
is the new cotangent class, and the old cotangent formula gives a separating point
class. Relabelling the four markings identifies every marked cotangent class and
each of the three WDVV channels with kappa one, before taking degrees.
-/

@[expose] public section
namespace AxiomaticGW.FourPointDivisors
open PsiBoundaryExpansion TensorProduct
noncomputable section
universe u
variable {R : Type u} [CommRing R] [Algebra ℚ R]
  {C : StableCurveCohomology R} {I : StableCurveIntegration C}
  {F : ForgetfulPushforward C I} {S : SeparatingPushforward C I}
  (Q : ForgetfulSquareCompatibility F S) (N : NonseparatingPushforward C I)
  (P : PsiClasses C) (K : PsiForgetFormula P) (hK : TailCompatible K S N)
  (H : TailForgetCompatible C)

include Q N K hK H

/-- The new cotangent line is kappa one, for every choice of the forgotten label. -/
theorem kappa_eq_psi (i : Fin 4) :
    P.kappa F 0 (Fin 4) WDVV.stableArity 1 = P.psi 0 (Fin 4) WDVV.stableArity i := by
  have hsmall : P.kappa F 0 (Fin 3) StableArity.zero_fin_three 1 = 0 :=
    C.eq_zero_of_dimension_lt 0 (Fin 3) StableArity.zero_fin_three 1 _
      (P.kappa_degree F 0 (Fin 3) StableArity.zero_fin_three 1)
      (by rw [StableArity.dimension_zero_fin_three]; decide)
  have h := Q.forget_kappa N P K hK H 0 (Fin 3) StableArity.zero_fin_three 1
  rw [hsmall, map_zero, pow_one] at h
  let e := (finSuccEquiv 3).symm.trans (Equiv.swap 0 i)
  have he : e none = i := by simp only [e, Equiv.trans_apply, finSuccEquiv_symm_none,
    Equiv.swap_apply_left]
  have hr := congrArg (C.rename 0 _ (Fin 4) StableArity.zero_fin_three.option
    WDVV.stableArity e) (sub_eq_zero.mp h.symm)
  simpa only [P.kappa_rename, P.rename_psi, he] using hr

/-- Every labelled WDVV splitting has the same class as kappa one, using the
old-marking cotangent formula and the functoriality of raw separating gluing. -/
theorem kappa_eq_boundary (t : Fin 3) :
    P.kappa F 0 (Fin 4) WDVV.stableArity 1 = WDVV.boundaryClass S t := by
  let M := {j : Fin 3 // j ≠ 0}
  let sm := tailMainStable StableArity.zero_fin_three (0 : Fin 3)
  let left : M ≃ Fin 2 := Fintype.equivFinOfCardEq (by decide +kernel)
  let right : Bool ≃ Fin 2 := Fintype.equivFinOfCardEq (by decide +kernel)
  let split := left.sumCongr right
  let tail := tailLabels (0 : Fin 3)
  let e := tail.symm.trans (split.trans (WDVV.labels t))
  have es : tail.trans e = split.trans (WDVV.labels t) := by
    ext j
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
  let z := S.push 0 0 M Bool sm tailStable (1 ⊗ₜ[R] 1)
  have hp := S.push_rename 0 0 M Bool (Fin 2) (Fin 2) sm tailStable
    StableArity.zero_option_fin_two StableArity.zero_option_fin_two left right (1 ⊗ₜ[R] 1)
  simp only [TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply, map_one] at hp
  have ht := K.psi_eq_forget_add_boundary 0 (Fin 3) StableArity.zero_fin_three 0
  rw [psi_zero_three, map_zero, zero_add, hK] at ht
  simp only [tailExpression, GluingExpression.classValue, map_one] at ht
  change P.psi 0 _ StableArity.zero_fin_three.option (some 0) =
    C.rename 0 _ _ _ _ tail z at ht
  rw [kappa_eq_psi Q N P K hK H (e (some 0)),
    ← P.rename_psi 0 _ _ StableArity.zero_fin_three.option WDVV.stableArity e (some 0), ht]
  change C.rename 0 _ _ _ _ e (C.rename 0 _ _ _ _ tail z) = _
  rw [← AlgEquiv.trans_apply, ← C.rename_trans, es, C.rename_trans, AlgEquiv.trans_apply]
  exact congrArg (C.rename 0 _ _ _ WDVV.stableArity (WDVV.labels t)) hp.symm

/-- The boundary-class hypothesis of the marked WDVV certificate follows from the
primitive universal-curve and gluing laws in this realization. -/
theorem boundaryClassesEqual : WDVV.BoundaryClassesEqual S :=
  fun i ↦ (kappa_eq_boundary Q N P K hK H i).symm.trans (kappa_eq_boundary Q N P K hK H 0)

end
end AxiomaticGW.FourPointDivisors
