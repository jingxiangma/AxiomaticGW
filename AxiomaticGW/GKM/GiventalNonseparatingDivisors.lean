/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.CohFT.GluingForgetful
public import AxiomaticGW.Tautological.RationalTailPullback
public import AxiomaticGW.Tautological.NonseparatingRealization
public import AxiomaticGW.GKM.GiventalNodeFactorization
public import AxiomaticGW.Tautological.FourPointDivisors

/-! # Divisor restrictions on an ordered nonseparating normalization

Universal-curve base change propagates the self-restriction of the raw
irreducible boundary when adding a marking. In genus one it vanishes in
every arity by reduction to the three-pointed rational normalization.
The section formula for a cotangent class gives transverse pullback for
a two-mark rational tail, including arbitrary insertions on its main
component. Both calculations take place before integration. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNonseparatingDivisors

open PsiBoundaryExpansion
variable {R : Type*} [CommRing R] [Algebra ℚ R] {C : StableCurveCohomology R}
    {I : StableCurveIntegration C} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {g : ℕ} {S : Type} [Fintype S]

/-- Pull back after adding a marking, then place it first in the normalization's
label order, followed by the two ordered branches and the original markings. -/
def markedPull (C : StableCurveCohomology R) (h : StableArity (g + 1) S) :
    C.H (g + 1) (Option S) →ₐ[R] C.H g (Option (Option (Option S))) :=
  (C.rename g _ _ (StableArity.double_option_iff.mpr h.option)
    (StableArity.double_option_iff.mpr h).option (forgetNonseparatingEquiv S)).toAlgHom.comp
      (C.nonseparating g (Option S) h.option)

/-- Restricting an old class before or after adjoining the new marking agrees. -/
theorem markedPull_forget (h : StableArity (g + 1) S) (x : C.H (g + 1) S) :
    markedPull C h (C.forget (g + 1) S h x) =
      C.forget g _ (StableArity.double_option_iff.mpr h) (C.nonseparating g S h x) :=
  DFunLike.congr_fun (C.forget_nonseparating g S h).symm x

/-- The raw self-restriction commutes with adding an old marking. The ordering of
the two gluing branches is preserved on both sides. -/
theorem markedPull_irreducible (B : GluingForgetfulCompatibility F N)
    (h : StableArity (g + 1) S) :
    markedPull C h (N.push g (Option S) h.option 1) =
      C.forget g _ (StableArity.double_option_iff.mpr h)
        (C.nonseparating g S h (N.push g S h 1)) := by
  have hb := B.nonseparating g S h 1
  simp only [map_one] at hb
  rw [← hb, markedPull_forget]

private theorem relabel_irreducible {T : Type} [Fintype T] (h : StableArity (g + 1) S)
    (k : StableArity (g + 1) T) (e : S ≃ T) :
    C.nonseparating g T k (N.push g T k 1) =
      C.rename g _ _ (StableArity.double_option_iff.mpr h) (StableArity.double_option_iff.mpr k)
        e.optionCongr.optionCongr (C.nonseparating g S h (N.push g S h 1)) := by
  have hb := DFunLike.congr_fun (N.push_rename g S T h k e) 1
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_one] at hb
  rw [hb]
  exact DFunLike.congr_fun (C.nonseparating_natural g S T h k e) _

/-- On the normalization of the irreducible divisor of any pointed genus-one
moduli space, the pullback of that same raw divisor is zero. This is the total
class, including the intersections with the other local branches of the divisor. -/
theorem elliptic_irreducible (B : GluingForgetfulCompatibility F N) (h : StableArity 1 S) :
    C.nonseparating 0 S h (N.push 0 S h 1) = 0 := by
  classical
  generalize hc : Fintype.card S = n
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    have hpos : 0 < Fintype.card S := by
      unfold StableArity at h
      omega
    by_cases small : n = 1
    · apply C.eq_zero_of_dimension_lt 0 _ (StableArity.double_option_iff.mpr h) 1
      · exact C.nonseparating_degree 0 S h 1 _ (N.push_degree 0 S h 0 1 SetLike.GradedOne.one_mem)
      · norm_num [StableArity.dimension, Fintype.card_option, hc, small]
    · obtain ⟨s⟩ := Fintype.card_pos_iff.mp hpos
      let T := {t : S // t ≠ s}
      let e : Option T ≃ S := Equiv.optionSubtypeNe s
      have ht : Fintype.card T + 1 = n := by
        simpa only [Fintype.card_option, hc] using Fintype.card_congr e
      have k : StableArity 1 T := by unfold StableArity; omega
      have hz := ih (Fintype.card T) (by omega) k rfl
      have hf := markedPull_irreducible B k
      rw [hz, map_zero] at hf
      have hh : C.nonseparating 0 (Option T) k.option (N.push 0 _ k.option 1) = 0 := by
        apply (C.rename 0 _ _ (StableArity.double_option_iff.mpr k.option)
          (StableArity.double_option_iff.mpr k).option (forgetNonseparatingEquiv T)).injective
        exact hf.trans (map_zero _).symm
      rw [relabel_irreducible k.option h e, hh, map_zero]

/-- Decorations pulled back from the target multiply the same self-restriction.
In genus one it therefore vanishes with any such decoration. -/
theorem elliptic_irreducible_with_insertion (B : GluingForgetfulCompatibility F N)
    (h : StableArity 1 S) (a : C.H 1 S) :
    C.nonseparating 0 S h (N.push 0 S h (C.nonseparating 0 S h a)) = 0 := by
  have eq := N.projection_formula 0 S h a 1
  simp only [mul_one] at eq
  rw [eq, map_mul, elliptic_irreducible B, mul_zero]

/-- Realization of the graph action's elliptic loop contributes zero on the
ordered normalization, independently of its finite-Novikov coefficient. -/
theorem elliptic_loop_stratum (B : GluingForgetfulCompatibility F N) (h : StableArity 1 S)
    (A : StrataRealization C 0 (Option (Option S))) (Z : StrataRealization C 1 S)
    (hA : A.map (StrataModule.basis
      (TautologicalStratum.fundamental 0 _ (StableArity.double_option_iff.mpr h))) = 1)
    (hZ : A.NonseparatingCompatible Z N h) :
    C.nonseparating 0 S h (Z.map (StrataModule.basis
      (GiventalNodeFactorization.loop (StableArity.double_option_iff.mpr h)).stratum)) = 0 := by
  change C.nonseparating 0 S h (Z.map (StrataModule.basis
    (TautologicalStratum.fundamental 0 _ (StableArity.double_option_iff.mpr h)).nonseparating)) = 0
  rw [hZ, hA, elliptic_irreducible B]

variable [DecidableEq S] (P : PsiClasses C) (K : PsiForgetFormula P) (hK : TailCompatible K F N)
include hK

/-- A collision of two old labels pulls back to precisely their collision on the
normalization. Neither of the ordered branches lies on this rational tail. -/
theorem markedPull_tail_one (h : StableArity (g + 1) S) (s : S) :
    markedPull C h (tailPush F h s 1) =
      tailPush F (StableArity.double_option_iff.mpr h) (some (some s)) 1 := by
  let k := StableArity.double_option_iff.mpr h
  have ht := forget_psi_eq F N P K hK h s
  have hs := forget_psi_eq F N P K hK k (some (some s))
  have hpsi : markedPull C h (P.psi (g + 1) _ h.option (some s)) =
      P.psi g _ k.option (some (some (some s))) := by
    change C.rename g _ _ _ _ _ (C.nonseparating g _ h.option _) = _
    rw [P.nonseparating_psi, P.rename_psi]
    rfl
  have eq := congrArg (markedPull C h) ht
  rw [markedPull_forget, P.nonseparating_psi, map_sub, hpsi] at eq
  exact sub_right_inj.mp (eq.symm.trans hs)

/-- Transverse pullback of the actual rational-tail pushforward, with arbitrary
main-component decoration. Its multiplicity is one in the raw ordered convention. -/
theorem markedPull_tail (H : TailForgetCompatible C) (h : StableArity (g + 1) S)
    (s : S) (a : C.H (g + 1) S) :
    markedPull C h (tailPush F h s a) =
      tailPush F (StableArity.double_option_iff.mpr h) (some (some s))
        (C.nonseparating g S h a) := by
  have ht := forget_mul_tailPush F H h s a 1
  have hs := forget_mul_tailPush F H (StableArity.double_option_iff.mpr h)
    (some (some s)) (C.nonseparating g S h a) 1
  simp only [mul_one] at ht hs
  rw [← ht, map_mul, markedPull_forget, markedPull_tail_one P K hK, hs]

/-- On the normalization of the two-marked elliptic curve, the collision of both
old markings is the cotangent class at either old mark chosen as the retained one. -/
theorem elliptic_tail_psi (h : StableArity 1 S) (s : S) (hc : Fintype.card S = 1) :
    C.nonseparating 0 (Option S) h.option (tailPush F h s 1) =
      P.psi 0 _ (StableArity.double_option_iff.mpr h.option) (some (some (some s))) := by
  let k := StableArity.double_option_iff.mpr h
  have hz : P.psi 0 _ k (some (some s)) = 0 :=
    C.eq_zero_of_dimension_lt 0 _ k 1 _ (P.psi_degree ..)
      (by norm_num [StableArity.dimension, Fintype.card_option, hc])
  have hs := forget_psi_eq F N P K hK k (some (some s))
  rw [hz, map_zero] at hs
  apply (C.rename 0 _ _ (StableArity.double_option_iff.mpr h.option) k.option
    (forgetNonseparatingEquiv S)).injective
  change markedPull C h (tailPush F h s 1) = _
  rw [markedPull_tail_one P K hK, P.rename_psi]
  exact (sub_eq_zero.mp hs.symm).symm

open scoped TensorProduct

/-- In the canonical elliptic/rational presentation with both old marks on the
rational vertex, the raw bridge restricts to the common four-point divisor. The
four labels may be ordered in any prescribed way. -/
theorem elliptic_bridge {U : ForgetfulPushforward C I} (Q : ForgetfulSquareCompatibility U F)
    (H : TailForgetCompatible C) (h : StableArity 1 (Fin 2))
    (l : StableArity 1 (Option (Fin 0))) (b : Option (Option (Fin 2)) ≃ Fin 4) :
    C.rename 0 _ (Fin 4) (StableArity.double_option_iff.mpr h) WDVV.stableArity b
      (C.nonseparating 0 (Fin 2) h (C.rename 1 _ (Fin 2)
        (StableArity.separating l StableArity.zero_option_fin_two) h finSumFinEquiv
        (F.push 1 0 (Fin 0) (Fin 2) l StableArity.zero_option_fin_two (1 ⊗ₜ[R] 1)))) =
      P.kappa U 0 (Fin 4) WDVV.stableArity 1 := by
  let h₁ : StableArity 1 (Fin 1) := by norm_num [StableArity]
  let s := (0 : Fin 1)
  let M := {j : Fin 1 // j ≠ s}
  let left : M ≃ Fin 0 := Fintype.equivFinOfCardEq (by decide +kernel)
  let right : Bool ≃ Fin 2 := Fintype.equivFinOfCardEq (by decide +kernel)
  let split := left.sumCongr right
  let tail := tailLabels s
  let e := tail.symm.trans (split.trans finSumFinEquiv)
  have he : tail.trans e = split.trans finSumFinEquiv := by
    ext j
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
  let z := F.push 1 0 M Bool (tailMainStable h₁ s) tailStable (1 ⊗ₜ[R] 1)
  have hp := F.push_rename 1 0 M Bool (Fin 0) (Fin 2) (tailMainStable h₁ s) tailStable
    l StableArity.zero_option_fin_two left right (1 ⊗ₜ[R] 1)
  simp only [TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply, map_one] at hp
  have ht : C.rename 1 _ (Fin 2) h₁.option h e (tailPush F h₁ s 1) =
      C.rename 1 _ _ (l.separating StableArity.zero_option_fin_two) h finSumFinEquiv
        (F.push 1 0 _ _ l StableArity.zero_option_fin_two
        (1 ⊗ₜ[R] 1)) := by
    simp only [tailPush_one F N, tailExpression, GluingExpression.classValue, map_one]
    change C.rename 1 _ _ _ _ e (C.rename 1 _ _ _ _ tail z) = _
    rw [← AlgEquiv.trans_apply, ← C.rename_trans, he, C.rename_trans, AlgEquiv.trans_apply]
    exact congrArg (C.rename 1 _ _ (l.separating StableArity.zero_option_fin_two)
      h finSumFinEquiv) hp.symm
  rw [← ht]
  have hn := DFunLike.congr_fun (C.nonseparating_natural 0 _ _ h₁.option h e)
    (tailPush F h₁ s 1)
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at hn
  rw [hn, elliptic_tail_psi P K hK h₁ s (by decide), P.rename_psi, P.rename_psi]
  exact (FourPointDivisors.kappa_eq_psi Q N P K hK H _).symm

/-- Restriction of the actual relabelled bridge stratum in the two-marked
elliptic graph sum. Only the two vertex normalizations and the elementary
separating and relabelling laws are needed to identify its raw realization. -/
theorem elliptic_bridge_stratum {U : ForgetfulPushforward C I}
    (Q : ForgetfulSquareCompatibility U F) (H : TailForgetCompatible C)
    (h : StableArity 1 (Fin 2)) (l : StableArity 1 (Option (Fin 0)))
    (b : Option (Option (Fin 2)) ≃ Fin 4)
    (A : StrataRealization C 1 (Option (Fin 0))) (D : StrataRealization C 0 (Option (Fin 2)))
    (Zsum : StrataRealization C 1 (Fin 0 ⊕ Fin 2)) (Z : StrataRealization C 1 (Fin 2))
    (hA : A.map (StrataModule.basis (TautologicalStratum.fundamental 1 _ l)) = 1)
    (hD : D.map (StrataModule.basis (TautologicalStratum.fundamental 0 _
      StableArity.zero_option_fin_two)) = 1)
    (hsep : A.SeparatingCompatible D Zsum F l StableArity.zero_option_fin_two)
    (hlabel : Zsum.RelabelCompatible Z (l.separating StableArity.zero_option_fin_two) h
      finSumFinEquiv) :
    C.rename 0 _ (Fin 4) (StableArity.double_option_iff.mpr h) WDVV.stableArity b
      (C.nonseparating 0 (Fin 2) h (Z.map (StrataModule.basis
        ((GiventalNodeFactorization.bridge l StableArity.zero_option_fin_two).stratum.relabel
          finSumFinEquiv)))) = P.kappa U 0 (Fin 4) WDVV.stableArity 1 := by
  rw [hlabel]
  change C.rename 0 _ _ _ _ b (C.nonseparating 0 _ h (C.rename 1 _ _ _ h finSumFinEquiv
    (Zsum.map (StrataModule.basis ((TautologicalStratum.fundamental 1 _ l).separating
      (TautologicalStratum.fundamental 0 _ StableArity.zero_option_fin_two)))))) = _
  rw [hsep, hA, hD]
  exact elliptic_bridge P K hK Q H h l b

end AxiomaticGW.GKM.GiventalNonseparatingDivisors

