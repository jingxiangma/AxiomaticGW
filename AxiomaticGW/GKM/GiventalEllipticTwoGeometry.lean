/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNonseparatingDivisors
public import AxiomaticGW.GKM.GiventalEllipticTwoFrame

/-! # Geometric values of the twice-marked elliptic divisors on their normalization

The normalization has four rational markings. A positive kappa class on any
elliptic boundary restricts to the same kappa class on the normalization: adding
a marking has the same cotangent correction on either side. The one-marked
case follows by dimension. On the four-point normalization kappa one, each old
cotangent line and the rational tail have the same class. The raw irreducible
boundary restricts to zero.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticTwoGeometry
open GiventalEllipticTwoFrame TautologicalStratum PsiBoundaryExpansion
open GiventalNonseparatingDivisors

universe u
variable {K : Type u} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C} {U : ForgetfulPushforward C I} {F : SeparatingPushforward C I}
    (N : NonseparatingPushforward C I) (P : PsiClasses C) (Q : ForgetfulSquareCompatibility U F)
    (Kψ : PsiForgetFormula P) (B : TailCompatible Kψ F N) (H : TailForgetCompatible C)

include Q N Kψ B H in
/-- All positive kappa classes restrict to the kappa classes of the ordered
genus-zero normalization, with no duality requirement on the coefficient ring. -/
theorem elliptic_kappa {S : Type} [Fintype S] (h : StableArity 1 S) (m : ℕ) (hm : 0 < m) :
    C.nonseparating 0 S h (P.kappa U 1 S h m) =
      P.kappa U 0 (Option (Option S)) (StableArity.double_option_iff.mpr h) m := by
  classical
  generalize hc : Fintype.card S = n
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    have hpos : 0 < Fintype.card S := by unfold StableArity at h; omega
    by_cases small : n = 1
    · have hd : StableArity.dimension 0 (Option (Option S)) < m := by
        simpa only [StableArity.dimension, Fintype.card_option, hc, small] using hm
      let hs := StableArity.double_option_iff.mpr h
      rw [C.eq_zero_of_dimension_lt 0 _ hs m _ (P.kappa_degree U 0 _ hs m) hd]
      exact C.eq_zero_of_dimension_lt 0 _ hs m _
        (C.nonseparating_degree 0 S h m _ (P.kappa_degree U 1 S h m)) hd
    · obtain ⟨s⟩ := Fintype.card_pos_iff.mp hpos
      let T := {t : S // t ≠ s}
      let e : Option T ≃ S := Equiv.optionSubtypeNe s
      have ht : Fintype.card T + 1 = n := by
        simpa only [Fintype.card_option, hc] using Fintype.card_congr e
      have k : StableArity 1 T := by unfold StableArity; omega
      let l := StableArity.double_option_iff.mpr k
      have old := ih (Fintype.card T) (by omega) k rfl
      have f := congrArg (markedPull C k) (Q.forget_kappa N P Kψ B H 1 T k m)
      rw [markedPull_forget, old, Q.forget_kappa N P Kψ B H 0 _ l m, map_sub, map_pow] at f
      have hp : markedPull C k (P.psi 1 (Option T) k.option none) =
          P.psi 0 _ l.option none := by
        change C.rename 0 _ _ _ _ _ (C.nonseparating 0 (Option T) k.option _) = _
        rw [P.nonseparating_psi, P.rename_psi]
        rfl
      rw [hp] at f
      have fk := sub_left_inj.mp f.symm
      have eq : C.nonseparating 0 (Option T) k.option (P.kappa U 1 _ k.option m) =
          P.kappa U 0 _ (StableArity.double_option_iff.mpr k.option) m := by
        apply (C.rename 0 _ _ (StableArity.double_option_iff.mpr k.option) l.option
          (forgetNonseparatingEquiv T)).injective
        rw [P.kappa_rename]
        exact fk
      have natural := DFunLike.congr_fun (C.nonseparating_natural 0 (Option T) S k.option h e)
        (P.kappa U 1 _ k.option m)
      simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, P.kappa_rename, eq] at natural
      exact natural

/-- The two node flags are labels zero and one on the four-point target. -/
def pull (C : StableCurveCohomology K) : C.H 1 (Fin 2) →ₐ[K] C.H 0 (Fin 4) :=
  (C.rename 0 _ (Fin 4) (StableArity.double_option_iff.mpr stable) WDVV.stableArity
    labels.symm).toAlgHom.comp (C.nonseparating 0 _ stable)

include N Q Kψ B H in
/-- Primitive realization, gluing and forgetful laws give all five labelled
divisor restrictions in the elliptic graph sum. -/
theorem divisors (G : GluingForgetfulCompatibility F N)
    (Z : StrataRealization C 1 (Fin 2)) (Znew : StrataRealization C 1 (Option (Fin 2)))
    (A : StrataRealization C 1 (Option (Fin 0))) (D : StrataRealization C 0 (Option (Fin 2)))
    (Zsum : StrataRealization C 1 (Fin 0 ⊕ Fin 2))
    (Y : StrataRealization C 0 (Option (Option (Fin 2))))
    (hz : Z.map (StrataModule.basis (fundamental 1 _ stable)) = 1)
    (hk : Z.KappaForgetfulCompatible Znew U stable 1)
    (hpp : Znew.LegPsiCompatible P stable.option)
    (hnew : Znew.map (StrataModule.basis (fundamental 1 _ stable.option)) = 1)
    (hp : Z.LegPsiCompatible P stable)
    (hA : A.map (StrataModule.basis (fundamental 1 _ handleStable)) = 1)
    (hD : D.map (StrataModule.basis (fundamental 0 _ StableArity.zero_option_fin_two)) = 1)
    (hsep : A.SeparatingCompatible D Zsum F handleStable StableArity.zero_option_fin_two)
    (hrel : Zsum.RelabelCompatible Z (handleStable.separating StableArity.zero_option_fin_two)
      stable finSumFinEquiv)
    (hY : Y.map (StrataModule.basis
      (fundamental 0 _ (StableArity.double_option_iff.mpr stable))) = 1)
    (hNS : Y.NonseparatingCompatible Z N stable) :
    let η := P.kappa U 0 (Fin 4) WDVV.stableArity 1
    pull C (Z.map (StrataModule.basis (kappaGenerator 1 _ stable 1))) = η ∧
      (∀ i, pull C (Z.map (StrataModule.basis (psi i))) = η) ∧
      pull C (Z.map (StrataModule.basis tail)) = η ∧
      pull C (Z.map (StrataModule.basis irreducible)) = 0 := by
  dsimp only
  refine ⟨?_, ?_, elliptic_bridge_stratum P Kψ B Q H stable handleStable labels.symm
    A D Zsum Z hA hD hsep hrel, ?_⟩
  · rw [Z.map_kappaGenerator Znew U P stable 1 hk hpp hnew]
    change C.rename 0 _ _ _ _ _ (C.nonseparating 0 _ stable (P.kappa U 1 _ _ 1)) = _
    rw [elliptic_kappa N P Q Kψ B H stable 1 (by decide), P.kappa_rename]
  · intro i
    have eq := Z.map_addLegPsi_single P stable hp (fundamental 1 _ stable) i 1
    rw [hz, one_mul, pow_one] at eq
    have he : Z.map (StrataModule.basis (psi i)) = P.psi 1 _ stable i := by
      simpa only [fundamental, addLegPsi_oneVertex, ← Pi.zero_def, zero_add] using eq
    rw [he]
    change C.rename 0 _ _ _ _ _ (C.nonseparating 0 _ stable _) = _
    rw [P.nonseparating_psi, P.rename_psi]
    exact (FourPointDivisors.kappa_eq_psi Q N P Kψ B H _).symm
  · change C.rename 0 _ _ _ _ _ (C.nonseparating 0 _ stable _) = 0
    rw [irreducible, elliptic_loop_stratum G stable Y Z hY hNS, map_zero]

end AxiomaticGW.GKM.GiventalEllipticTwoGeometry

