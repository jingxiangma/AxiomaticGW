/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairHodge
public import AxiomaticGW.GKM.GiventalRationalTailRestriction

/-! # Divisor identities for a two-marked elliptic cover

Forgetting either marking gives the same Hodge line on pullback. The
correction to the old cotangent is the separating divisor with both marks
on the rational tail. Its raw pushforward has multiplicity one.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairTailGeometry

open EquivariantCoefficients EllipticPairVolumes PsiBoundaryExpansion
open EllipticPairStabilization (stable rationalTail_eq)
open GiventalEllipticTwoFrame (handleStable)
open StableArity (zero_option_fin_two)
open GenusOnePsi (stableArity)
open GiventalRationalTailRestriction
open EllipticPairHodge (attach)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)
    (L : Geometry U F N P)

private theorem rename_collision (e : Option (Fin 1) ≃ Fin 2) :
    C.rename 1 _ _ stableArity.option stable e (tailPush F stableArity 0 1) =
      attach F P 0 0 1 := by
  rw [tailPush_divisor, rename_divisor]
  simp only [attach, rationalTail_eq, and_self, ↓reduceIte]
  change _ = divisor F handleStable zero_option_fin_two finSumFinEquiv
  -- On the tail `false` denotes the old label and `true` the new label.
  let r := (finTwoEquiv.symm.trans (finSuccEquiv' (1 : Fin 2))).trans e
  rw [← divisor_reindex F handleStable tailStable zero_option_fin_two r finSumFinEquiv]
  apply divisor_eq F
  intro b
  have id_right (i : Fin 2) : finSumFinEquiv (Sum.inr i : Fin 0 ⊕ Fin 2) = i := by
    fin_cases i <;> rfl
  change e (tailLabels (0 : Fin 1) (.inr b)) = finSumFinEquiv (Sum.inr (r b) : Fin 0 ⊕ Fin 2)
  rw [id_right]
  cases b <;> rfl

include L in
/-- Either cotangent is the Hodge line plus the separating tail divisor. -/
theorem psi (i : Fin 2) :
    P.psi 1 _ stable i = ellipticBoundary N stable + attach F P 0 0 1 := by
  let e := (finSuccEquiv 1).symm.trans (Equiv.swap 1 i)
  have hi : e (some 0) = i := Equiv.swap_apply_left 1 i
  have h := forget_psi_eq F N P L.K L.hK stableArity 0
  rw [L.hp, EllipticPairVolumes.forget F N L.G] at h
  have eq := congrArg (C.rename 1 _ _ stableArity.option stable e) h
  rw [EllipticPairVolumes.rename, map_sub, P.rename_psi, hi, rename_collision F P] at eq
  exact sub_eq_iff_eq_add.mp eq.symm

include L in
/-- The first kappa class is the pullback of the one-marked Hodge line
plus the cotangent at the newly added marking, here labelled zero. -/
theorem kappa :
    P.kappa U 1 _ stable 1 = ellipticBoundary N stable + P.psi 1 _ stable 0 := by
  have h := L.Q.forget_kappa N P L.K L.hK L.T 1 _ stableArity 1
  rw [L.laws.kappa, L.hp, EllipticPairVolumes.forget F N L.G, pow_one] at h
  have eq := congrArg (C.rename 1 _ _ stableArity.option stable (finSuccEquiv 1).symm) h
  rw [EllipticPairVolumes.rename, map_sub, P.kappa_rename, P.rename_psi,
    finSuccEquiv_symm_none] at eq
  exact sub_eq_iff_eq_add.mp eq.symm

end AxiomaticGW.GKM.EllipticPairTailGeometry
