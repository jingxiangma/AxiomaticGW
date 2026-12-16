/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedNodeQuadratic

/-! # The two elliptic Hodge divisors in the separating quadratic columns

To compare with the Bernoulli graph action, expand twelve times the Hodge
line into the logarithmic κ class, cotangents, half the ordered loop, and
the rational tail whenever both markings are present. These expressions
follow from the one-point elliptic κ identity under forgetting or relabelling.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedNodeQuadraticHodge

open EquivariantCoefficients (Coefficient)
open EllipticPairVolumes (ellipticBoundary Geometry)
open GenusOnePsi (stableArity)
open LoopSeparatingGysin (markedStable unmarkedStable separatingPush)
open PsiBoundaryExpansion (tailPush forget_psi_eq)
open HirzebruchTwoMarkedNodeQuadratic
open HodgeBoundarySquareRows (columns)
open StrataModule (basis)
open scoped TensorProduct

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {S : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}

local notation "ψ" => P.psi 1 _ markedStable

/-- Forget the attaching mark. The section where the two markings coincide
corrects the pullback of the retained cotangent. -/
theorem marked_kappa (G : Geometry U S N P) :
    P.kappa U 1 _ markedStable 1 = ψ (some 0) - tailPush S stableArity 0 1 + ψ none := by
  have h := G.Q.forget_kappa N P G.K G.hK G.T 1 _ stableArity 1
  rw [G.laws.kappa, forget_psi_eq S N P G.K G.hK, pow_one] at h
  exact sub_eq_iff_eq_add.mp h.symm

theorem unmarked_kappa (G : Geometry U S N P) :
    P.kappa U 1 _ unmarkedStable 1 = P.psi 1 _ unmarkedStable none := by
  have h := P.kappa_rename U 1 _ _ stableArity unmarkedStable (finSuccEquiv 0) 1
  rw [G.laws.kappa, P.rename_psi] at h
  exact h.symm

/-- The marked component has one rational split. -/
theorem marked (G : Geometry U S N P) :
    (12 : Coefficient) • ellipticBoundary N markedStable =
      P.kappa U 1 _ markedStable 1 - ψ (some 0) - ψ none +
      (1/2 : Coefficient) • N.push 0 _ markedStable 1 + tailPush S stableArity 0 1 := by
  rw [marked_kappa G, ellipticBoundary, smul_smul,
    show (12 : Coefficient) * (1 / 24) = 1/2 by norm_num]
  abel

/-- Only the node label is present on the other component. -/
theorem unmarked (G : Geometry U S N P) :
    (12 : Coefficient) • ellipticBoundary N unmarkedStable =
      P.kappa U 1 _ unmarkedStable 1 - P.psi 1 _ unmarkedStable none +
      (1/2 : Coefficient) • N.push 0 _ unmarkedStable 1 := by
  rw [unmarked_kappa G, sub_self, zero_add, ellipticBoundary, smul_smul,
    show (12 : Coefficient) * (1 / 24) = 1/2 by norm_num]

variable {A : ∀ g T, [Fintype T] → StrataRealization C g T}
    (L : GiventalKappaRealization.Laws A U S N P) (G : Geometry U S N P)

attribute [local instance] strataRealizationModule
local notation "col" j:max => StrataRealization.map (A 2 (Fin 1)) (basis (columns j))

include L G

/-- The Hodge factor on the marked side with the trivalent rational center retained. -/
theorem left :
    separatingPush S (ellipticBoundary N markedStable ⊗ₜ[Coefficient] 1) =
      (1/12 : Coefficient) • (col 4 - col 5 - col 6 + (1/2 : Coefficient) • col 15 + col 7) := by
  have h := congrArg (fun x ↦ separatingPush S (x ⊗ₜ[Coefficient] 1)) (marked G)
  simp only [TensorProduct.add_tmul, TensorProduct.sub_tmul, ← TensorProduct.smul_tmul',
    map_smul, map_add, map_sub, sep_left_kappa L, sep_old L, sep_left_psi L,
    sep_left_loop L, sep_tail L] at h
  rw [← h, smul_smul, show (1 / 12 : Coefficient) * 12 = 1 by norm_num, one_smul]

/-- The Hodge factor on the side carrying just the attaching mark. -/
theorem right :
    separatingPush S (1 ⊗ₜ[Coefficient] ellipticBoundary N unmarkedStable) =
      (1/12 : Coefficient) • (col 8 - col 9 + (1/2 : Coefficient) • col 14) := by
  have h := congrArg (fun x ↦ separatingPush S (1 ⊗ₜ[Coefficient] x)) (unmarked G)
  simp only [TensorProduct.tmul_add, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
    map_smul, map_add, map_sub, sep_right_kappa L, sep_right_psi L, sep_right_loop L] at h
  rw [← h, smul_smul, show (1 / 12 : Coefficient) * 12 = 1 by norm_num, one_smul]

end AxiomaticGW.GKM.HirzebruchTwoMarkedNodeQuadraticHodge
