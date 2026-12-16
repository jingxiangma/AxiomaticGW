/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticNodeCotangent
public import AxiomaticGW.GKM.GiventalGraphNode

/-! # Tests with independently powered handle flags

One chosen factor of a branch cotangent becomes a labelled separating divisor.
Every other node and old cotangent power stays in the component integral.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticSelfPullback

/-- With one anchor and `n` further old markings there is one divisor for
each nonempty subset of the further markings on the selected branch side. -/
theorem card_branchDivisors (n : ℕ) (b : Bool) :
    (branchDivisors n b).card + 1 = 2 ^ n := by
  classical
  let count (j : ℕ) := ∑ i : Index j, if collisionBranch j i = b then 1 else (0 : ℕ)
  have count_eq (j : ℕ) : (branchDivisors j b).card = count j := by
    rw [branchDivisors, Finset.card_filter]
  rw [count_eq]
  induction n with
  | zero => rfl
  | succ n ih =>
    have step : count (n + 1) = (count n + count n) + 1 := by
      change (∑ i : (Index n × Bool) ⊕ Bool,
        if collisionBranch (n + 1) i = b then 1 else (0 : ℕ)) = _
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [collisionBranch, Fintype.sum_bool, Finset.sum_add_distrib, count]
      cases b <;> rfl
    rw [step, pow_succ]
    omega

open GiventalGraphNode
variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {S : Type} [Fintype S]

/-- Split off one specified flag while keeping the other powers and all old labels. -/
theorem monomial_branch (ψ : PsiClasses C) (s : StableArity 1 S)
    (b : Bool) (p q : ℕ) (d : S → ℕ) :
    let sn := StableArity.double_option_iff.mpr s
    ψ.monomial 0 _ sn (nodeInputs d (if b then p + 1 else p) (if b then q else q + 1)) =
      ψ.psi 0 _ sn (if b then none else some none) *
        ψ.monomial 0 _ sn (nodeInputs d p q) := by
  cases b <;> simp only [PsiClasses.monomial, nodeInputs, Fintype.prod_option,
    Bool.false_eq_true, ↓reduceIte, pow_succ] <;> ac_rfl

end AxiomaticGW.GKM.GiventalEllipticSelfPullback
