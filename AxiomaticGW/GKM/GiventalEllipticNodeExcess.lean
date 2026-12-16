/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticNodeCotangent
public import AxiomaticGW.GKM.GiventalEllipticDivisorPairing
public import AxiomaticGW.GKM.GiventalGraphNode

/-! # Cotangent pairings of the elliptic single-node excess expression

After cutting an elliptic loop with one internal cotangent, the shared flags
give the negative square of the sum of branch cotangents. On a transverse
split the original powered flag lies at the gluing point on either component.
The two terms therefore evaluate to distinct products of rational multinomials.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticNodeExcess

open GiventalEllipticSelfPullback GiventalEllipticDivisorShapes GiventalGraphNode PointTarget
open scoped TensorProduct

variable {R : Type*} [CommRing R] [Algebra ℚ R] {C : StableCurveCohomology R}
    {I : StableCurveIntegration C} (F : SeparatingPushforward C I) (P : PsiClasses C)
    {S V : Type} [Fintype S] [Fintype V]

/-- The two terms of a transverse divisor have a single cotangent at the
separating node on the left or right factor, with both exterior flags unpowered. -/
def splitTerm (q : Split V) : C.H 0 V :=
  let f := C.rename 0 _ V (q.hl.separating q.hr) ((StableArity.equiv q.labels).mp
    (q.hl.separating q.hr)) q.labels
  f (F.push 0 0 q.left q.right q.hl q.hr
    ((P.psi 0 _ q.hl none ⊗ₜ[R] 1) + (1 ⊗ₜ[R] P.psi 0 _ q.hr none)))

/-- The signed normal and transverse expression for a single powered internal flag. -/
def value (s : StableArity 1 S) (n : ℕ) (e : Old n ≃ S) : C.H 0 (Option (Option S)) :=
  let sn := StableArity.double_option_iff.mpr s
  (-(P.psi 0 _ sn none + P.psi 0 _ sn (some none)) ^ 2) + ∑ i, splitTerm F P (labelled n e i)

/-- Product of the two rational intersection numbers on a split whose first
and second separating node powers are `a` and `b`. -/
def splitPair (q : Split V) (d : V → ℕ) (a b : ℕ) : ℚ :=
  labelledPsiValue (Option.elim' a (fun j : q.left ↦ d (q.labels (.inl j)))) *
  labelledPsiValue (Option.elim' b (fun j : q.right ↦ d (q.labels (.inr j))))

/-- Increase the old test exactly at the two ordered exterior flags. -/
def addFlags (d : Option (Option S) → ℕ) (a b : ℕ) : Option (Option S) → ℕ :=
  nodeInputs (fun i ↦ d (some (some i))) (d none + a) (d (some none) + b)

/-- All multinomials contributing to the chosen exterior cotangent test. -/
def pairing (n : ℕ) (e : Old n ≃ S) (d : Option (Option S) → ℕ) : ℚ :=
  -(labelledPsiValue (addFlags d 2 0) + 2 * labelledPsiValue (addFlags d 1 1) +
    labelledPsiValue (addFlags d 0 2)) +
  ∑ i, (splitPair (labelled n e i) d 1 0 + splitPair (labelled n e i) d 0 1)

private theorem at_node {X : Type} [Fintype X] (h : StableArity 0 (Option X)) (d : X → ℕ) (a : ℕ) :
    P.monomial 0 _ h (Option.elim' 0 d) * P.psi 0 _ h none ^ a =
      P.monomial 0 _ h (Option.elim' a d) := by
  simp only [PsiClasses.monomial, Fintype.prod_option, Option.elim'_none, Option.elim'_some,
    pow_zero, one_mul, mul_comm]

private theorem at_flags (sn : StableArity 0 (Option (Option S)))
    (d : Option (Option S) → ℕ) (a b : ℕ) :
    P.psi 0 _ sn none ^ a * P.psi 0 _ sn (some none) ^ b * P.monomial 0 _ sn d =
      P.monomial 0 _ sn (addFlags d a b) := by
  simp only [PsiClasses.monomial, Fintype.prod_option, addFlags, nodeInputs, pow_add]
  ac_rfl

/-- Separating adjunction evaluates both possible original-node powers on
their own rational factors, independently of the chosen old-label numbering. -/
theorem integrate_splitTerm (G : GenusZeroPsiFormula P I) (q : Split V)
    (d : V → ℕ) (h : StableArity 0 V) :
    I.integrate 0 _ h (splitTerm F P q * P.monomial 0 _ h d) =
      algebraMap ℚ R (splitPair q d 1 0 + splitPair q d 0 1) := by
  rw [splitTerm, mul_comm, ← P.rename_monomial_comp 0 _ _ (q.hl.separating q.hr) h q.labels d,
    ← map_mul, I.integrate_rename, F.integrate_mul_push 0 0 _ _ q.hl q.hr,
    P.separating_monomial, mul_add]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_add, I.tensorIntegral_tmul,
    splitPair, map_mul]
  have lm : PsiClasses.separatingLeftPowers (d ∘ q.labels) =
      Option.elim' 0 (fun j : q.left ↦ d (q.labels (.inl j))) := by
    funext j
    cases j <;> rfl
  have rm : PsiClasses.separatingRightPowers (d ∘ q.labels) =
      Option.elim' 0 (fun j : q.right ↦ d (q.labels (.inr j))) := by
    funext j
    cases j <;> rfl
  rw [lm, rm]
  have left := at_node P q.hl (fun j ↦ d (q.labels (.inl j))) 1
  have right := at_node P q.hr (fun j ↦ d (q.labels (.inr j))) 1
  simp only [pow_one] at left right
  change I.integrate 0 _ q.hl (_ * _) * I.integrate 0 _ q.hr _ +
    I.integrate 0 _ q.hl _ * I.integrate 0 _ q.hr (_ * _) = _
  rw [left, right]
  simp only [integrate_labelledPsi P G]

/-- The explicit signed expression has this scalar on every exterior monomial.
Testing the equality with the geometric self-pullback is a separate comparison. -/
theorem integrate_value (G : GenusZeroPsiFormula P I) (s : StableArity 1 S)
    (n : ℕ) (e : Old n ≃ S) (d : Option (Option S) → ℕ) :
    let sn := StableArity.double_option_iff.mpr s
    I.integrate 0 _ sn (value F P s n e * P.monomial 0 _ sn d) =
      algebraMap ℚ R (pairing n e d) := by
  dsimp only
  rw [value, add_mul, Finset.sum_mul, neg_mul, map_add, map_neg, map_sum, pairing, map_add,
    map_neg, map_sum]
  congr 1
  · congr 1
    let sn := StableArity.double_option_iff.mpr s
    let z := P.monomial 0 _ sn d
    let t := P.psi 0 _ sn none
    let u := P.psi 0 _ sn (some none)
    have fix (a b : ℕ) : I.integrate 0 _ sn (t ^ a * u ^ b * z) =
        algebraMap ℚ R (labelledPsiValue (addFlags d a b)) := by
      rw [at_flags, integrate_labelledPsi P G]
    rw [map_add, map_add, map_mul (algebraMap ℚ R), map_ofNat, ← fix 2 0, ← fix 1 1, ← fix 0 2]
    simp only [pow_zero, pow_one, one_mul, mul_one]
    change I.integrate 0 _ sn ((t + u) ^ 2 * z) = _
    rw [show (t + u) ^ 2 * z = t ^ 2 * z + (t * u * z + t * u * z) + u ^ 2 * z by ring]
    simp only [map_add, two_mul]
  · exact Finset.sum_congr rfl fun i _ ↦ integrate_splitTerm F P G _ _ _

end AxiomaticGW.GKM.GiventalEllipticNodeExcess
