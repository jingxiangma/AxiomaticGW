/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfacePacketEllipticDivisors
public import AxiomaticGW.PointTarget.GenusZeroMultinomial
public import AxiomaticGW.Tautological.ForgottenCotangentProducts

/-! # Labelled cotangent tests for the elliptic handle

The rational normalization computes each cut divisor by genus-zero multinomials.
A forgotten marking of power two represents κ₁. On a transverse tail the two handle
flags retain their powers on the main component and the separating node adds a zero
power on each side. The two component dimensions select terms independently.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticDivisorShapes
open GiventalRationalTailRestriction PsiBoundaryExpansion PointTarget
open scoped TensorProduct

/-- The genus-zero factorial ratio in the submitted labelling, including the
stability and degree tests used by the point-target formula. -/
def labelledPsiValue {S : Type} [Fintype S] (d : S → ℕ) : ℚ :=
  if 3 ≤ Fintype.card S ∧ (∑ i, d i) = Fintype.card S - 3 then
    ((Fintype.card S - 3).factorial : ℚ) / ∏ i, ((d i).factorial : ℚ)
  else 0

variable {R : Type*} [CommRing R] [Algebra ℚ R] {C : StableCurveCohomology R}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C) (K : PsiForgetFormula P)
    (Q : ForgetfulSquareCompatibility U F) (hK : TailCompatible K F N) (H : TailForgetCompatible C)
    (G₀ : GenusZeroPsiFormula P I) {S : Type} [Fintype S]

include G₀ in
/-- The genus-zero ψ certificate evaluates a monomial on any finite label type. -/
theorem integrate_labelledPsi (h : StableArity 0 S) (d : S → ℕ) :
    I.integrate 0 S h (P.monomial 0 S h d) = algebraMap ℚ R (labelledPsiValue d) := by
  let e := Fintype.equivFin S
  have hf := (StableArity.equiv e).mp h
  rw [← intersectionNumber_of_stable P I 0 S h, ← intersectionNumber_relabel P I 0 S _ h hf e,
    G₀.formula _ hf, genusZeroPsiValue, labelledPsiValue, e.symm.sum_comp d, ← Nat.cast_prod]
  exact congrArg (algebraMap ℚ R) (by rw [e.symm.prod_comp (fun i ↦ (d i).factorial)])

variable [DecidableEq S]

/-- Numerical action of a cut elliptic divisor against the indicated cotangent powers. -/
def EllipticDivisor.psiPairing (a : EllipticDivisor S) (d : Option (Option S) → ℕ) : ℚ :=
  match a with
  | .kappa => labelledPsiValue (fun s : Option (Option (Option S)) ↦ s.elim 2 d)
  | .psi s => labelledPsiValue (Pi.single (some (some s)) 1 + d)
  | .loop => 0
  | @EllipticDivisor.tail _ _ _ _ _ _ _ e =>
    labelledPsiValue (PsiClasses.separatingLeftPowers (d ∘ cutLabels e)) *
      labelledPsiValue (PsiClasses.separatingRightPowers (d ∘ cutLabels e))

include Q hK H G₀ in
/-- Testing the handle class with a labelled ψ monomial evaluates it to a rational
constant in the coefficient algebra. No restriction on the test's total degree is needed. -/
theorem EllipticDivisor.integrate_onHandle_monomial (a : EllipticDivisor S) (s : StableArity 1 S)
    (d : Option (Option S) → ℕ) :
    I.integrate 0 _ (StableArity.double_option_iff.mpr s)
      (a.onHandle U F P s * P.monomial 0 _ (StableArity.double_option_iff.mpr s) d) =
        algebraMap ℚ R (a.psiPairing d) := by
  classical
  let h := StableArity.double_option_iff.mpr s
  cases a with
  | kappa =>
    have hp := ForgottenCotangentProducts.push_eq U F N P K Q hK H 0 _ h d [1]
    simp only [ForgottenCotangentProducts.push, ForgottenCotangentProducts.polynomial,
      ForgottenCotangentProducts.value, ForgottenCotangentProducts.terms,
      ForgottenCotangentProducts.merge, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil,
      add_zero, mul_one] at hp
    change I.integrate 0 _ h (P.kappa U 0 _ h 1 * P.monomial 0 _ h d) = _
    rw [mul_comm, ← hp, U.integrate_push]
    exact integrate_labelledPsi P G₀ _ _
  | psi i =>
    change I.integrate 0 _ h (P.psi 0 _ h (some (some i)) * P.monomial 0 _ h d) = _
    rw [← pow_one (P.psi _ _ _ _), ← P.monomial_single, ← P.monomial_add]
    exact integrate_labelledPsi P G₀ _ _
  | loop =>
    change I.integrate 0 _ h (0 * _) = algebraMap ℚ R 0
    rw [zero_mul, map_zero, map_zero]
  | @tail M T _ _ hm ht e =>
    let m := StableArity.double_option_iff.mpr hm
    let f := cutLabels e
    change I.integrate 0 _ h (divisor F m ht f * P.monomial 0 _ h d) = _
    rw [divisor, mul_comm, ← P.rename_monomial_comp 0 _ _ (m.separating ht) h f d,
      ← map_mul, I.integrate_rename, F.integrate_mul_push 0 0 _ _ m ht,
      P.separating_monomial,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one, I.tensorIntegral_tmul,
      integrate_labelledPsi P G₀, integrate_labelledPsi P G₀, ← map_mul]
    rfl

include Q hK H in
/-- The universal curve and the normalized three-point volume prove all multinomial
evaluations of the cut divisor in the given coefficient algebra. -/
theorem EllipticDivisor.integrate_onHandle_monomial_of_geometry
    (vol : I.integrate 0 (Option Bool) tailStable 1 = 1)
    (a : EllipticDivisor S) (s : StableArity 1 S) (d : Option (Option S) → ℕ) :
    I.integrate 0 _ (StableArity.double_option_iff.mpr s)
      (a.onHandle U F P s * P.monomial 0 _ (StableArity.double_option_iff.mpr s) d) =
        algebraMap ℚ R (a.psiPairing d) :=
  a.integrate_onHandle_monomial U F N P K Q hK H
    (genusZeroPsiFormula_of_geometry_over U F N P K hK H vol) s d

end AxiomaticGW.GKM.GiventalEllipticDivisorShapes
