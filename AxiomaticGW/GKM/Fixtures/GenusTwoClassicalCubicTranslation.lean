/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalTranslation
public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubicFlags

/-! # The three unordered translation degrees at a stable vertex -/

@[expose] public section
namespace AxiomaticGW.GKM.GenusTwoClassicalCubic
open PsiBoundaryExpansion TensorProduct EquivariantCoefficients PowerSeries

section
variable {R : Type*} [CommRing R] [Algebra ℚ R]
    {C : StableCurveCohomology R} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C) (K : PsiForgetFormula P)
    (Q : ForgetfulSquareCompatibility U F) (hK : TailCompatible K F N)
    (H : TailForgetCompatible C)

include hK H in
/-- A retained cotangent power can be pulled out of a forgetful pushforward in the
presence of any positive new cotangent power. The section correction dies on its tail. -/
theorem push_retained (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S)
    (s : S) (a b : ℕ) (z : C.H g (Option S)) :
    U.push g S h (P.psi g (Option S) h.option (some s) ^ (a+1) *
      (P.psi g (Option S) h.option none ^ (b+1) * z)) =
    P.psi g S h s ^ (a+1) * U.push g S h (P.psi g (Option S) h.option none ^ (b+1) * z) := by
  classical
  rw [← U.projection_formula, forget_psi_pow_succ F N P K hK H, sub_mul]
  have hz := newPsi_mul_tailPush F P h s (P.psi g S h s ^ a)
  rw [show tailPush F h s (P.psi g S h s ^ a) * (P.psi g (Option S) h.option none ^ (b+1) * z) =
      (P.psi g (Option S) h.option none * tailPush F h s (P.psi g S h s ^ a)) *
        (P.psi g (Option S) h.option none ^ b * z) by ring, hz, zero_mul, sub_zero]

include Q hK H in
/-- Two forgotten powers, in their actual order, give the product and the merged index. -/
theorem two_translations (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) (a b : ℕ) :
    U.push g S h (U.push g (Option S) h.option
      (P.psi g (Option (Option S)) h.option.option (some none) ^ (a+1) *
        P.psi g (Option (Option S)) h.option.option none ^ (b+1))) =
      P.kappa U g S h b * P.kappa U g S h a + P.kappa U g S h (b+a) := by
  have hpush := push_retained U F N P K hK H g (Option S) h.option none a b 1
  simp only [mul_one] at hpush
  rw [hpush, mul_comm]
  exact Q.push_kappa_mul_newPsi N P K hK H g S h b a

include Q hK H in
private theorem push_kappa_square (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) :
    U.push g S h (P.kappa U g (Option S) h.option 1 ^ 2 *
      P.psi g (Option S) h.option none ^ 2) =
      P.kappa U g S h 1 ^ 3 + 2 * (P.kappa U g S h 1 * P.kappa U g S h 2) +
        P.kappa U g S h 3 := by
  let k := P.kappa U g S h 1
  let z := P.psi g (Option S) h.option none
  let f := C.forget g S h
  have pull : P.kappa U g (Option S) h.option 1 = f k + z := by
    simpa only [pow_one] using (sub_eq_iff_eq_add.mp (Q.forget_kappa N P K hK H g S h 1).symm)
  rw [pull]
  have he : (f k + z)^2 * z^2 = f (k^2) * z^2 + (f k * z^3 + f k * z^3) + z^4 := by
    rw [map_pow]
    ring
  change U.push g S h ((f k + z)^2 * z^2) = _
  rw [he, map_add, map_add, map_add, U.projection_formula, U.projection_formula]
  change k^2*k + (k*P.kappa U g S h 2 + k*P.kappa U g S h 2) + P.kappa U g S h 3 = _
  dsimp only [k]
  ring

include Q hK H in
/-- The six permutations of three forgotten squares contribute by their cycle types.
The coefficient of the merged third kappa class is two. -/
theorem three_forgotten (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) :
    U.push g S h (U.push g (Option S) h.option (U.push g (Option (Option S)) h.option.option
      (P.psi g _ h.option.option.option (some (some none)) ^ 2 *
        (P.psi g _ h.option.option.option (some none) ^ 2 *
          P.psi g _ h.option.option.option none ^ 2)))) =
    P.kappa U g S h 1 ^ 3 + 3 * (P.kappa U g S h 1 * P.kappa U g S h 2) +
      2 * P.kappa U g S h 3 := by
  have hlast := push_retained U F N P K hK H g _ h.option.option (some none) 1 1
    (P.psi g _ h.option.option.option (some none) ^ 2)
  have hsecond := push_retained U F N P K hK H g _ h.option.option none 1 1 1
  have hmiddle := push_retained U F N P K hK H g _ h.option none 1 1
    (P.kappa U g _ h.option.option 1)
  simp only [mul_one] at hsecond
  rw [mul_comm (P.psi g _ h.option.option.option (some none) ^ 2), hlast,
    mul_comm (P.psi g _ h.option.option.option none ^ 2), hsecond]
  change U.push g S h (U.push g _ h.option (_ * (_ * P.kappa U g _ h.option.option 1))) = _
  rw [hmiddle, mul_comm _ (P.kappa U g _ h.option.option 1),
    Q.push_kappa_mul_newPsi N P K hK H g _ h.option 1 1, ← pow_two, mul_add, map_add,
    mul_comm _ (_ ^ 2), push_kappa_square U F N P K Q hK H,
    mul_comm (P.psi g (Option S) h.option none ^ (1+1)) (P.kappa U g _ h.option (1+1)),
    Q.push_kappa_mul_newPsi N P K hK H g S h 2 1]
  ring

/-- Ordered two-marked forgetful pushforward. The first exponent is on the retained
marking of the inner push. -/
def doublePush (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) (a b : ℕ) :=
  U.push g S h (U.push g (Option S) h.option
    (P.psi g (Option (Option S)) h.option.option (some none) ^ (a+1) *
      P.psi g (Option (Option S)) h.option.option none ^ (b+1)))

/-- All three new cotangent squares on their original iterated marking space. -/
def triplePush (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) :=
  U.push g S h (U.push g (Option S) h.option (U.push g (Option (Option S)) h.option.option
    (P.psi g _ h.option.option.option (some (some none)) ^ 2 *
      (P.psi g _ h.option.option.option (some none) ^ 2 *
          P.psi g _ h.option.option.option none ^ 2))))

end

section
variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C) (K : PsiForgetFormula P)
    (Q : ForgetfulSquareCompatibility U F) (hK : TailCompatible K F N)
    (H : TailForgetCompatible C) (X : SurfaceTarget) (i : BlowupQuantumIdempotents.Index X)

include Q hK H in
/-- At every stable vertex, the single fourth power, both orders of the square
and cube, and three squares with factorial six have combined coefficient
b³ κ₁³/6 + c κ₃. Both κ₁κ₂ contributions cancel. -/
theorem translated_vertex (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) :
    (coeff 4 (ClassicalBernoulliLoop.translation X i)) •
        U.push g S h (P.psi g _ h.option none ^ 4) +
      (coeff 2 (ClassicalBernoulliLoop.translation X i) *
        coeff 3 (ClassicalBernoulliLoop.translation X i) / 2) •
        (doublePush U P g S h 1 2 + doublePush U P g S h 2 1) +
      (coeff 2 (ClassicalBernoulliLoop.translation X i)^3 / 6) • triplePush U P g S h =
      (EllipticClassicalDiagonal.diagonal X i ^ 3 / 6) • (P.kappa U g S h 1 ^ 3) +
        cubicLog X i • P.kappa U g S h 3 := by
  rw [quartic_translation, (ClassicalBernoulliLoop.translation_coefficients X i).2.2,
    ClassicalBernoulliLoop.cubic_translation, triplePush, three_forgotten U F N P K Q hK H,
    doublePush, doublePush, two_translations U F N P K Q hK H, two_translations U F N P K Q hK H]
  change _ • P.kappa U g S h 3 + _ •
    (P.kappa U g S h 2 * P.kappa U g S h 1 + P.kappa U g S h 3 +
      (P.kappa U g S h 1 * P.kappa U g S h 2 + P.kappa U g S h 3)) +
    _ • (P.kappa U g S h 1 ^ 3 + 3 * _ + 2 * _) = _
  rw [mul_comm (P.kappa U g S h 2) (P.kappa U g S h 1), two_mul,
    show (3 : C.H g S) = 2+1 by norm_num, add_mul, two_mul, one_mul]
  let q := EllipticClassicalDiagonal.diagonal X i ^ 3 / 12
  have half : EllipticClassicalDiagonal.diagonal X i ^ 3 / 6 = q + q := by dsimp [q]; ring
  have mixed : EllipticClassicalDiagonal.diagonal X i *
      -(EllipticClassicalDiagonal.diagonal X i ^ 2 / 2) / 2 = -(q+q+q) := by dsimp [q]; ring
  rw [half, mixed]
  simp only [smul_add, add_smul, neg_smul]
  abel

end
end AxiomaticGW.GKM.GenusTwoClassicalCubic
