/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoHigherFan

/-! # One-marked exceptional double at cotangent powers four and above

Only moving tips remain on the double cover, the chain with an elliptic
leaf, and the chain with an elliptic center. The powers on these three
tips use respectively the half weight, the opposite weight and the full
weight. At power four the two orientations must be added before taking
the ordinary limit.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open EquivariantCoefficients EllipticCoverStabilization
open GenusOnePsi (stableArity)

/-- Fundamental coefficient at power `n+4` in one orientation, with insertion
restrictions `a` at the elliptic image and `b` at the other endpoint. -/
def highFundamental (w t a b : Coefficient) (n : ℕ) : Coefficient :=
  t*(2*t+w)*b*(w/2)^n/8 + t*(t+w)*a*(-w)^n/2 - 2*t^2*b*w^n

/-- Cotangent coefficient in the same three-slot order as the fundamental term. -/
def highCotangent (w t a b : Coefficient) (n : ℕ) : Coefficient :=
  (2*t+w)*(t-w)*b*(w/2)^n/(8*w) - (t+w)*a*(-w)^n/2 - t*(t-2*w)*b*w^n/w

/-- Integral after summing both orientations, with raw-loop cotangent volume. -/
def highValue (a : Fin 4 → Coefficient) (n : ℕ) : Coefficient :=
  (highCotangent (x-y) y (a 0+y*a 2) (a 0+x*a 2) n +
    highCotangent (y-x) x (a 0+x*a 2) (a 0+y*a 2) n) / 24

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (P : PsiClasses C) (L : Laws U P)

private theorem center_high (h : Coefficient) (w : Coefficientˣ) (n : ℕ) :
    higherCenter U P h w (n + 2 + 2) = 0 := by
  rw [higherCenter, StableBridgeLocalization.psi_pow_zero P _ _ _
    (by rw [show StableArity.dimension 1 (Option (Option (Fin 1))) = 3 by decide]; omega),
    zero_mul, mul_zero, map_zero, map_zero]

include L in
/-- Every old mark on a stable source contributes zero by dimension.
The three moving tips are the second, fifth and seventh slots. -/
theorem highOriented_eq (u : Coefficientˣ) (t a b : Coefficient) (ht : t ≠ 0) (n : ℕ) :
    higherOriented U P u t a b (n + 2) =
      normal P (highFundamental u t a b n) (highCotangent u t a b n) := by
  simp only [higherOriented, higherStabilized, moving, atMark, Fin.sum_univ_succ,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add, smul_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, marked_eq, unmarked_eq U P L,
    markedLeaf_eq U P L, center_high U P, normal_smul, normal_add, constant, linear,
    highFundamental, highCotangent, pow_add]
  apply congrArg₂ (normal P) <;> field_simp [Units.ne_zero u, ht] <;> ring

variable (lead : Bool → Fin 8 → Coefficient) (ins : Bool → Fin 8 → Fin 4 → Coefficient)
    (hm : ∀ r i, lead r i * leadingDenominator (wallWeight r) i =
      moving (wallWeight r) (transverse r) i)
    (hi : ∀ r i j, ins r i j = atMark (restriction r j) (restriction (!r) j) i)

include L hm hi in
/-- Stabilization on both orientations for every equivariant flat input. -/
theorem highFromRows_eq (a : Fin 4 → Coefficient) (n : ℕ) :
    higherFromRows U P lead ins a (n + 2) = normal P
      (highFundamental (x-y) y (a 0+y*a 2) (a 0+x*a 2) n +
        highFundamental (y-x) x (a 0+x*a 2) (a 0+y*a 2) n)
      (highCotangent (x-y) y (a 0+y*a 2) (a 0+x*a 2) n +
        highCotangent (y-x) x (a 0+x*a 2) (a 0+y*a 2) n) := by
  rw [higherFromRows_eq U P lead ins hm hi, highOriented_eq U P L _ _ _ _ y_ne_zero,
    highOriented_eq U P L _ _ _ _ x_ne_zero, normal_add]
  rfl

include L hm hi in
/-- The integral of the full stabilization at power `n+4`. -/
theorem highFromRows_integral
    (vol : I.integrate 1 _ stableArity (P.psi 1 _ stableArity 0) = 1 / 24)
    (a : Fin 4 → Coefficient) (n : ℕ) :
    I.integrate 1 _ stableArity (higherFromRows U P lead ins a (n+2)) = highValue a n := by
  rw [highFromRows_eq U P L lead ins hm hi, integrate_normal P vol, highValue]

/-- The first case still has a simple pole in each orientation. -/
theorem highValue_zero (a : Fin 4 → Coefficient) :
    highValue a 0 = (17*(x+y)*a 0 + (30*x*y-x^2-y^2)*a 2)/192 := by
  rw [highValue, highCotangent, highCotangent]
  field_simp [x_sub_y_ne_zero, y_sub_x_ne_zero]
  ring

/-- For positive offset one wall factor cancels the remaining denominator. -/
def regularWall (w t a b : Polynomial) (n : ℕ) : Polynomial :=
  (2*t+w)*(t-w)*b*(w*MvPolynomial.C (1/2))^n*MvPolynomial.C (1/16) -
    (t+w)*a*(-w)^(n+1)*MvPolynomial.C (1/2) - t*(t-2*w)*b*w^n

private theorem regularWall_eq (w t a b : Polynomial) (hw : embed w ≠ 0) (n : ℕ) :
    highCotangent (embed w) (embed t) (embed a) (embed b) (n+1) =
      embed (regularWall w t a b n) := by
  simp only [regularWall, highCotangent, map_add, map_sub, map_neg, map_mul, map_pow,
    map_ofNat, embed_C, Rat.cast_one, pow_succ, div_eq_mul_inv]
  field_simp [hw]
  ring

/-- A regular polynomial for the complete integral, including both orientations
at the first offset where neither is regular separately. -/
def highPolynomial (a : Fin 4 → Polynomial) (n : ℕ) : Polynomial :=
  let u : Polynomial := MvPolynomial.X 0
  let v : Polynomial := MvPolynomial.X 1
  match n with
  | 0 => (17*(u+v)*a 0 + (30*u*v-u^2-v^2)*a 2) * MvPolynomial.C (1/192)
  | m+1 =>
    let p := a 0 + v*a 2
    let q := a 0 + u*a 2
    (regularWall (u-v) v p q m + regularWall (v-u) u q p m) * MvPolynomial.C (1/24)

theorem highValue_eq_embed (a : Fin 4 → Polynomial) (n : ℕ) :
    highValue (fun i ↦ embed (a i)) n = embed (highPolynomial a n) := by
  cases n with
  | zero =>
    rw [highValue_zero]
    norm_num [highPolynomial, map_add, map_sub, map_mul, map_pow, map_ofNat,
      embed_X_zero, embed_X_one, embed_C]
    ring
  | succ m =>
    have hw : embed (MvPolynomial.X 0 - MvPolynomial.X 1) ≠ 0 := by
      rw [map_sub, embed_X_zero, embed_X_one]
      exact x_sub_y_ne_zero
    have hr : embed (MvPolynomial.X 1 - MvPolynomial.X 0) ≠ 0 := by
      rw [map_sub, embed_X_zero, embed_X_one]
      exact y_sub_x_ne_zero
    simp only [highPolynomial, map_mul, map_add, embed_C,
      ← regularWall_eq _ _ _ _ hw, ← regularWall_eq _ _ _ _ hr]
    norm_num [highValue, map_mul, map_add, map_sub, embed_X_zero, embed_X_one]
    ring

/-- All ordinary basis entries at power `n+4` vanish. The equivariant
integrals need not vanish. -/
theorem highValue_specializes (j : Fin 4) (n : ℕ) :
    Specializes (highValue (Pi.single j 1) n) 0 := by
  have col : (Pi.single j 1 : Fin 4 → Coefficient) =
      fun i ↦ embed ((Pi.single j 1 : Fin 4 → Polynomial) i) := by
    funext i
    simp only [Pi.single_apply, apply_ite embed, map_one, map_zero]
  have hz : atZero (highPolynomial (Pi.single j 1) n) = 0 := by
    cases n <;> simp only [highPolynomial, regularWall, atZero, map_sub, map_add, map_mul,
      map_pow, MvPolynomial.eval₂Hom_X', Pi.zero_apply, zero_add, sub_zero, mul_zero,
      zero_mul, zero_pow (by decide : 2 ≠ 0)]
  rw [col, ← hz]
  exact specializes_of_eq_polynomial _ (highValue_eq_embed _ _)

end AxiomaticGW.GKM.HirzebruchTwoWindow
