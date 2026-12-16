/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFan
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoHigherFlags

/-! # Second and third cotangents on the exceptional double

The old cotangent changes each elliptic source before its flags are
forgotten. A moving tip contributes the signed cotangent character to the
full power. At the second power the three contributions at the marked
elliptic vertices still affect the answer. At the third only the center
can support a retained cotangent of that degree.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open EquivariantCoefficients EllipticCoverStabilization

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (P : PsiClasses C)

/-- The eight marked shapes with original power `m + 2`. Trivalent marked
rational vertices have zero cotangent. At a double cover the tangent at
the tip is half the weight of the target wall. -/
def higherStabilized (w : Coefficientˣ) (t : Coefficient) (m : ℕ) : Fin 8 → C.H 1 (Fin 1) :=
  let z := (w : Coefficient)/2
  let h := (w+t)/((w : Coefficient)*t)
  ![unmarked U P h z (m+2), z^(m+2) • marked P h z, unmarked U P h w (m+2), 0,
    (-(w : Coefficient))^(m+2) • marked P h w, higherCenter U P h w (m+2),
    (w : Coefficient)^(m+2) • markedLeaf U P h w, 0]

/-- Contribution of the orientation with transverse weight `t` at its source. -/
def higherOriented (w : Coefficientˣ) (t a b : Coefficient) (m : ℕ) : C.H 1 (Fin 1) :=
  ∑ i, (moving w t i * atMark a b i) • higherStabilized U P w t m i

variable (L : Laws U P) (H : TwoFlagLaws U P)

include L H in
theorem secondOriented_eq (u : Coefficientˣ) (t a b : Coefficient) (ht : t ≠ 0) :
    let w := (u : Coefficient)
    higherOriented U P u t a b 0 = normal P
      (t*(2*t*(a-b) + w*(a+b))/(2*w^2)) ((3*t*(b-a) - w*(a+b))/(2*w^2)) := by
  simp only [higherOriented, higherStabilized, moving, atMark, Fin.sum_univ_succ,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add, smul_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, marked_eq, unmarked_eq U P L,
    markedLeaf_eq U P L, secondCenter_eq U P L H, normal_smul, normal_add, constant, linear]
  apply congrArg₂ (normal P) <;> field_simp [Units.ne_zero u, ht] <;> ring

include L H in
theorem thirdOriented_eq (u : Coefficientˣ) (t a b : Coefficient) (ht : t ≠ 0) :
    let w := (u : Coefficient)
    higherOriented U P u t a b 1 = normal P
      (-(t*(2*a*(t+w)+b*(6*t-w)))/(4*w))
      ((2*a*(t^2+t*w+w^2)+b*(-2*t^2+7*t*w-w^2))/(4*w^2)) := by
  simp only [higherOriented, higherStabilized, moving, atMark, show 1 + 2 = (3 : ℕ) by rfl,
    Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add, smul_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, marked_eq, unmarked_eq U P L,
    markedLeaf_eq U P L, thirdCenter_eq U P L H, normal_smul, normal_add, constant, linear]
  apply congrArg₂ (normal P) <;> field_simp [Units.ne_zero u, ht] <;> ring

/-- Reuse the unpruned unit loci and all four flat restriction columns.
The exponent of the old marking is `m + 2`. -/
def higherFromRows (lead : Bool → Fin 8 → Coefficient)
    (ins : Bool → Fin 8 → Fin 4 → Coefficient) (a : Fin 4 → Coefficient) (m : ℕ) :
    C.H 1 (Fin 1) :=
  let part (r : Bool) := ∑ i, (lead r i * leadingDenominator (wallWeight r) i *
    (∑ j, ins r i j * a j)) • higherStabilized U P (wallWeight r) (transverse r) m i
  part false + part true

variable (lead : Bool → Fin 8 → Coefficient) (ins : Bool → Fin 8 → Fin 4 → Coefficient)
    (hm : ∀ r i, lead r i * leadingDenominator (wallWeight r) i =
      moving (wallWeight r) (transverse r) i)
    (hi : ∀ r i j, ins r i j = atMark (restriction r j) (restriction (!r) j) i)

include hm hi

/-- The hyperplane and point restrict to zero at both ends. The
exceptional class restricts to the two different transverse weights. -/
theorem higherFromRows_eq (a : Fin 4 → Coefficient) (m : ℕ) :
    higherFromRows U P lead ins a m =
      higherOriented U P (wallWeight false) y (a 0 + y*a 2) (a 0 + x*a 2) m +
      higherOriented U P (wallWeight true) x (a 0 + x*a 2) (a 0 + y*a 2) m := by
  have val (r : Bool) : (∑ j, restriction r j * a j) = a 0 + transverse r * a 2 := by
    cases r <;> simp +decide [restriction, transverse, SurfaceFrames.OneBlowup.request,
      Fin.sum_univ_succ, Matrix.cons_val_three]
  have eval (r : Bool) (i : Fin 8) : (∑ j, ins r i j * a j) =
      atMark (a 0 + transverse r * a 2) (a 0 + transverse (!r) * a 2) i := by
    rw [← val, ← val]
    simp only [hi]
    fin_cases i <;> rfl
  simp only [higherFromRows, hm, eval, higherOriented, transverse, Bool.not_true, Bool.not_false]

include L H

/-- At power two the exceptional coefficient of the cotangent survives
the ordinary limit even though its fundamental coefficient vanishes. -/
theorem secondFromRows_eq (a : Fin 4 → Coefficient) :
    higherFromRows U P lead ins a 0 =
      normal P (-a 0 + (x+y)*a 2/2) (-3*a 2/2) := by
  rw [higherFromRows_eq U P lead ins hm hi, secondOriented_eq U P L H _ _ _ _ y_ne_zero,
    secondOriented_eq U P L H _ _ _ _ x_ne_zero]
  simp only [normal_add, wallWeight, Units.val_mk0]
  apply congrArg₂ (normal P) <;> field_simp [x_sub_y_ne_zero, y_sub_x_ne_zero] <;> ring

/-- At power three the exceptional cotangent coefficient is nonzero
equivariantly. The unit gives the only nonzero ordinary integral. -/
theorem thirdFromRows_eq (a : Fin 4 → Coefficient) :
    higherFromRows U P lead ins a 1 =
      normal P (7*(x+y)*a 0/4 + 5*x*y*a 2/2) (-7*a 0/4 + (x+y)*a 2/4) := by
  rw [higherFromRows_eq U P lead ins hm hi, thirdOriented_eq U P L H _ _ _ _ y_ne_zero,
    thirdOriented_eq U P L H _ _ _ _ x_ne_zero]
  simp only [normal_add, wallWeight, Units.val_mk0]
  apply congrArg₂ (normal P) <;> field_simp [x_sub_y_ne_zero, y_sub_x_ne_zero] <;> ring

end AxiomaticGW.GKM.HirzebruchTwoWindow
