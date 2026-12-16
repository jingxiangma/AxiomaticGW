/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFan
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFirst
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFirstFlags

/-! # First cotangent on the exceptional double

Apply the cotangent at its original vertex before stabilization. Its
fundamental coefficient distinguishes the class from the zero primary
even though their integrals coincide.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open EquivariantCoefficients EllipticCoverStabilization
open GenusOnePsi (stableArity)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (P : PsiClasses C)

/-- At a moving tip the cotangent has the opposite sign to the outgoing
tangent. The trivalent marked rational component has zero cotangent,
including at the parallel cycle. -/
def firstStabilized (w : Coefficientˣ) (t : Coefficient) : Fin 8 → C.H 1 (Fin 1) :=
  let z := (w : Coefficient)/2
  let h := (w+t)/((w : Coefficient)*t)
  ![unmarked U P h z 1, z • marked P h z, unmarked U P h w 1, 0,
    (-(w : Coefficient)) • marked P h w, firstCenter U P h w,
    (w : Coefficient) • markedLeaf U P h w, 0]

/-- Sum the eight first-cotangent contributions in a fixed orientation. -/
def firstOriented (w : Coefficientˣ) (t a b : Coefficient) : C.H 1 (Fin 1) :=
  ∑ i, (moving w t i * atMark a b i) • firstStabilized U P w t i

variable (L : Laws U P) (H : TwoFlagLaws U P)

include L H in
theorem firstOriented_eq (u : Coefficientˣ) (t a b : Coefficient) (ht : t ≠ 0) :
    let w := (u : Coefficient)
    firstOriented U P u t a b =
      normal P (t*(b-a)/w^2) ((t^2+w*t-w^2)*(b-a)/w^4) := by
  simp only [firstOriented, moving, atMark, firstStabilized, Fin.sum_univ_succ,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add, smul_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, marked_eq, unmarked_eq U P L,
    markedLeaf_eq U P L, firstCenter_eq U P L H, normal_smul, normal_add, constant, linear]
  apply congrArg₂ (normal P) <;> field_simp [Units.ne_zero u, ht] <;> ring

/-- Reuse the leading factors of the complete primary inventory. The
cotangent only changes the original marked vertex. -/
def firstFromRows (lead : Bool → Fin 8 → Coefficient) (ins : Bool → Fin 8 → Fin 4 → Coefficient)
    (a : Fin 4 → Coefficient) : C.H 1 (Fin 1) :=
  let part (r : Bool) := ∑ i, (lead r i * leadingDenominator (wallWeight r) i *
    (∑ j, ins r i j * a j)) • firstStabilized U P (wallWeight r) (transverse r) i
  part false + part true

include L H in
/-- Only the difference of the two exceptional restrictions survives. -/
theorem firstFromRows_eq (lead : Bool → Fin 8 → Coefficient)
    (ins : Bool → Fin 8 → Fin 4 → Coefficient)
    (hm : ∀ r i, lead r i * leadingDenominator (wallWeight r) i =
      moving (wallWeight r) (transverse r) i)
    (hi : ∀ r i j, ins r i j = atMark (restriction r j) (restriction (!r) j) i)
    (a : Fin 4 → Coefficient) : firstFromRows U P lead ins a = (-a 2) • (1 : C.H 1 (Fin 1)) := by
  let atEnd (r : Bool) := ∑ j, restriction r j * a j
  have eval (r : Bool) (i : Fin 8) : (∑ j, ins r i j * a j) =
      atMark (atEnd r) (atEnd (!r)) i := by
    simp only [hi]
    fin_cases i <;> rfl
  have diff : atEnd true - atEnd false = (x-y) * a 2 := by
    simp +decide [atEnd, restriction, SurfaceFrames.OneBlowup.request,
      Fin.sum_univ_succ, Matrix.cons_val_three]
    ring
  have h := firstOriented_eq U P L H
  simp only [firstFromRows, hm, eval]
  change firstOriented U P (wallWeight false) y (atEnd false) (atEnd true) +
    firstOriented U P (wallWeight true) x (atEnd true) (atEnd false) = _
  rw [h _ _ _ _ y_ne_zero, h _ _ _ _ x_ne_zero]
  simp only [normal_add, wallWeight, Units.val_mk0]
  rw [← neg_sub (atEnd true) (atEnd false), diff]
  suffices normal P (-a 2) 0 = (-a 2) • (1 : C.H 1 (Fin 1)) by
    refine Eq.trans ?_ this
    apply congrArg₂ (normal P) <;> field_simp [x_sub_y_ne_zero, y_sub_x_ne_zero] <;> ring
  rw [normal, zero_smul, add_zero]

end AxiomaticGW.GKM.HirzebruchTwoWindow
