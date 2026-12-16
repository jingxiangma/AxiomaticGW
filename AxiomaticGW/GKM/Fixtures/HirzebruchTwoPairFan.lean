/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairRaw
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairOneFlag

/-! # Stabilized primary sum for the two-marked double exceptional class

Keep the two distinct marking restrictions through all twenty shapes of
each oriented wall. The Hodge, tail and point terms cancel upon reversing
the wall. The surviving coefficient is the product of the two differences
of the restricted states, divided by the squared wall weight.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairStabilization (stable)
open EllipticPairVolumes (Geometry)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)

/-- The double cover has half the tangent weight. Single covers give
either a chain, a star or a cycle with an ordered normalization. -/
def stabilized (w : Coefficientˣ) (t : Coefficient) : Fin 20 → C.H 1 (Fin 2) :=
  let z := Units.mk0 ((w : Coefficient) / 2) (div_ne_zero (Units.ne_zero w) two_ne_zero)
  let h := (w+t)/((w : Coefficient)*t)
  ![both U N P h z, split N P h z 1, split N P h z 0, tail F N P h z,
    both U N P h w, split N P h w 1, split N P h w 1, split N P h w 0,
    middle U F N P h w, tail F N P h w, split N P h w 0, tail F N P h w, tail F N P h w,
    starCenter U N P h w, starRetained U N P h w 1, starRetained U N P h w 0,
    starTogether U F N P h w, starDistinct N P h w, N.push 0 _ stable (fourFlags P w),
    N.push 0 _ stable (splitPoint F)]

/-- Sum the stabilized classes on one orientation with fixed-point states. -/
def oriented (w : Coefficientˣ) (t : Coefficient) (p q : Fin 4)
    (A B : Fin 4 → Coefficient) : C.H 1 (Fin 2) :=
  ∑ i, (moving w t i * A (images p q i).1 * B (images p q i).2) • stabilized U F N P w t i

/-- Restore the constant smoothing denominators of the submitted leading
terms and insert both flat states before applying the stabilization maps. -/
def fromRows (lead : Bool → Fin 20 → Coefficient)
    (ins : Bool → Fin 20 → Fin 2 → Fin 4 → Coefficient) (a b : Fin 4 → Coefficient) :
    C.H 1 (Fin 2) :=
  let part (r : Bool) := ∑ i, (lead r i * denominator (wallWeight r) i *
    (∑ j, ins r i 0 j * a j) * (∑ j, ins r i 1 j * b j)) •
      stabilized U F N P (wallWeight r) (transverse r) i
  part false + part true

variable {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (L : Geometry G.forget G.sep G.irr G.psi)
    (detect : ∀ x ∈ (C.H 1 (Fin 2)).degree 2, G.integration.integrate 1 _ stable x = 0 → x = 0)

local notation "nf" => normal G.sep G.irr G.psi
local notation "wall" => oriented G.forget G.sep G.irr G.psi

include L detect

private theorem cycle (w : Coefficientˣ) :
    G.irr.push 0 _ stable (fourFlags G.psi w) = nf 0 (24 / (w : Coefficient)^2) 0
      (48 / (w : Coefficient)^3) := by
  simp only [push_fourFlags G L detect, normal, zero_smul, zero_add, add_zero]

private theorem cycle_split :
    G.irr.push 0 _ stable (splitPoint G.sep) = nf 0 0 0 24 := by
  rw [push_splitPoint G L detect]
  simp only [normal, zero_smul, zero_add]

/-- The unreversed wall still has all four coordinates, including a point term
which distinguishes the two orders of the insertions. -/
theorem oriented_eq (u : Coefficientˣ) (t : Coefficient) (ht : t ≠ 0)
    (p q : Fin 4) (A B : Fin 4 → Coefficient) :
    let w := (u : Coefficient)
    let pp := A p * B p
    let pq := A p * B q
    let qp := A q * B p
    let qq := A q * B q
    wall u t p q A B = nf
      (-t*(pp*(t+2*w) - (pq+qp)*w - qq*t)/w^4)
      ((pp*(t+w)*(t+2*w) + (pq+qp)*(2*t^2+2*t*w-w^2) + qq*t*(t-w))/w^5)
      (-2*t*(t+w)*(pp-pq-qp+qq)/w^5)
      (2*((pp-pq)*(3*t^2+5*t*w+w^2) + (qp-qq)*(3*t^2+t*w-w^2))/w^6) := by
  simp only [oriented, moving, images, stabilized, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    both_eq L detect, split_eq L, middle_eq G L, tail_eq L detect, starCenter_eq L detect,
    starRetained_eq L detect, starTogether_eq L detect, starDistinct_eq L, cycle G L detect,
    cycle_split G L detect, normal_smul, normal_add, Units.val_mk0, mul_zero, zero_add]
  congr 1 <;> field_simp [Units.ne_zero u, ht] <;> ring

/-- Reversing the exceptional wall kills the three positive-codimension terms.
The remaining difference in each marking is taken in fixed-point coordinates. -/
theorem orientations_eq (A B : Fin 4 → Coefficient) :
    wall (wallWeight false) (transverse false) 1 3 A B +
      wall (wallWeight true) (transverse true) 3 1 A B =
      ((A 1 - A 3)*(B 1 - B 3)/(x-y)^2) • (1 : C.H 1 (Fin 2)) := by
  rw [transverse, transverse, oriented_eq G L detect _ _ y_ne_zero,
    oriented_eq G L detect _ _ x_ne_zero, normal_add]
  refine Eq.trans (b := nf ((A 1 - A 3)*(B 1 - B 3)/(x-y)^2) 0 0 0) ?_ ?_
  · simp only [wallWeight, Units.val_mk0]
    congr 1 <;> field_simp [x_sub_y_ne_zero, y_sub_x_ne_zero] <;> ring
  · simp only [normal, zero_smul, add_zero]

private def fixed (a : Fin 4 → Coefficient) (p : Fin 4) : Coefficient :=
  ∑ j, SurfaceFrames.OneBlowup.request.restrictions p j * a j

omit L detect in
private theorem fixed_difference (a : Fin 4 → Coefficient) :
    fixed a 1 - fixed a 3 = -(x - y) * a 2 := by
  rw [fixed, fixed, Fin.sum_univ_four, Fin.sum_univ_four]
  change 1 * a 0 + 0 * a 1 + y * a 2 + 0 * a 3 -
    (1 * a 0 + 0 * a 1 + x * a 2 + 0 * a 3) = _
  ring

/-- The forty labelled leading coefficients and the two independent insertion
tables yield the exceptional-coordinate product times the fundamental class. -/
theorem fromRows_eq (lead : Bool → Fin 20 → Coefficient)
    (ins : Bool → Fin 20 → Fin 2 → Fin 4 → Coefficient)
    (hm : ∀ r i, lead r i * denominator (wallWeight r) i = moving (wallWeight r) (transverse r) i)
    (hi : ∀ r i j, let e := images (if r then 3 else 1) (if r then 1 else 3) i
      ins r i 0 j = SurfaceFrames.OneBlowup.request.restrictions e.1 j ∧
      ins r i 1 j = SurfaceFrames.OneBlowup.request.restrictions e.2 j)
    (a b : Fin 4 → Coefficient) :
    fromRows G.forget G.sep G.irr G.psi lead ins a b = (a 2 * b 2) • (1 : C.H 1 (Fin 2)) := by
  have bind (r : Bool) (i : Fin 20) :
      let e := images (if r then 3 else 1) (if r then 1 else 3) i
      (∑ j, ins r i 0 j * a j) = fixed a e.1 ∧ (∑ j, ins r i 1 j * b j) = fixed b e.2 := by
    exact ⟨Finset.sum_congr rfl fun j _ ↦ congrArg (· * a j) (hi r i j).1,
      Finset.sum_congr rfl fun j _ ↦ congrArg (· * b j) (hi r i j).2⟩
  simp only [fromRows, hm, fun r i ↦ (bind r i).1, fun r i ↦ (bind r i).2]
  change wall (wallWeight false) (transverse false) 1 3 (fixed a) (fixed b) +
    wall (wallWeight true) (transverse true) 3 1 (fixed a) (fixed b) = _
  rw [orientations_eq G L detect, fixed_difference, fixed_difference]
  congr 1
  field_simp [x_sub_y_ne_zero]

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked
