/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFlags
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoElliptic

/-! # The sixteen one-marked fixed loci of class 2E on F₁

Orient the wall from the elliptic vertex, or from the marked vertex for
the cycle. The two orientations have different transverse weights. Keep
both coefficients of the stabilized class until after their sum.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open EquivariantCoefficients EllipticCoverStabilization
open GenusOnePsi (stableArity)

/-- Native moving weight with rational contractions, before the elliptic
flags and the insertion. The first pair has deck order two, the central
marked star has interchangeable leaves and the cycle has parallel edges. -/
def moving (w t : Coefficient) : Fin 8 → Coefficient :=
  let e := w*t
  let f := -w*(t+w)
  let l := -1/w^2
  let d := 4*(t+w/2)/w^4
  ![d/2*e*(-(w/2)), d/2*e,
    l^2*e*f*w/(-2*w), l^2*e*f*w/w^2, l^2*e*f/(-2*w),
    l^2*e^2/2*(-w)^2, l^2*e^2*(-w), l^2*e*f/2/w^2/(-2*w)]

/-- Restrict the insertion to the marked end in each of the eight shapes. -/
def atMark (a b : Coefficient) : Fin 8 → Coefficient := ![a, b, a, b, a, a, b, a]

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)

/-- Stabilize the flags using the original marking. In the last slot the
normalization of the cycle is an ordered three-pointed rational curve. -/
def stabilized (w : Coefficientˣ) (t : Coefficient) : Fin 8 → C.H 1 (Fin 1) :=
  let z := (w : Coefficient)/2
  let h := (w+t)/((w : Coefficient)*t)
  ![unmarked U P h z 0, marked P h z, unmarked U P h w 0, marked P h w,
    marked P h w, markedCenter U P h w, markedLeaf U P h w, N.push 0 (Fin 1) stableArity 1]

/-- Sum all eight marked shapes over one oriented wall. -/
def oriented (w : Coefficientˣ) (t a b : Coefficient) : C.H 1 (Fin 1) :=
  ∑ i, (moving w t i * atMark a b i) • stabilized U N P w t i

variable (L : Laws U P) (H : TwoFlagLaws U P)
    (loop : N.push 0 (Fin 1) stableArity 1 = normal P 0 24)

include L H loop in
theorem oriented_eq (u : Coefficientˣ) (t a b : Coefficient) (ht : t ≠ 0) :
    let w := (u : Coefficient)
    oriented U N P u t a b = normal P (t*(t+w)*(b-a)/w^4)
      (((3*t^2+w*t-w^2)*(b-a) + 6*t*(t+w)*a)/w^5) := by
  simp only [oriented, moving, atMark, stabilized, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, marked_eq,
    unmarked_eq U P L, markedLeaf_eq U P L, markedCenter_eq U P L H, loop,
    normal_smul, normal_add, constant, linear]
  apply congrArg₂ (normal P) <;> field_simp [Units.ne_zero u, ht] <;> ring

/-- The exceptional wall in the order of the producer's two orientations. -/
def wallWeight : Bool → Coefficientˣ
  | false => Units.mk0 (x-y) x_sub_y_ne_zero
  | true => Units.mk0 (y-x) y_sub_x_ne_zero

/-- Tangent weight transverse to the exceptional wall at the distinguished endpoint. -/
def transverse : Bool → Coefficient
  | false => y
  | true => x

/-- The flat restriction at the source of the oriented edge. -/
def restriction (r : Bool) : Fin 4 → Coefficient :=
  SurfaceFrames.OneBlowup.request.restrictions (if r then 3 else 1)

/-- Use the full flat state, including arbitrary equivariant coefficients. -/
def fan (a : Fin 4 → Coefficient) : C.H 1 (Fin 1) :=
  let p := ∑ j, restriction false j * a j
  let q := ∑ j, restriction true j * a j
  oriented U N P (wallWeight false) y p q + oriented U N P (wallWeight true) x q p

variable {F : SeparatingPushforward C I} (G : EllipticPairVolumes.Geometry U F N P)

include G in
/-- Fundamental and cotangent terms both cancel. The ordered loop contributes
to the latter before reversing the orientation. -/
theorem fan_zero (a : Fin 4 → Coefficient) : fan U N P a = 0 := by
  have hl : N.push 0 (Fin 1) stableArity 1 = normal P 0 24 := by
    simp only [normal, zero_smul, zero_add, G.hp, EllipticPairVolumes.ellipticBoundary, smul_smul]
    norm_num
  have h := oriented_eq U N P G.laws (TwoFlagLaws.ofGeometry G) hl
  simp only [fan, h (wallWeight false) y _ _ y_ne_zero,
    h (wallWeight true) x _ _ x_ne_zero, normal_add]
  simp only [wallWeight, Units.val_mk0]
  suffices normal P 0 0 = (0 : C.H 1 (Fin 1)) by
    refine Eq.trans ?_ this
    apply congrArg₂ (normal P) <;> field_simp [x_sub_y_ne_zero, y_sub_x_ne_zero] <;> ring
  simp only [normal, zero_smul, add_zero]

/-- Undo only the constant smoothing denominators of the elliptic flags.
In the parallel cycle there is no such flag. -/
def leadingDenominator (w : Coefficient) : Fin 8 → Coefficient :=
  ![w/2, w/2, w, w, w, w^2, w^2, 1]

/-- Enumerate all powers up to the dimension bound, with the first flag
varying slowest as in the producer. -/
def profiles : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n+1, d => (List.range (d+1)).flatMap fun k ↦ (profiles n (d-k)).map (k :: ·)

/-- The old mark has power zero. The two parallel edges have rational
normalization, hence a single constant term. -/
def orders (i : Fin 8) : List (ℕ × List ℕ) :=
  let n := (![1, 1, 1, 1, 1, 2, 2, 0] : Fin 8 → ℕ) i
  let d := (![2, 1, 2, 1, 1, 3, 2, 0] : Fin 8 → ℕ) i
  if n = 0 then [(0, [])] else
    [0, 1].flatMap fun h ↦ (profiles n (d-h)).map (h, ·)

/-- The ordered Hodge and flag expansion before integration. -/
def expansion (w t : Coefficient) (i : Fin 8) : List (ℕ × List ℕ × Coefficient) :=
  (orders i).map fun (h, powers) ↦
    let z := if i.val < 2 then w/2 else w
    (h, powers, moving w t i / leadingDenominator w i *
      (-(w+t)/(w*t))^h / z^powers.sum)

/-- Ordered Hodge exponents, flag powers and coefficients by orientation and shape. -/
abbrev Raw := Bool → Fin 8 → List (ℕ × List ℕ × Coefficient)

/-- Coefficient of the constant Hodge and smoothing monomial. -/
def leading (terms : Raw) (r : Bool) (i : Fin 8) : Coefficient :=
  ((terms r i).headD (0, [], 0)).2.2

theorem leading_eq (terms : Raw)
    (hr : ∀ r i, terms r i = expansion (wallWeight r) (transverse r) i)
    (r : Bool) (i : Fin 8) :
    leading terms r i * leadingDenominator (wallWeight r) i =
      moving (wallWeight r) (transverse r) i := by
  let w := (wallWeight r : Coefficient)
  have first : leading terms r i = moving w (transverse r) i / leadingDenominator w i := by
    rw [leading, hr]
    fin_cases i <;> change (_ * _^0 / _^0 : Coefficient) = _ <;>
      rw [pow_zero, pow_zero, mul_one, div_one]
  have nz : leadingDenominator w i ≠ 0 := by
    have hw : w ≠ 0 := Units.ne_zero _
    fin_cases i <;> simp +decide [leadingDenominator, hw]
  rw [first, div_mul_cancel₀ _ nz]

/-- Rebuild the stabilized class from the zero-Hodge, zero-flag coefficient
of each unpruned unit locus, restoring the full smoothing and Hodge factors. -/
def fromRows (lead : Bool → Fin 8 → Coefficient) (ins : Bool → Fin 8 → Fin 4 → Coefficient)
    (a : Fin 4 → Coefficient) : C.H 1 (Fin 1) :=
  let part (r : Bool) := ∑ i, (lead r i * leadingDenominator (wallWeight r) i *
    (∑ j, ins r i j * a j)) • stabilized U N P (wallWeight r) (transverse r) i
  part false + part true

theorem fromRows_eq (lead : Bool → Fin 8 → Coefficient) (ins : Bool → Fin 8 → Fin 4 → Coefficient)
    (hm : ∀ r i, lead r i * leadingDenominator (wallWeight r) i =
      moving (wallWeight r) (transverse r) i)
    (hi : ∀ r i j, ins r i j = atMark (restriction r j) (restriction (!r) j) i)
    (a : Fin 4 → Coefficient) :
    fromRows U N P lead ins a = fan U N P a := by
  have eval (r : Bool) (i : Fin 8) : (∑ j, ins r i j * a j) =
      atMark (∑ j, restriction r j * a j) (∑ j, restriction (!r) j * a j) i := by
    simp only [hi]
    fin_cases i <;> rfl
  simp only [fromRows, hm, eval, fan, oriented, transverse, Bool.not_false, Bool.not_true]

section Packet

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D₁" => SurfaceTarget.effective X
local notation "M" => Matrix (Fin 4) (Fin 4) (NovikovSeries D₁ Coefficient)
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)

variable {g h u : Fin 4 → NovikovSeries D₁ Coefficient}
    {A Q η : M} {R : ℕ → M} {T : ℕ → Fin 4 → NovikovSeries D₁ Coefficient}
    (f : GiventalNovikovFrame.Certified D₁ 2 g A Q η u)
    (jet : GiventalNovikovJet.Certified D₁ 2 2 g h R T)
    (Z : StrataRealization C 1 (Fin 1)) (J : PrimitiveNovikovWindow.EllipticRealization Z P U N)
    (trace : ∀ j, doubleTrace A j = 0) (top : ∀ j, doublePsi A R j = 0)

include J trace top

include G in
/-- Equality before integration under explicit stable-curve operations. -/
theorem double_agreement (a : Fin 4 → Coefficient) :
    f.flatTensor jet β double_mem 1 Z (fun _ ↦ a) = fan U N P a := by
  rw [double_primary f jet Z P U N J, fan_zero U N P G]
  simp only [trace, top, mul_zero, Finset.sum_const_zero, normal, zero_smul, add_zero]

omit trace in
/-- A primary insertion produces no positive tail, independently of the
tail operator. Only the cotangent column is needed for its scalar value. -/
theorem double_descendant
    (cal : ℕ → SurfaceTarget.Curve X → Module.End Coefficient (Fin 4 → Coefficient))
    (a : Fin 4 → Coefficient) :
    PacketDescendant.descendant f jet stableArity Z P I cal (by decide) β double_mem 0
      (fun _ ↦ a) = 0 := by
  simp only [PacketDescendant.descendant, Finset.univ_unique, Fin.default_eq_zero,
    Finset.toList_singleton, CurveClassCohFT.reduceWith, CurveClassCohFT.transferPower,
    dif_pos double_mem, PacketDescendant.ancestor, Pi.zero_def, PsiClasses.monomial_zero, mul_one]
  have hv := double_integral f jet Z P U N J a
  simp only [GiventalNovikovFrame.Certified.flatTensor_apply, top, mul_zero,
    Finset.sum_const_zero, zero_div] at hv
  exact hv

end Packet

end AxiomaticGW.GKM.HirzebruchTwoWindow
