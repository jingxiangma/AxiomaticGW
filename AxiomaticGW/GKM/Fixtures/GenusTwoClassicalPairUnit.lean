/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalAncestors
public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalPairGeometry
public import AxiomaticGW.GKM.Fixtures.GenusTwoPairHodgeMoments
public import AxiomaticGW.GW.Descendants.DegreeZeroComparison

/-! # Two-marked constant-map unit insertions in genus two

The Hodge sector at total cotangent power `d` also occurs at power `d−1` on
the one-marked space. The ratio of the two rational Hodge integrals is
independent of the fixed point. For two unit insertions the tangent poles
cancel and the combined function has a polynomial representative on each surface.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GenusTwoClassicalPairUnit
open EquivariantCoefficients GenusTwoPairHodgeMoments
open EllipticClassicalDiagonal (tangent tangent_frame tangent_ne_zero)
open GenusTwoClassicalDivisor (coefficients coefficients_first)
open HodgeDegreeZeroStrataSpecialization (leadingCharacter)
open BlowupQuantumIdempotents (Index)
open HodgeDegreeZeroRegularity
open GenusTwoLocalizationClass (HodgeClasses MarkedBaseChange stable)
open GenusTwoClassicalPairGeometry (CurveGeometry RealizesClass)
open EquivariantCalibrationReplay (request accepted)

/-- Ratio of the two-marked cotangent moment to the one-marked moment in
the same Hodge degree. Outside the four contributing sectors both weights vanish. -/
def oneMarkRatio (a b : ℕ) : ℚ :=
  coefficient a b * match a + b with
    | 2 => 2880 | 3 => 5760 / 7 | 4 => 480 | 5 => 1152 | _ => 0

/-- Every two-marked fixed-point factor is a rational multiple of the
one-marked factor with one less unit of total cotangent degree. -/
theorem weight_eq_one (X : SurfaceTarget) (i : Index X) (a b : ℕ) :
    weight a b (tangent X i 0) (tangent X i 1) =
      (oneMarkRatio a b : Coefficient) * GenusTwoClassicalAncestors.weight X i (a + b - 1) := by
  simp only [weight, oneMarkRatio, Rat.cast_mul]
  generalize a + b = d
  rcases d with _ | _ | _ | _ | _ | _ | d
  all_goals dsimp only [tangentFactor, GenusTwoClassicalAncestors.weight]
  all_goals norm_num <;> field_simp [tangent_ne_zero X i 0, tangent_ne_zero X i 1] <;> ring

/-- Denominator-free expression for the complete torus function with both unit insertions. -/
def polynomial (X : SurfaceTarget) (a b : ℕ) : Polynomial :=
  MvPolynomial.C (coefficient a b) * match a + b with
    | 3 => MvPolynomial.C (9 - (X.blowups : ℚ))
    | 5 => leadingCharacter X
    | _ => 0

/-- Its ordinary value, with both ordered cotangent powers retained. -/
def ordinary (X : SurfaceTarget) (a b : ℕ) : ℚ :=
  if a + b = 3 then coefficient a b * (9 - (X.blowups : ℚ)) else 0

private theorem tangent_sum (X : SurfaceTarget) (d : ℕ) :
    (∑ i : Index X, tangentFactor d (tangent X i 0) (tangent X i 1)) =
      embed (match d with
        | 3 => MvPolynomial.C (9 - (X.blowups : ℚ)) | 5 => leadingCharacter X | _ => 0) := by
  rcases d with _ | _ | _ | _ | _ | _ | d
  case succ.succ.zero =>
    simp only [tangentFactor, ← GenusTwoClassicalCubic.coefficients_cubic, map_zero]
    cases X
    · exact Plane.sum_mixed
    · exact OneBlowup.sum_mixed
    · exact TwoBlowups.sum_mixed
  case succ.succ.succ.zero =>
    have hw (i : Index X) : GenusTwoClassicalAncestors.weight X i 2 =
        (7/5760) * tangentFactor 3 (tangent X i 0) (tangent X i 1) := by
      have h := (weight_eq_one X i 0 3).symm
      norm_num [weight, oneMarkRatio, coefficient] at h
      exact h
    have he := GenusTwoClassicalAncestors.unit_second X
    simp only [GenusTwoClassicalAncestors.value, one_mul, hw, ← Finset.mul_sum] at he
    simp only [embed_C, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_natCast]
    linear_combination (5760 / 7) * he
  case succ.succ.succ.succ.zero =>
    simp only [tangentFactor, ← (tangent_frame X _).1, ← coefficients_first, map_zero]
    cases X
    · exact Plane.sum_lambda1
    · exact OneBlowup.sum_lambda1
    · exact TwoBlowups.sum_lambda1
  case succ.succ.succ.succ.succ.zero =>
    have h (i : Index X) : tangentFactor 5 (tangent X i 0) (tangent X i 1) =
        coefficients X i 0 0 := by
      change tangent X i 0 * tangent X i 1 = _
      rw [← (tangent_frame X i).2]
      cases X
      · exact ((HodgeDegreeZeroFullCoefficientReplay.Plane.coefficients_zero_zero i).trans
          (HodgeDegreeZeroCoefficientReplay.Plane.coefficient00_eq_requestEuler i)).symm
      · exact ((HodgeDegreeZeroFullCoefficientReplay.OneBlowup.coefficients_zero_zero i).trans
          (HodgeDegreeZeroCoefficientReplay.OneBlowup.coefficient00_eq_requestEuler i)).symm
      · exact ((HodgeDegreeZeroFullCoefficientReplay.TwoBlowups.coefficients_zero_zero i).trans
          (HodgeDegreeZeroCoefficientReplay.TwoBlowups.coefficient00_eq_requestEuler i)).symm
    simp only [h]
    cases X <;> simp only [coefficients, leadingCharacter, map_add, map_sub, map_mul,
      map_pow, map_neg, map_zero, embed_X_zero, embed_X_one]
    · exact Plane.sum_constant
    · exact OneBlowup.sum_constant
    · exact TwoBlowups.sum_constant
  all_goals simp only [tangentFactor, Finset.sum_const_zero, map_zero]

/-- The original reduced vertices over all projectors have exactly this character polynomial. -/
theorem sum_eq_polynomial (X : SurfaceTarget) (a b : ℕ) :
    (∑ i : Index X, weight a b (tangent X i 0) (tangent X i 1)) = embed (polynomial X a b) := by
  simp only [weight, polynomial, ← Finset.mul_sum, tangent_sum, map_mul, embed_C]

/-- The two-unit genus-two sum specializes on all three surfaces for all cotangent powers. -/
theorem specializes (X : SurfaceTarget) (a b : ℕ) :
    Specializes (∑ i : Index X, weight a b (tangent X i 0) (tangent X i 1)) (ordinary X a b) := by
  have hz : atZero (leadingCharacter X) = 0 := by
    cases X <;> simp only [leadingCharacter, atZero, map_add, map_sub, map_mul, map_pow,
      map_neg, map_zero, MvPolynomial.eval₂Hom_X', Pi.zero_apply, zero_pow (by decide : 2 ≠ 0),
      mul_zero, sub_zero, add_zero, neg_zero]
  have he : atZero (polynomial X a b) = ordinary X a b := by
    simp only [polynomial, ordinary, map_mul]
    generalize a + b = d
    rcases d with _ | _ | _ | _ | _ | _ | d
    case succ.succ.succ.succ.succ.zero =>
      change _ * atZero (leadingCharacter X) = 0
      rw [hz, mul_zero]
    all_goals first | rfl | simp [atZero]
  rw [← he]
  exact specializes_of_eq_polynomial _ (sum_eq_polynomial X a b)

variable {CQ : StableCurveCohomology ℚ} {PQ : PsiClasses CQ} {IQ : StableCurveIntegration CQ}
    {D : HodgeClasses CQ} {C : StableCurveCohomology Coefficient} {P : PsiClasses C}
    {I : StableCurveIntegration C} (X : SurfaceTarget)
    (Ω : GromovWittenTheory Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (B : MarkedBaseChange PQ IQ P I 2) (R : CurveGeometry PQ IQ D)
    (hclass : RealizesClass X B Ω D)

include R hclass in
/-- With the constant-map class realized, the toric unit at each marking gives the entire
equivariant ancestor as a polynomial in the two characters. -/
theorem ancestor_eq_polynomial (p : Fin 2 → ℕ) :
    Ω.ancestorInvariant P I 2 (Fin 2) (stable 2) 0 p (fun _ ↦ Pi.single (request X).unitIndex 1) =
      embed (polynomial X (p 0) (p 1)) := by
  have hu := (accepted X).unit_eq
  rw [(accepted X).restrictions_eq] at hu
  rw [GenusTwoClassicalPairGeometry.ancestor X B Ω R hclass]
  simpa only [Matrix.mulVec_single_one, hu, Pi.one_apply, one_mul, reduced_eq_weight]
    using sum_eq_polynomial X (p 0) (p 1)

variable {M : StableMapDescendants Ω} {U : UnstableDescendantConventions M I}
    {G : StableMapIntersection U} {T : StableMapStabilization G}

include R hclass in
/-- Ordinary specialization of the actual degree-zero stable-map descendant with two
toric units. Rational-tail comparison transfers the powers to the stable curve. -/
theorem descendant_specializes (K : RationalTailIntersection G T P) (p : Fin 2 → ℕ) :
    Specializes (M.invariant I 2 (Fin 2) (stable 2) 0 p (fun _ ↦ Pi.single (request X).unitIndex 1))
      (ordinary X (p 0) (p 1)) := by
  rw [K.invariant_zero_class, ancestor_eq_polynomial X Ω B R hclass, ← sum_eq_polynomial]
  exact specializes X (p 0) (p 1)

end AxiomaticGW.GKM.GenusTwoClassicalPairUnit
