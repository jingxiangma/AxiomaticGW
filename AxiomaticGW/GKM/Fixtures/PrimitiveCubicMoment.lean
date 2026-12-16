/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicExpansion
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicLocalization
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicSmooth
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicSplit

/-! # Comparing the first marked genus-two moment at a primitive curve

The two scalar computations have different inputs. Localization uses the
unramified covers in the fan. The infinitesimal action uses the moving
handle and insertion, the translation at an extra marking, the inverse
leg, the separating elliptic pair and the odd diagonal graph response.
Agreement on either the surface basis or the fixed projectors determines
the cubic matrix in one direction. Applying this test to a geometric
theory requires the identification of its integral with these expressions.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicMoment

open EquivariantCoefficients EquivariantCalibrationReplay RelationCertificate
open BlowupQuantumIdempotents (Index Direction)
open PrimitiveQuadraticLoop (Mat quadratic)
open PrimitiveCubicConnection (variation ClassicalPart Equation)
open PrimitiveCubicExpansion (motion motion_eq pureEntry pure_off pure_diagonal)
open PrimitiveCubicResponse (pairing response)
open GenusTwoClassicalCubicRows (columns cubic)
open GenusTwoClassicalCubic (cubicLog)
open Matrix

variable (X : SurfaceTarget) (d : Direction X)
    (ev : StrataModule 2 (Fin 1) →ₗ[ℚ] ℚ) (Y : Mat X)

/-- The extra marking of order `m + 2`, the inverse leg of order `m + 1`
and the divided difference on the two elliptic components. The original
mark carries one cotangent power in each of the three terms. -/
def insertion (a : Index X → Coefficient) (i j : Index X) (m : Fin 3) : Coefficient :=
  a i * PrimitiveCubicSmooth.pair X i (m.val + 2) -
    a j * PrimitiveCubicSmooth.single X i (m.val + 2) +
    a i * (request X).euler j * PrimitiveCubicSplit.value X i j m

/-- First variation in the chosen primitive direction with the two fixed
colours distinct. Equal colours are handled by the separate diagonal sum. -/
def mixed (a : Index X → Coefficient) (i j : Index X) : Coefficient :=
  if i = j then 0 else ∑ m, pureEntry X d Y m i j * insertion X a i j m

/-- The infinitesimal action on a marked insertion given by its restrictions.
Only one positive coefficient survives in the square-zero ring. -/
def predicted (a : Index X → Coefficient) : Coefficient :=
  ∑ i, ((motion X d a i * PrimitiveCubicSmooth.single X i 1 + ∑ j, mixed X d Y a i j) +
    a i * (pairing X ev i (cubicLog X i + pureEntry X d Y 2 i i) -
      pairing X ev i (cubicLog X i)))

theorem insertion_eq (a : Index X → Coefficient) (i j : Index X) (m : Fin 3) :
    insertion X a i j m = PrimitiveCubicBackground.test X a i j m := by
  let k : Fin 5 := ⟨m.val + 2, by omega⟩
  have hp := PrimitiveCubicSmooth.pair_eq X i k
  have hs := PrimitiveCubicSmooth.single_eq X i k
  dsimp only [k] at hp hs
  rw [insertion, hp, hs, PrimitiveCubicSplit.value_eq, PrimitiveCubicBackground.test]
  ring

variable (hY : ClassicalPart X 3 Y) (hQ : Equation X (quadratic X) Y)

include hY hQ in
private theorem mixed_eq (a : Index X → Coefficient) (i j : Index X) :
    mixed X d Y a i j =
      ∑ m : Fin 3, PrimitiveTaylorTranslation.offDiagonal X d (m.val + 1) i j *
        PrimitiveCubicBackground.test X a i j m := by
  by_cases hij : i = j
  · subst j
    simp only [mixed, if_true, PrimitiveTaylorTranslation.offDiagonal, zero_mul,
      Finset.sum_const_zero]
  simp only [mixed, if_neg hij, pure_off X d Y hY hQ _ i j hij, insertion_eq]

include hY hQ in
/-- Once the mixed terms have been evaluated, only the diagonal displacement
survives. This calculation does not assume a fourth loop coefficient. -/
theorem residual (a : Index X → Coefficient) :
    predicted X d ev Y a = ∑ i, a i * response X ev Y d i := by
  have hs (i : Index X) : PrimitiveCubicSmooth.single X i 1 =
      GenusTwoClassicalAncestors.weight X i 1 := PrimitiveCubicSmooth.single_eq X i 1
  rw [predicted, Finset.sum_add_distrib]
  simp only [motion_eq, hs, mixed_eq X d Y hY hQ, pure_diagonal]
  change PrimitiveCubicBackground.value X d a + _ = _
  rw [PrimitiveCubicBackground.vanishes, zero_add]
  rfl

variable (h : ev (interpret columns cubic) = 1 / 24)

include h hY hQ in
/-- Equality on the fixed-point projectors characterizes the cubic coefficient
of this direction, including the diagonal entries invisible to the metric test. -/
theorem projector_iff :
    PrimitiveCubicTransport.cubic X d = variation X d Y ↔
      ∀ i, predicted X d ev Y (Pi.single i 1) =
        PrimitiveCubicLocalization.value X d (Pi.single i 1) := by
  rw [PrimitiveCubicResponse.variation_iff X ev h Y hY hQ]
  simp only [residual X d ev Y hY hQ, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, PrimitiveCubicLocalization.vanishes]

include h hY hQ in
/-- The same characterization on the original surface basis. The inverse
restriction matrix is essential when the point projectors are localized. -/
theorem basis_iff :
    PrimitiveCubicTransport.cubic X d = variation X d Y ↔
      ∀ j, predicted X d ev Y ((request X).restrictions.col j) =
        PrimitiveCubicLocalization.value X d ((request X).restrictions.col j) := by
  rw [PrimitiveCubicResponse.variation_iff X ev h Y hY hQ]
  simp only [residual X d ev Y hY hQ, PrimitiveCubicLocalization.vanishes]
  constructor
  · intro hz j
    simp only [hz, mul_zero, Finset.sum_const_zero]
  intro hz
  have he : vecMul (response X ev Y d) (request X).restrictions = 0 := by
    funext j
    simpa only [vecMul, dotProduct, col_apply, mul_comm, Pi.zero_apply] using hz j
  have hi := (accepted X).restrictions_inverse
  rw [(accepted X).restrictions_eq] at hi
  have hv := congrArg (fun v ↦ vecMul v (tables X).inverse) he
  simp only [vecMul_vecMul, hi, vecMul_one, zero_vecMul] at hv
  exact fun i ↦ congrFun hv i

/-- For the constructed loop all diagonal displacements vanish. The marked
moment then agrees with the independent localization sum for every state,
even before choosing a realization of the diagonal graph. -/
theorem candidate (a : Index X → Coefficient) :
    predicted X d ev (PrimitiveCubicLoop.cubic X) a =
      PrimitiveCubicLocalization.value X d a := by
  rw [residual X d ev _ (PrimitiveCubicConnection.cubic_classical X)
    (PrimitiveCubicConnection.cubic_equation X), PrimitiveCubicLocalization.vanishes]
  simp only [response, PrimitiveCubicConnection.cubic_variation,
    PrimitiveCubicTransport.cubic_diagonal, add_zero, sub_self, mul_zero, Finset.sum_const_zero]

/-- Pole cancellation is a statement about the complete expression. -/
theorem specializes (a : Index X → Coefficient) :
    Specializes (predicted X d ev (PrimitiveCubicLoop.cubic X) a) 0 := by
  rw [candidate, PrimitiveCubicLocalization.vanishes]
  simpa only [map_zero] using specializes_of_eq_polynomial 0 rfl

end AxiomaticGW.GKM.PrimitiveCubicMoment
