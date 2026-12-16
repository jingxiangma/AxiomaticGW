/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticContractionData
public import AxiomaticGW.GKM.GiventalNovikovDivisorWeights
public import AxiomaticGW.GKM.GiventalUnitTranslation
public import AxiomaticGW.GKM.GiventalQuadraticTranslation

/-! # Order-two factors in the full Novikov quotient

The finite-energy coefficient ring has nilpotents. All cancellations
below use metric reciprocity and the symplectic equations in this ring.
The quadratic flag, contracted with the opposite vertex norm, is the
negative of the degree-two inverse leg.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.SurfaceQuadratic

open EquivariantCoefficients Matrix GiventalNovikovEdge
open GiventalNovikovGraphAction (factors)
open BlowupQuantumIdempotents (Index)
open PrimitiveNovikovWindow.QuadraticContraction (translated_pair)

variable (X : SurfaceTarget) {E : ℕ}
    {g h : Index X → NovikovSeries X.effective Coefficient}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (jet : GiventalNovikovJet.Certified X.effective E 2 g h R T)

/-- Use rational automorphism weights in the retained energy quotient. -/
local instance quadraticContractionRat : Algebra ℚ (Coefficients X.effective Coefficient E) :=
  rationalAlgebra X.effective Coefficient E

namespace QuadraticContraction

local notation "π" => project X.effective E
local notation "J" => factors jet
local notation "L" => projectedLoop X E R
local notation "C" => projectedCorrection X E R

include jet

/-- Reciprocity still holds after projection to the nonreduced coefficient ring. -/
theorem reciprocal (i : Index X) : π (h i) * π (g i) = 1 :=
  (laws jet).reciprocal i

private theorem transfer (i j : Index X) :
    π (h i) * L j i = π (h j) * L i j := by
  have h := GiventalNodeFactorization.bivector_symmetric jet (by decide) i j
  simp only [GiventalNodeFactorization.bivector, map_mul] at h
  exact h

/-- Orient the leading flag toward the vertex supplying the cancelling norm. -/
theorem edge_zero (i j : Index X) :
    (J).edge 0 0 i j = L i j * π (h j) := by
  rw [GiventalNodeFactorization.edge_eq_bivector, GiventalNodeFactorization.bivector,
    map_mul, mul_comm (L i j)]
  exact transfer X jet i j

private theorem transport_square (i j : Index X) :
    π (h i) * (∑ k, L k i * π (g k) * L k j) =
      (L * L) i j := by
  rw [Finset.mul_sum, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_assoc, ← mul_assoc, transfer X jet, mul_right_comm _ (L i k) _,
    reciprocal X jet, one_mul]

/-- On the first flag axis, subtracting the opposite-axis numerator
from the mixed numerator supplies the full quadratic correction. -/
theorem edge_one (i j : Index X) :
    (J).edge 1 0 i j = C i j * π (h j) := by
  let m := fun k ↦ π (g k)
  let e := fun k ↦ π (h k)
  let M := fun n ↦ (R n).map π
  have he := GiventalMetricEdge.interior (g := m) (e := e) (R := M) 0 0 i j
  have hR : GiventalMetricEdge.Laws 2 m e M := laws jet
  rw [GiventalMetricEdge.axis_left hR 1 (by decide)] at he
  have hz : M 0 = 1 := normalized jet
  have hl : M 1 = L := rfl
  simp only [GiventalMetricEdge.numerator, Nat.zero_add, Nat.reduceAdd, Nat.reduceEqDiff,
    false_and, if_false, zero_sub, one_mul, hz, hl, Matrix.one_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at he
  change GiventalMetricEdge.edge m e M 1 0 i j = _
  have h₀ : e i * m i = 1 := reciprocal X jet i
  have h₁ : e i * (∑ k, L k i * m k * L k j) = (L * L) i j := transport_square X jet i j
  change _ = (M 2 i j - (L * L) i j) * e j
  linear_combination he + e j * M 2 i j * h₀ - e j * h₁

/-- Contracting the first-order flag against a rational tail recovers
the inverse leg of order two, including the matrix-square correction. -/
theorem leg_two (i : Index X) (A : Index X → NovikovSeries X.effective Coefficient) :
    (J).leg 2 i A = -(∑ j, C i j * π (A j)) := by
  have h := GiventalUnitBoundary.rational_tail_power jet 1 i A
  have edge_norm (j) : (J).edge 1 0 i j * (J).vertex j 0 0 = C i j := by
    rw [edge_one]
    simp only [factors, GiventalGraphAction.translation_zero, pow_zero, mul_one,
      mul_assoc, reciprocal X jet]
  simpa only [edge_norm, GiventalNovikovGraphAction.leg_zero] using eq_neg_of_add_eq_zero_left h

/-- The cubic translation is the row sum of the signed quadratic
correction by the flat unit equation, including the full square. -/
theorem translation_three (i : Index X) : π (T 3 i) = ∑ j, C i j := by
  have hT := GiventalUnitTranslation.unit_leg jet 2 le_rfl i
  rw [leg_two X jet, if_neg (by decide), ← sub_eq_add_neg] at hT
  simpa only [Pi.one_apply, map_one, mul_one] using sub_eq_zero.mp hT

/-- The raw masses of κ₂ and κ₁² are respectively one and three.
The merged term adds one more half of the square of the translation. -/
theorem vertex_pair (i : Index X) :
    (J).vertex i 1 (Finsupp.single 2 1) + 3 * (J).vertex i 1 (Finsupp.single 1 2) =
      (∑ j, C i j) + 2 * (∑ j, L i j) ^ 2 := by
  have hg : π (g i) * π (h i) = 1 :=
    (mul_comm ..).trans (reciprocal X jet i)
  simp only [factors, pow_one, hg, one_mul,
    translated_pair (3 : Coefficients X.effective Coefficient E) 2 (by ring)]
  rw [GiventalUnitBoundary.translation_two jet (by decide), translation_three X jet]
  rfl

/-- The translated linear vertex in genus zero or one. -/
theorem vertex_kappa (i : Index X) (n : ℕ) :
    (J).vertex i n (Finsupp.single 1 1) =
      π (g i) * π (h i) ^ n * (∑ j, L i j) := by
  simp only [factors, GiventalGraphAction.translation_single_one,
    GiventalUnitBoundary.translation_two jet (by decide), projectedLoop, Matrix.map_apply]

/-- Undecorated vertex in the moving projector frame. -/
theorem vertex_empty (i : Index X) (n : ℕ) :
    (J).vertex i n 0 = π (g i) * π (h i) ^ n := by
  simp only [factors, GiventalGraphAction.translation_zero, mul_one]

end QuadraticContraction
end AxiomaticGW.GKM.SurfaceQuadratic

namespace AxiomaticGW.GKM.PrimitiveNovikovWindow

open EquivariantCoefficients Matrix GiventalNovikovEdge
open GiventalNovikovGraphAction (factors)
open BlowupQuantumIdempotents (Index)

variable (X : SurfaceTarget)
/-- Rational vertex and symmetry factors use the primitive quotient algebra. -/
local instance primitiveQuadraticContractionFactorsRat : Algebra ℚ (Window X Coefficient) :=
  rationalAlgebra X.effective Coefficient (bound X)

namespace QuadraticContraction

local notation "π" => project X.effective (bound X)
local notation "J" => factors (certified_two X)
local notation "L" => projectedLoop X
local notation "C" => projectedCorrection X

/-- Reciprocity still holds after projection to the nonreduced coefficient ring. -/
theorem reciprocal (i : Index X) : π (seriesInverseNorm X i) * π (seriesNorm X i) = 1 :=
  SurfaceQuadratic.QuadraticContraction.reciprocal X (certified_two X) i

/-- Orient the leading flag toward the vertex supplying the cancelling norm. -/
theorem edge_zero (i j : Index X) :
    (J).edge 0 0 i j = L i j * π (seriesInverseNorm X j) :=
  SurfaceQuadratic.QuadraticContraction.edge_zero X (certified_two X) i j

/-- On the first flag axis, subtracting the opposite-axis numerator
from the mixed numerator supplies the full quadratic correction. -/
theorem edge_one (i j : Index X) :
    (J).edge 1 0 i j = C i j * π (seriesInverseNorm X j) :=
  SurfaceQuadratic.QuadraticContraction.edge_one X (certified_two X) i j

/-- Contracting the first-order flag against a rational tail recovers
the inverse leg of order two, including the matrix-square correction. -/
theorem leg_two (i : Index X) (A : Index X → NovikovSeries X.effective Coefficient) :
    (J).leg 2 i A = -(∑ j, C i j * π (A j)) :=
  SurfaceQuadratic.QuadraticContraction.leg_two X (certified_two X) i A

/-- The raw masses of κ₂ and κ₁² are respectively one and three.
The merged term adds one more half of the square of the translation. -/
theorem vertex_pair (i : Index X) :
    (J).vertex i 1 (Finsupp.single 2 1) + 3 * (J).vertex i 1 (Finsupp.single 1 2) =
      (∑ j, C i j) + 2 * (∑ j, L i j) ^ 2 :=
  SurfaceQuadratic.QuadraticContraction.vertex_pair X (certified_two X) i

/-- The translated linear vertex in genus zero or one. -/
theorem vertex_kappa (i : Index X) (g : ℕ) :
    (J).vertex i g (Finsupp.single 1 1) =
      π (seriesNorm X i) * π (seriesInverseNorm X i) ^ g * (∑ j, L i j) :=
  SurfaceQuadratic.QuadraticContraction.vertex_kappa X (certified_two X) i g

/-- Undecorated vertex in the moving projector frame. -/
theorem vertex_empty (i : Index X) (g : ℕ) :
    (J).vertex i g 0 = π (seriesNorm X i) * π (seriesInverseNorm X i) ^ g :=
  SurfaceQuadratic.QuadraticContraction.vertex_empty X (certified_two X) i g

end QuadraticContraction
end AxiomaticGW.GKM.PrimitiveNovikovWindow
