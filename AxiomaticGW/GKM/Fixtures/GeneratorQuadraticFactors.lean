/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GeneratorGraphProjection
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticContractionFactors

/-! # The order-two graph factors at one chosen generator

The generator projection preserves the signed metric equations. Contracting
an edge with its rational vertex gives the corresponding negative inverse
leg, including the full matrix square at order two.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GeneratorProjection

open Matrix
open SmallQuantumGeneratorComparison (generator)
open BlowupQuantumIdempotents (Direction)

variable (X : SurfaceTarget) (K : Type*) [CommRing K] (d : Direction X)
    {E : ℕ} (hb : generator X d ∈ X.effective.bounded E)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g h : ι → NovikovSeries X.effective K}
    {R : ℕ → Matrix ι ι (NovikovSeries X.effective K)}
    {T : ℕ → ι → NovikovSeries X.effective K}
    (jet : GiventalNovikovJet.Certified X.effective E 2 g h R T)

local notation "ε" => extract X K d
local notation "L" => (Matrix.map (R 1) ε)
local notation "D" => (Matrix.map (R 2) ε - L * L)

include hb jet in
private theorem normalized (i j : ι) : ε (R 0 i j) = if i = j then 1 else 0 := by
  have h₀ := congrFun (congrFun (GiventalNovikovEdge.normalized jet) i) j
  simpa only [Matrix.map_apply, Matrix.one_apply, project_mk,
    apply_ite (project X K d hb), map_one, map_zero] using congrArg (project X K d hb) h₀

variable [Algebra ℚ K]

local notation "J" => factors X K d hb jet

/-- The undecorated vertex keeps both components of the moving metric. -/
theorem vertex_empty (i : ι) (n : ℕ) :
    (J).vertex i n 0 = ε (g i) * ε (h i) ^ n := by
  simp only [factors, GiventalGraphAction.translation_zero, mul_one]

/-- A single kappa insertion gives the linear loop applied to the unit. -/
theorem vertex_kappa (i : ι) (n : ℕ) :
    (J).vertex i n (Finsupp.single 1 1) =
      ε (g i) * ε (h i) ^ n * (∑ j, ε (R 1 i j)) := by
  rw [← translation_two X K d hb jet (by decide)]
  simp only [factors, GiventalGraphAction.translation_single_one]

/-- The constant inverse leg returns the moving insertion unchanged. -/
theorem leg_zero (i : ι) (A : ι → DualNumber K) : (J).leg 0 i A = A i := by
  simp only [factors, normalized X K d hb jet, pow_zero, one_mul, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, (laws X K d hb jet).reciprocal]

/-- The zero-flag edge carries the inverse norm at the second end. -/
theorem edge_zero (i j : ι) : (J).edge 0 0 i j = ε (R 1 i j) * ε (h j) := by
  let H := laws X K d hb jet
  rw [show (J).edge 0 0 i j = _ from GiventalMetricEdge.axis_left H 0 (by decide) i j]
  simp only [GiventalMetricEdge.numerator, Nat.zero_add, Nat.reduceEqDiff, false_and,
    if_false, zero_sub, pow_one, neg_mul, neg_neg, normalized X K d hb jet,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Matrix.map_apply]
  linear_combination ε (h j) * ε (R 1 i j) * H.reciprocal i

private theorem leg_succ (p : ℕ) (i : ι) (A : ι → DualNumber K) :
    (J).leg (p + 1) i A = -(∑ j, (J).edge p 0 i j * ε (g j) * A j) := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [factors, GiventalMetricEdge.axis_right, GiventalMetricEdge.numerator, Nat.add_zero,
    Nat.succ_ne_zero, false_and, if_false, zero_sub, normalized X K d hb jet,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.map_apply]
  linear_combination -ε (h i) * (-1) ^ (p + 1) * ε (R (p + 1) j i) * ε (g j) * A j *
    (laws X K d hb jet).reciprocal j

/-- The first leg acts by the negative linear loop. -/
theorem leg_one (i : ι) (A : ι → DualNumber K) :
    (J).leg 1 i A = -(∑ j, ε (R 1 i j) * A j) := by
  rw [leg_succ X K d hb jet 0]
  simp only [edge_zero, mul_assoc _ (ε (h _)) (ε (g _)), (laws X K d hb jet).reciprocal, mul_one]

include hb jet in
private theorem transport_square (i j : ι) :
    ε (h i) * (∑ k, ε (R 1 k i) * ε (g k) * ε (R 1 k j)) = (L * L) i j := by
  rw [Finset.mul_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have transfer := (J).swap 0 0 (by decide) k i
  rw [edge_zero, edge_zero] at transfer
  rw [← mul_assoc, ← mul_assoc, mul_comm _ (ε (R 1 k i)), transfer, mul_assoc _ (ε (h k)),
    (laws X K d hb jet).reciprocal, mul_one]
  rfl

/-- Retaining one flag gives the quadratic coefficient minus the square
of the linear loop, with the opposite norm raised. -/
theorem edge_one (i j : ι) :
    (J).edge 1 0 i j = D i j * ε (h j) := by
  let H := laws X K d hb jet
  have he := GiventalMetricEdge.interior (g := fun k ↦ ε (g k)) (e := fun k ↦ ε (h k))
    (R := fun n ↦ (R n).map ε) 0 0 i j
  rw [GiventalMetricEdge.axis_left H 1 (by decide)] at he
  simp only [GiventalMetricEdge.numerator, Nat.zero_add, Nat.reduceAdd, Nat.reduceEqDiff,
    false_and, if_false, zero_sub, one_mul, Matrix.map_apply, normalized X K d hb jet,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at he
  change GiventalMetricEdge.edge (fun k ↦ ε (g k)) (fun k ↦ ε (h k))
    (fun n ↦ (R n).map ε) 1 0 i j = (ε (R 2 i j) - (L * L) i j) * ε (h j)
  linear_combination he + ε (h j) * ε (R 2 i j) * H.reciprocal i -
    ε (h j) * transport_square X K d hb jet i j

/-- The second inverse leg is the negative quadratic edge contracted with
the norm at its rational end. -/
theorem leg_two (i : ι) (A : ι → DualNumber K) :
    (J).leg 2 i A = -(∑ j, D i j * A j) := by
  rw [leg_succ X K d hb jet 1]
  simp only [edge_one, mul_assoc _ (ε (h _)) (ε (g _)), (laws X K d hb jet).reciprocal, mul_one]

/-- Weight the two smooth kappa terms by their elliptic top masses.
The collision of the two forgotten markings supplies the remaining half-square. -/
theorem vertex_pair (i : ι) :
    (J).vertex i 1 (Finsupp.single 2 1) + 3 * (J).vertex i 1 (Finsupp.single 1 2) =
      (∑ j, D i j) + 2 * (∑ j, ε (R 1 i j)) ^ 2 := by
  have hgh : ε (g i) * ε (h i) = 1 :=
    (mul_comm ..).trans ((laws X K d hb jet).reciprocal i)
  simp only [factors, pow_one, hgh, one_mul,
    PrimitiveNovikovWindow.QuadraticContraction.translated_pair (3 : DualNumber K) 2 (by ring)]
  rw [translation_two X K d hb jet (by decide), translation_three X K d hb jet le_rfl]

end AxiomaticGW.GKM.GeneratorProjection
