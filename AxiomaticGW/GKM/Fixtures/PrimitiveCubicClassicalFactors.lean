/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicComparison
import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoFactors

/-! # Classical factors of the primitive cubic packet

Taking the zero curve coefficient commutes with each graph factor.
The Bernoulli loop determines the translation by the flat-unit equation,
and the input to a surface leg specializes to the corresponding toric column.
In particular, at zero curve class an edge cannot change its projector.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicClassicalFactors

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open PrimitiveNovikovWindow
open BlowupQuantumIdempotents (Index)
open GiventalNovikovClassical
open GiventalNovikovGraphAction (factors)
open GiventalGraphAction (kappaDegree)
open GiventalNovikovJet (cubicLoop cubicTranslation)
open ClassicalBernoulliLoop (certifiedJet)

variable (X : SurfaceTarget)

local notation "J" => factors (certified_three X)
local notation "B" => GiventalGraphAction.factors (certifiedJet X 3)
local notation "π" => zeroCoeff X.effective (K := Coefficient) (bound X)
local notation "R" => cubicLoop X.effective (seriesLoop X) (quadraticSeries X) (cubicSeries X)
local notation "Tr" =>
  cubicTranslation X.effective (seriesLoop X) (quadraticSeries X) (cubicSeries X)

private theorem metric (i : Index X) :
    seriesNorm X i 0 = ((request X).euler i)⁻¹ := by
  rw [seriesNorm, representative_zero]
  change ((SemisimpleCalibration.presentation X).request.euler i)⁻¹ = _
  rw [SemisimpleCalibration.request_eq]

private theorem inverseMetric (i : Index X) :
    seriesInverseNorm X i 0 = (request X).euler i :=
  congrFun (euler_classical X) i

/-- Specialization of an ordered edge uses exactly one loop order beyond
the sum of the cotangent powers on its two branches. -/
theorem edge (p q : ℕ) (hd : p + q + 1 ≤ 3) (i j : Index X) :
    π ((J).edge p q i j) = (B).edge p q i j := by
  refine Eq.trans ?_ (GiventalEdge.of_agree (e := (request X).euler) p q
    (fun n hn ↦ loop_classical_three X n (hn.trans hd)) i j)
  simp only [factors, GiventalNovikovEdge.edge, GiventalMetricEdge.edge,
    GiventalMetricEdge.numerator, GiventalEdge.edge, GiventalEdge.numerator, Matrix.map_apply,
    map_sum, map_mul, map_sub, map_pow, map_neg, map_one, apply_ite, map_zero,
    zeroCoeff_project, metric, inverseMetric]

/-- The diagonal classical loop prevents an edge between distinct projectors. -/
theorem edge_zero (p q : ℕ) (hd : p + q + 1 ≤ 3) (i j : Index X) (hij : i ≠ j) :
    π ((J).edge p q i j) = 0 := by
  rw [edge X p q hd, UnmarkedGenusTwoFactors.edge_eq X p q (by omega), if_neg hij]

/-- The classical leg carries the submitted flat basis vector through the
toric restriction matrix before applying the inverse loop. -/
theorem leg (p : ℕ) (hp : p ≤ 3) (i j : Index X) :
    π ((J).leg p i (forwardSeries X *ᵥ Pi.single j 1)) =
      (B).leg p i ((request X).restrictions.col j) := by
  have he (k : Index X) : forwardSeries X k j 0 = (request X).restrictions k j :=
    congrFun (congrFun (forward_classical X) k) j
  have hr (k : Index X) : R p k i 0 =
      GiventalJet.matrixCoeff (ClassicalBernoulliLoop.matrix X) p k i :=
    congrFun (congrFun (loop_classical_three X p hp) k) i
  rw [mulVec_single_one]
  simp only [factors, GiventalGraphAction.factors, GiventalGraphAction.leg,
    GiventalNovikovEdge.inverseLeg, col_apply, map_sum, map_mul, map_pow, map_neg, map_one,
    zeroCoeff_project, metric, inverseMetric, he, hr]

private theorem translation (m : ℕ) (hm : m ≤ 4) :
    (fun i ↦ Tr m i 0) = GiventalJet.vectorCoeff (ClassicalBernoulliLoop.translation X) m := by
  have c := (certified_three X).classical X.effective
  rw [euler_classical] at c
  have a : GiventalJet.Certified 3 (request X).euler
      (GiventalJet.matrixCoeff (ClassicalBernoulliLoop.matrix X)) (fun n i ↦ Tr n i 0) :=
    c.of_agree (fun n hn ↦ (loop_classical_three X n hn).symm) (fun _ _ ↦ rfl)
  exact a.translation_unique (certifiedJet X 3) ⟨m, by omega⟩

/-- The vertex includes every translated kappa term through degree three,
including the factorials of the forgotten markings. -/
theorem vertex (i : Index X) (g : ℕ) (κ : ℕ+ →₀ ℕ) (hκ : kappaDegree κ ≤ 3) :
    π ((J).vertex i g κ) = (B).vertex i g κ := by
  have ht := GiventalGraphAction.translation_congr (T := fun n i ↦ Tr n i 0)
    (U := GiventalJet.vectorCoeff (ClassicalBernoulliLoop.translation X)) i κ
    (fun m hm ↦ translation X m (by omega))
  simp only [factors, GiventalGraphAction.factors, map_mul, map_pow, zeroCoeff_project,
    metric, inverseMetric, ← ht]
  simp only [GiventalGraphAction.translation, map_sum, map_mul, map_prod, map_natCast,
    RingHom.map_rat_algebraMap, zeroCoeff_project]

end AxiomaticGW.GKM.PrimitiveCubicClassicalFactors
