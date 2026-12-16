/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.MarkedClassicalWeights
public import AxiomaticGW.GKM.Fixtures.HodgeLoopSeparatingProduct
public import AxiomaticGW.GKM.GiventalThreePoint

/-! # The genus-two projector in curve codimensions zero and one

The two raw orders of the separating edge each carry half the contribution
of its single unoriented stratum. The loop instead has a flag involution.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.MarkedProjectorLow

open EquivariantCoefficients EquivariantCalibrationReplay TensorProduct
open AdmcyclesHodgeStrataCandidates
open BlowupQuantumIdempotents (Index)
open TautologicalStratum (boundedStrata mem_boundedStrata fundamental)
open GenusTwoClassicalCubic (profile cubicLog)
open GenusTwoClassicalCubicRows (Profile)
open EllipticClassicalDiagonal (diagonal)
open MarkedClassicalWeights (cubic_weight lift_basis)
open GenusTwoLocalizationClass (stable)
open GenusTwoCotangentBaseChange (Comparison)
open PrimitiveCubicMarkedStrata (projector)
open StrataModule (basis)

local notation "Stratum" => TautologicalStratum 2 (Fin 1)

/-- Distinct divisor strata in the order ψ, κ, loop, separating. -/
def divisors : Fin 4 → Stratum :=
  ![rawGraph1, rawGraph2, rawGraph3, rawGraph4]

theorem degree_one : ∀ j, (divisors j).codimension = 1 := by
  intro j
  fin_cases j
  · exact rawGraph1Codimension
  · exact rawGraph2Codimension
  · exact rawGraph3Codimension
  · exact rawGraph4Codimension

theorem distinct : Function.Injective divisors := by
  simp only [Function.Injective, divisors, rawGraph1, rawGraph2, rawGraph3, rawGraph4,
    DecoratedStableGraph.toDecoration_eq_mk]
  decide +kernel

/-- After identifying the two separating orientations there are four divisors. -/
theorem divisor_frame : Finset.univ.image divisors =
    (boundedStrata (Fin 1) 2 1).filter (fun x ↦ x.codimension = 1) := by
  have count : ((boundedStrata (Fin 1) 2 1).filter (fun x ↦ x.codimension = 1)).card = 4 := by
    simp only [boundedStrata, TautologicalStratum.strataAtSize_eq_semantic,
      StableGraphCode.validCandidates_eq_standard, StableGraphCode.standardCandidates,
      DecoratedStableGraph.decorations_eq_standard, DecoratedStableGraph.toDecoration_eq_mk]
    decide +kernel
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨(mem_boundedStrata ..).mpr (degree_one j).le, degree_one j⟩
  · rw [count, Finset.card_image_of_injective _ distinct, Finset.card_univ, Fintype.card_fin]

private def representatives : Fin 5 → DecoratedStableGraph (Fin 1) :=
  ![DecoratedStableGraph.toDecoration rawIncidence0Candidate rawIncidence0Valid rawGraph0Exponents,
    DecoratedStableGraph.toDecoration rawIncidence0Candidate rawIncidence0Valid rawGraph1Exponents,
    DecoratedStableGraph.toDecoration rawIncidence0Candidate rawIncidence0Valid rawGraph2Exponents,
    DecoratedStableGraph.toDecoration rawIncidence1Candidate rawIncidence1Valid rawGraph3Exponents,
    DecoratedStableGraph.toDecoration rawIncidence2Candidate rawIncidence2Valid rawGraph4Exponents]

private def low : Fin 5 → Profile :=
  ![⟨[(2, 0, 0, 0)], 0, [], 1⟩, ⟨[(2, 0, 0, 0)], 1, [], 1⟩,
    ⟨[(2, 1, 0, 0)], 0, [], 1⟩, ⟨[(1, 0, 0, 0)], 0, [(0, 0)], 2⟩,
    ⟨[(1, 0, 0, 0), (1, 0, 0, 0)], 0, [(0, 0)], 1⟩]

private theorem profiles : ∀ j, profile (representatives j) = low j := by
  simp only [representatives, DecoratedStableGraph.toDecoration_eq_mk]
  decide +kernel

private theorem genus (j : Fin 5) : (representatives j).graph.totalGenus = 2 := by
  fin_cases j <;> decide +kernel

private theorem bound (j : Fin 5) : (representatives j).codimension ≤ 3 := by
  simp only [representatives, DecoratedStableGraph.toDecoration_eq_mk]
  fin_cases j <;> decide +kernel

variable (X : SurfaceTarget) (i : Index X)

local notation "e" => StateSpaceCertificate.Request.euler (request X) i
local notation "b" => diagonal X i

private theorem weights (j : Fin 5) :
    projector X i (TautologicalStratum.mk (representatives j) (genus j)) =
      (![e, -(e*b), e*b, e*b/2, e*b] : Fin 5 → Coefficient) j := by
  have he := (accepted X).euler_ne_zero i
  rw [(accepted X).euler_eq] at he
  rw [cubic_weight X i _ _ (bound j), profiles]
  fin_cases j <;> norm_num [GenusTwoClassicalCubic.weight, low, GenusTwoClassicalCubic.vertex,
    GenusTwoClassicalCubic.leg, GenusTwoClassicalCubic.flag, he] <;> field_simp <;>
    exact Or.inl trivial

/-- The original five ordered columns keep the two separating orientations apart. -/
theorem original (j : Fin 5) :
    GenusTwoClassicalDivisor.weight X (diagonal X) (Pi.single i 1) i j =
      (![-(e*b), e*b, e*b/2, e*b/2, e*b/2] : Fin 5 → Coefficient) j := by
  have hs (q : ℚ) (z : Coefficient) : q • z = (q : Coefficient) * z :=
    ratCast_smul_eq ℚ Coefficient q z
  rw [GenusTwoClassicalDivisor.weight_eq, hs, Pi.single_eq_same]
  fin_cases j <;> norm_num [raw01Degree1Coordinates] <;> ring

variable {CQ : StableCurveCohomology ℚ} {C : StableCurveCohomology Coefficient}
    {PQ : PsiClasses CQ} {IQ : StableCurveIntegration CQ}
    {P : PsiClasses C} {I : StableCurveIntegration C}
    (B : Comparison PQ IQ P I) (Z : StrataRealization CQ 2 (Fin 1))
    (A : StrataRealization C 2 (Fin 1))
    (hA : ∀ x : Stratum, x.codimension ≤ 3 →
      B.lift (1 ⊗ₜ[ℚ] Z.map (basis x)) = A.map (basis x))

include hA

/-- The constant term is the TFT weight on the unique fundamental stratum. -/
theorem constant :
    B.lift (GenusTwoClassicalComparison.component Z.map X i (Pi.single i 1) 0) =
      ∑ x ∈ (boundedStrata (Fin 1) 2 0).filter (fun x ↦ x.codimension = 0),
        projector X i x • A.map (basis x) := by
  have he := (accepted X).euler_ne_zero i
  rw [(accepted X).euler_eq] at he
  have hs : rawGraph0 = fundamental 2 (Fin 1) (stable 1) :=
    GiventalGraphAction.Factors.eq_fundamental_of_codimension_zero _ _ rawGraph0Codimension.le
  have h0 : projector X i rawGraph0 = e := weights X i 0
  rw [Finset.sum_eq_single_of_mem rawGraph0 (Finset.mem_filter.mpr
    ⟨(mem_boundedStrata ..).mpr rawGraph0Codimension.le, rawGraph0Codimension⟩), h0, hs]
  · change B.lift (GenusTwoClassicalDivisor.vertex X 2 i
      ((Pi.single i 1 : Index X → Coefficient) i) ⊗ₜ[ℚ]
      Z.map (basis (fundamental 2 (Fin 1) (stable 1)))) = _
    rw [lift_basis B Z A hA _ (by rw [← hs, rawGraph0Codimension]; decide),
      GenusTwoClassicalDivisor.vertex, Pi.single_eq_same]
    congr 1
    field_simp
  intro y hy hn
  exact (hn ((GiventalGraphAction.Factors.eq_fundamental_of_codimension_zero (stable 1) y
    (Finset.mem_filter.mp hy).2.le).trans hs.symm)).elim

/-- The four divisors include the separating stratum once with the sum
of the two half-weighted entries of the original marked columns. -/
theorem linear :
    B.lift (GenusTwoClassicalDivisor.graph X Z.map (diagonal X) (Pi.single i 1) i) =
      ∑ x ∈ (boundedStrata (Fin 1) 2 1).filter (fun x ↦ x.codimension = 1),
        projector X i x • A.map (basis x) := by
  have h1 : projector X i rawGraph1 = -(e*b) := weights X i 1
  have h2 : projector X i rawGraph2 = e*b := weights X i 2
  have h3 : projector X i rawGraph3 = e*b/2 := weights X i 3
  have h4 : projector X i rawGraph4 = e*b := weights X i 4
  rw [GenusTwoClassicalDivisor.graph, GenusTwoClassicalDivisor.columns_eq, map_sum,
    ← divisor_frame, Finset.sum_image (fun j _ k _ h ↦ distinct h)]
  have hc (j : Fin 5) : (raw01Degree1Columns j).codimension ≤ 3 :=
    (raw_0_1_degree1ColumnsCodimension j).trans_le (by decide)
  simp only [fun j ↦ lift_basis B Z A hA _ (hc j), original]
  rw [Fin.sum_univ_succ, Fin.sum_univ_four, Fin.sum_univ_four]
  change -(e*b) • A.map (basis rawGraph1) + ((e*b) • A.map (basis rawGraph2) +
    (e*b/2) • A.map (basis rawGraph3) + (e*b/2) • A.map (basis rawGraph4) +
    (e*b/2) • A.map (basis rawGraph5)) =
    projector X i rawGraph1 • A.map (basis rawGraph1) +
    projector X i rawGraph2 • A.map (basis rawGraph2) +
    projector X i rawGraph3 • A.map (basis rawGraph3) +
    projector X i rawGraph4 • A.map (basis rawGraph4)
  rw [HodgeLoopSeparatingProduct.rawGraph5_eq_rawGraph4, h1, h2, h3, h4,
    add_assoc _ (_ • A.map (basis rawGraph4)), ← add_smul, add_halves]
  abel

end AxiomaticGW.GKM.MarkedProjectorLow
