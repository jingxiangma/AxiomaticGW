/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HodgeBoundarySquareRows

/-! # Exhaustion of the formal genus-two one-marked divisor-square graph frame -/

@[expose] public section
namespace AxiomaticGW.GKM.GenusTwoClassicalQuadratic
open HodgeBoundarySquareRows (columns)
open AdmcyclesHodgeStrataCandidates
noncomputable section

/-- Computable kappa vector for the extra κ₂ column. -/
theorem kappaTwoVector : (Finsupp.single 2 1 : ℕ+ →₀ ℕ) =
    DecoratedStableGraph.kappaVector 2 ![0, 1] := by
  have h : (fun j : Fin 2 ↦ (Finsupp.single 2 1 : ℕ+ →₀ ℕ)
      (DecoratedStableGraph.kappaIndex 2 j)) = ![0, 1] := by
    funext j
    fin_cases j
    · exact Finsupp.single_eq_of_ne (by decide)
    · exact Finsupp.single_eq_same
  rw [← h]
  symm
  apply DecoratedStableGraph.kappaVector_truncate
  intro k hk
  apply Finsupp.single_eq_of_ne
  rintro rfl
  norm_num at hk
/-- Representatives in the seventeen-column boundary-square source order. -/
def representative : Fin 17 → DecoratedStableGraph (Fin 1) :=
  ![DecoratedStableGraph.oneVertex 2 (Fin 1) HodgeDegreeOneRealization.stable
    (DecoratedStableGraph.kappaVector 2 ![0, 1]) (fun _ ↦ 0),
    DecoratedStableGraph.toDecoration rawIncidence0Candidate rawIncidence0Valid
      rawGraph21Exponents,
    DecoratedStableGraph.toDecoration rawIncidence0Candidate rawIncidence0Valid
      rawGraph7Exponents,
    DecoratedStableGraph.toDecoration rawIncidence0Candidate rawIncidence0Valid
      rawGraph20Exponents,
    DecoratedStableGraph.toDecoration rawIncidence3Candidate rawIncidence3Valid
      rawGraph27Exponents,
    DecoratedStableGraph.toDecoration rawIncidence3Candidate rawIncidence3Valid
      rawGraph22Exponents,
    DecoratedStableGraph.toDecoration rawIncidence3Candidate rawIncidence3Valid
      rawGraph25Exponents,
    DecoratedStableGraph.toDecoration rawIncidence10Candidate rawIncidence10Valid
      rawGraph29Exponents,
    DecoratedStableGraph.toDecoration rawIncidence3Candidate rawIncidence3Valid
      rawGraph14Exponents,
    DecoratedStableGraph.toDecoration rawIncidence3Candidate rawIncidence3Valid
      rawGraph11Exponents,
    DecoratedStableGraph.toDecoration rawIncidence1Candidate rawIncidence1Valid
      rawGraph17Exponents,
    DecoratedStableGraph.toDecoration rawIncidence1Candidate rawIncidence1Valid
      rawGraph9Exponents,
    DecoratedStableGraph.toDecoration rawIncidence1Candidate rawIncidence1Valid
      rawGraph8Exponents,
    DecoratedStableGraph.toDecoration rawIncidence9Candidate rawIncidence9Valid
      rawGraph28Exponents,
    DecoratedStableGraph.toDecoration rawIncidence8Candidate rawIncidence8Valid
      rawGraph19Exponents,
    DecoratedStableGraph.toDecoration rawIncidence7Candidate rawIncidence7Valid
      rawGraph18Exponents,
    DecoratedStableGraph.toDecoration rawIncidence4Candidate rawIncidence4Valid
      rawGraph12Exponents]

theorem genus (j : Fin 17) : (representative j).graph.totalGenus = 2 := by
  fin_cases j <;> decide +kernel

theorem columns_eq (j : Fin 17) : TautologicalStratum.mk (representative j) (genus j) =
    columns j := by
  fin_cases j
  · change TautologicalStratum.oneVertex 2 _ _ _ _ =
      TautologicalStratum.kappaGenerator 2 _ _ _
    rw [TautologicalStratum.kappaGenerator, kappaTwoVector]
  all_goals rfl

/-- The original full-stable monomial columns are pairwise distinct as decorated
graphs with the external label fixed. -/
theorem columns_injective : Function.Injective columns := by
  simp only [Function.Injective, columns, TautologicalStratum.kappaGenerator,
    TautologicalStratum.oneVertex,
    kappaTwoVector, rawGraph21, rawGraph7, rawGraph20, rawGraph27, rawGraph22, rawGraph25,
    rawGraph29, rawGraph14, rawGraph11, rawGraph17, rawGraph9, rawGraph8, rawGraph28,
    rawGraph19, rawGraph18, rawGraph12,
    DecoratedStableGraph.toDecoration_eq_mk]
  decide +kernel

theorem columns_codimension : ∀ j, (columns j).codimension = 2 := by
  simp only [columns, TautologicalStratum.kappaGenerator,
    TautologicalStratum.oneVertex,
    kappaTwoVector, rawGraph21, rawGraph7, rawGraph20, rawGraph27, rawGraph22, rawGraph25,
    rawGraph29, rawGraph14, rawGraph11, rawGraph17, rawGraph9, rawGraph8, rawGraph28,
    rawGraph19, rawGraph18, rawGraph12,
    DecoratedStableGraph.toDecoration_eq_mk]
  decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 5000000 in
-- Kernel reduction enumerates all stable decorated graphs through two edges.
/-- The project’s complete graph enumerator gives exactly these seventeen
codimension-two classes, including the κ₂ corolla. -/
theorem complete_frame : Finset.univ.image columns =
    (TautologicalStratum.boundedStrata (Fin 1) 2 2).filter (fun x ↦ x.codimension = 2) := by
  have count : ((TautologicalStratum.boundedStrata (Fin 1) 2 2).filter
      (fun x ↦ x.codimension = 2)).card = 17 := by
    simp only [TautologicalStratum.boundedStrata, TautologicalStratum.strataAtSize_eq_semantic,
      StableGraphCode.validCandidates_eq_standard, StableGraphCode.standardCandidates,
      DecoratedStableGraph.decorations_eq_standard, DecoratedStableGraph.toDecoration_eq_mk]
    decide +kernel
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨(TautologicalStratum.mem_boundedStrata _ _ _ _).2
      (columns_codimension j).le, columns_codimension j⟩
  · rw [count, Finset.card_image_of_injective _ columns_injective,
      Finset.card_univ, Fintype.card_fin]

end
end AxiomaticGW.GKM.GenusTwoClassicalQuadratic
