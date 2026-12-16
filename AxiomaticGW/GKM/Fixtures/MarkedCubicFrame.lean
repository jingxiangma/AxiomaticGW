/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.MarkedCubicColumns
public import AxiomaticGW.GKM.Fixtures.MarkedCubicCount
public import AxiomaticGW.GKM.Fixtures.MarkedCubicExcess

/-! # Exhaustion by the cubic packet and vanishing of the omitted strata

The 49 raw columns and 13 dimension excesses are disjoint in the formal
decorated quotient. Any weighted sum in a compatible realization therefore
reduces to the original 49 entries, with no change in symmetry factors.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.MarkedCubicFrame

open GenusTwoClassicalCubicRows (columns representative)
open GenusTwoClassicalCubic (columns_eq)
open TautologicalStratum (boundedStrata mem_boundedStrata)
open StrataModule (basis)

theorem excess_injective : Function.Injective excess := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem disjoint : Disjoint (Finset.univ.image columns) (Finset.univ.image excess) := by
  have h : ∀ j i, columns j ≠ excess i := by
    simp only [← columns_eq, representative, DecoratedStableGraph.toDecoration_eq_mk]
    decide +kernel
  refine Finset.disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
  exact h j i hi.symm

/-- The two disjoint groups of columns exhaust all formal cubic strata. -/
theorem complete_frame :
    Finset.univ.image columns ∪ Finset.univ.image excess =
      (boundedStrata (Fin 1) 2 3).filter (fun x ↦ x.codimension = 3) := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    have h : x.codimension = 3 := by
      rcases Finset.mem_union.mp hx with h | h
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
        exact columns_codimension j
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
        exact excess_codimension i
    exact Finset.mem_filter.mpr ⟨(mem_boundedStrata ..).mpr h.le, h⟩
  · rw [Finset.card_union_of_disjoint disjoint,
      Finset.card_image_of_injective _ columns_injective,
      Finset.card_image_of_injective _ excess_injective, Finset.card_univ, Finset.card_univ,
      Fintype.card_sum, Fintype.card_prod]
    exact cubic_bound

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C}
    {A : ∀ g S, [Fintype S] → StrataRealization C g S}
    {U : ForgetfulPushforward C I} {S : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}

attribute [local instance] strataRealizationModule

/-- In cohomology the weighted formal sum equals the weighted original packet. -/
theorem sum_eq (L : GiventalKappaRealization.Laws A U S N P)
    (w : TautologicalStratum 2 (Fin 1) → K) :
    (∑ x ∈ (boundedStrata (Fin 1) 2 3).filter (fun x ↦ x.codimension = 3),
      w x • (A 2 (Fin 1)).map (basis x)) =
    ∑ j, w (columns j) • (A 2 (Fin 1)).map (basis (columns j)) := by
  rw [← complete_frame, Finset.sum_union disjoint,
    Finset.sum_image (fun i _ j _ h ↦ columns_injective h),
    Finset.sum_image (fun i _ j _ h ↦ excess_injective h)]
  simp only [excess_zero L, smul_zero, Finset.sum_const_zero, add_zero]

end AxiomaticGW.GKM.MarkedCubicFrame
