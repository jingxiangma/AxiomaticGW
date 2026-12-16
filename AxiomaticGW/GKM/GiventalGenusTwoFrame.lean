/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGenusTwoHandle
public import AxiomaticGW.GKM.GiventalEllipticTwoFrame
public import AxiomaticGW.GKM.GiventalGenusTwoRelations

/-! # Unmarked genus-two strata on a boundary normalization

Both boundary sources have dimension two. Their input frame consists
of the fundamental class, three divisors and the eight raw admcycles
columns. The two elliptic components of the separating divisor can
be interchanged, and the two flags of the loop are ordered.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoBoundary

open TautologicalStratum GiventalNodeFactorization AdmcyclesGenusTwo
open GiventalEllipticTwoFrame (handleStable)

/-- Standard unmarked stratum. -/
abbrev unit := fundamental 2 (Fin 0) (GiventalGenusTwoHandle.stable _)

/-- Positive κ₁ on the smooth vertex. -/
abbrev kappa := kappaGenerator 2 (Fin 0) (GiventalGenusTwoHandle.stable _) 1

/-- The raw irreducible divisor with both branches labelled. -/
def irr := (loop (GiventalGenusTwoHandle.flagsStable (Fin 0))).stratum

/-- The ordered pushforward from two elliptic components. -/
def sep := (bridge handleStable handleStable).stratum.relabel
  (finSumFinEquiv : Fin 0 ⊕ Fin 0 ≃ Fin 0)

/-- The lower-degree part of the frame. -/
def lower : Fin 4 → TautologicalStratum 2 (Fin 0) := ![unit, kappa, irr, sep]

private def signature (x : TautologicalStratum 2 (Fin 0)) :=
  (x.codimension, x.edgeCount, x.vertexCount)

private theorem signatures (i : Fin 4) :
    signature (lower i) = (![(0,0,1), (1,0,1), (1,1,1), (1,1,2)] : Fin 4 → ℕ × ℕ × ℕ) i := by
  fin_cases i <;> first | decide +kernel | (
    change ((kappaGenerator 2 _ (GiventalGenusTwoHandle.stable _) 1).codimension, _, _) = _
    rw [kappaGenerator_codimension]
    rfl)

theorem lower_injective : Function.Injective lower := by
  intro i j e
  have h := congrArg signature e
  rw [signatures, signatures] at h
  exact (by decide +kernel : Function.Injective
    (![(0,0,1), (1,0,1), (1,1,1), (1,1,2)] : Fin 4 → ℕ × ℕ × ℕ)) h

set_option maxRecDepth 10000 in
private theorem lower_card : (boundedStrata (Fin 0) 2 1).card = 4 := by
  simp only [boundedStrata, strataAtSize_eq_semantic, StableGraphCode.validCandidates_eq_standard,
    StableGraphCode.standardCandidates, DecoratedStableGraph.decorations_eq_standard,
    DecoratedStableGraph.toDecoration_eq_mk]
  decide +kernel

theorem lower_complete : Finset.univ.image lower = boundedStrata (Fin 0) 2 1 := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    apply (mem_boundedStrata ..).mpr
    change (signature (lower i)).1 ≤ 1
    rw [signatures]
    fin_cases i <;> decide
  · rw [lower_card, Finset.card_image_of_injective _ lower_injective, Finset.card_univ]
    decide

/-- The exact input sum through the dimension of either boundary source. -/
theorem sum_frame {A : Type*} [AddCommMonoid A] (f : TautologicalStratum 2 (Fin 0) → A) :
    ∑ x ∈ boundedStrata (Fin 0) 2 2, f x =
      (f unit + f kappa + f irr + f sep) + ∑ i, f (columns i) := by
  have h : (boundedStrata (Fin 0) 2 2).filter (fun x ↦ x.codimension ≠ 2) =
      boundedStrata (Fin 0) 2 1 := by
    ext x
    rw [Finset.mem_filter, mem_boundedStrata, mem_boundedStrata]
    omega
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun x ↦ x.codimension = 2),
    ← columns_eq_exactCorpus, h, ← lower_complete,
    Finset.sum_image (fun i _ j _ e ↦ columns_injective e),
    Finset.sum_image (fun i _ j _ e ↦ lower_injective e), add_comm]
  congr 1
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, add_assoc]
  rfl

end AxiomaticGW.GKM.GiventalGenusTwoBoundary
