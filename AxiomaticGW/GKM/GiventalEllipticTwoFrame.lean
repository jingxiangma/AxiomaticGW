/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNodeFactorization
public import AxiomaticGW.Tautological.KappaRealization
public import AxiomaticGW.Tautological.WDVV

/-! # Boundary and cotangent strata of the twice-marked elliptic curve

These six labelled graph classes exhaust codimensions zero and one. They
are precisely the possible contributors on a one-dimensional normalization.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticTwoFrame
open TautologicalStratum GiventalNodeFactorization

theorem stable : StableArity 1 (Fin 2) := by norm_num [StableArity]
theorem handleStable : StableArity 1 (Option (Fin 0)) := by norm_num [StableArity]

/-- The separating divisor carries both marked points on the rational tail. -/
def tail := (bridge handleStable StableArity.zero_option_fin_two).stratum.relabel
  (finSumFinEquiv : Fin 0 ⊕ Fin 2 ≃ Fin 2)

/-- The raw irreducible divisor carries two ordered flags on its rational normalization. -/
def irreducible := (loop (StableArity.double_option_iff.mpr stable)).stratum

/-- The node flags are labels zero and one. The original markings are labels two and three. -/
def labels : Fin 4 ≃ Option (Option (Fin 2)) :=
  (finSuccEquiv 3).trans (finSuccEquiv 2).optionCongr

abbrev psi (s : Fin 2) := oneVertex 1 (Fin 2) stable 0 (Pi.single s 1)

private def column : Fin 6 → TautologicalStratum 1 (Fin 2) :=
  ![fundamental 1 _ stable, kappaGenerator 1 _ stable 1, psi 0, psi 1, irreducible, tail]

private def leg (x : TautologicalStratum 1 (Fin 2)) : ℕ :=
  Quotient.liftOn x (fun G ↦ G.1.legPsiPower 0) fun _ _ ⟨e⟩ ↦ (e.legPsiPower_comm 0).symm

private def signature (x : TautologicalStratum 1 (Fin 2)) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (x.codimension, x.edgeCount, x.vertexCount, leg x,
    Quotient.liftOn x (fun G ↦ G.1.legPsiPower 1) fun _ _ ⟨e⟩ ↦ (e.legPsiPower_comm 1).symm)

private theorem signatures (i : Fin 6) :
    signature (column i) = (![ (0,0,1,0,0), (1,0,1,0,0), (1,0,1,1,0),
      (1,0,1,0,1), (1,1,1,0,0), (1,1,2,0,0)] : Fin 6 → ℕ × ℕ × ℕ × ℕ × ℕ) i := by
  fin_cases i <;> first | decide +kernel | (
    change ((kappaGenerator 1 _ stable 1).codimension, _, _, _, _) = _
    rw [kappaGenerator_codimension]
    rfl)

private theorem injective_column : Function.Injective column := by
  intro i j hij
  have h := congrArg signature hij
  rw [signatures, signatures] at h
  exact (by decide +kernel : Function.Injective
    (![ (0,0,1,0,0), (1,0,1,0,0), (1,0,1,1,0), (1,0,1,0,1), (1,1,1,0,0),
      (1,1,2,0,0)] : Fin 6 → ℕ × ℕ × ℕ × ℕ × ℕ)) h

set_option maxRecDepth 10000 in
private theorem bounded_card : (boundedStrata (Fin 2) 1 1).card = 6 := by
  simp only [boundedStrata, strataAtSize_eq_semantic, StableGraphCode.validCandidates_eq_standard,
    StableGraphCode.standardCandidates, DecoratedStableGraph.decorations_eq_standard,
    DecoratedStableGraph.toDecoration_eq_mk]
  decide +kernel

private theorem frame : Finset.univ.image column = boundedStrata (Fin 2) 1 1 := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    apply (mem_boundedStrata ..).mpr
    change (signature (column i)).1 ≤ 1
    rw [signatures]
    fin_cases i <;> decide
  · rw [bounded_card, Finset.card_image_of_injective _ injective_column, Finset.card_univ]
    decide

/-- Expand the entire finite frame while keeping the two external cotangent legs separate. -/
theorem sum_frame {A : Type*} [AddCommMonoid A] (f : TautologicalStratum 1 (Fin 2) → A) :
    ∑ x ∈ boundedStrata (Fin 2) 1 1, f x =
      f (fundamental 1 _ stable) + f (kappaGenerator 1 _ stable 1) +
      (f (psi 0) + f (psi 1)) + f irreducible + f tail := by
  rw [← frame, Finset.sum_image (fun i _ j _ h ↦ injective_column h)]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change f (fundamental 1 _ stable) + (f (kappaGenerator 1 _ stable 1) +
    (f (psi 0) + (f (psi 1) + (f irreducible + f tail)))) = _
  ac_rfl

end AxiomaticGW.GKM.GiventalEllipticTwoFrame
