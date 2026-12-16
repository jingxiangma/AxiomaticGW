/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairSupport

/-! # Automorphism denominators for the two-marked supports in class 2E on F₁

The incidence records distinct endpoints for every cover. Thus the
permutations of vertices and edges already determine the flag bijections.
Parallel edges are distinct entries even when their endpoints agree.
Each cover contributes its degree independently to the deck group order.
-/

@[expose] public section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open SingleCoverInventory (Incidence)

/-- Transport a cover of a wall along a vertex permutation. Check that the
source record uses distinct, increasing vertex indices in range, then
restore that ordering in the new numbering and retain the degree. -/
def renumberCover {v : ℕ} (σ : Equiv.Perm (Fin v)) (e : ℕ × ℕ × ℕ) :
    Option (ℕ × ℕ × ℕ) :=
  if h : e.1 < e.2.1 ∧ e.2.1 < v then
    some (edge σ ⟨e.1, h.1.trans h.2⟩ ⟨e.2.1, h.2⟩ e.2.2)
  else none

/-- Pairs of permutations preserving genus, fixed image, every numbered
marking, the two incident vertices of each edge and its covering degree. -/
def graphSymmetries (row : Incidence) :
    Finset (Equiv.Perm (Fin row.1.length) × Equiv.Perm (Fin row.2.length)) :=
  Finset.univ.filter fun (σ, τ) ↦
    (∀ k, row.1.get (σ k) = row.1.get k) ∧
    ∀ k, renumberCover σ (row.2.get k) = some (row.2.get (τ k))

/-- The localization denominator for a fixed support in exchange format. -/
def symmetryOf (row : Incidence) : ℕ :=
  (graphSymmetries row).card * (row.2.map (·.2.2)).prod

/-- The denominator read directly from the incidence at this address. -/
def symmetry (r : Bool) (i : Fin 20) : ℕ := symmetryOf (incidence r i)

/-- An unmarked pair of leaves and a pair of parallel edges each allow a
swap. Only the double covers have nontrivial deck transformations. -/
theorem symmetry_factors (r : Bool) (i : Fin 20) :
    (graphSymmetries (incidence r i)).card = (if i = 13 ∨ 18 ≤ i.val then 2 else 1) ∧
    ((incidence r i).2.map (·.2.2)).prod = (if i.val < 4 then 2 else 1) := by
  revert r i
  decide +kernel

/-- Full denominators of the forty ordered supports. -/
theorem symmetry_eq (r : Bool) (i : Fin 20) :
    symmetry r i = if i.val < 4 ∨ i = 13 ∨ 18 ≤ i.val then 2 else 1 := by
  rw [symmetry, symmetryOf, (symmetry_factors r i).1, (symmetry_factors r i).2]
  revert i
  decide +kernel

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked
