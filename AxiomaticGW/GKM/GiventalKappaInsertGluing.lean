/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalKappaInsert
public import AxiomaticGW.Tautological.BasicStrata
public import AxiomaticGW.Tautological.SeparatingGluing

/-! # A distinguished kappa insertion through gluing

The vertex set of a separating gluing is the disjoint sum of the component
vertex sets. Inserting on either component leaves the other component and
both new flags unchanged.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalKappaInsert

open DecoratedStableGraph (oneVertex separating)

/-- At a corolla the unique choice of vertex adds one to the given exponent. -/
theorem raise_oneVertex (g : ℕ) (S : Type) [Fintype S] (s : StableArity g S)
    (κ : ℕ+ →₀ ℕ) (d : S → ℕ) (r : ℕ+) :
    raise (oneVertex g S s κ d) (0 : Fin 1) r =
      oneVertex g S s (κ + Finsupp.single r 1) d := by
  simp only [raise, oneVertex, StableGraphCode.oneVertex]
  congr 1
  funext v
  rw [Subsingleton.elim v (0 : Fin 1), Function.update_self]

variable {S T : Type} [Fintype S] [Fintype T]
    (G : DecoratedStableGraph (Option S)) (H : DecoratedStableGraph (Option T))

/-- The first component retains its chosen insertion after gluing. -/
theorem raise_separating_left (v : Fin G.graph.vertexCount) (r : ℕ+) :
    raise (G.separating H) (finSumFinEquiv (.inl v)) r = (raise G v r).separating H := by
  simp only [raise, separating, StableGraphCode.separating]
  congr 1
  funext w
  obtain ⟨x | y, rfl⟩ := finSumFinEquiv.surjective w
  · simp only [Function.update_apply, Equiv.symm_apply_apply, Sum.elim_inl,
      Equiv.apply_eq_iff_eq, Sum.inl.injEq]
    erw [Equiv.symm_apply_apply, Sum.elim_inl, Function.update_apply]
  · simp only [Function.update_apply, Equiv.symm_apply_apply, Sum.elim_inr,
      Equiv.apply_eq_iff_eq, Sum.inr_ne_inl, if_false]
    erw [Equiv.symm_apply_apply, Sum.elim_inr]

/-- The second component retains its chosen insertion after gluing. -/
theorem raise_separating_right (v : Fin H.graph.vertexCount) (r : ℕ+) :
    raise (G.separating H) (finSumFinEquiv (.inr v)) r = G.separating (raise H v r) := by
  simp only [raise, separating, StableGraphCode.separating]
  congr 1
  funext w
  obtain ⟨x | y, rfl⟩ := finSumFinEquiv.surjective w
  · simp only [Function.update_apply, Equiv.symm_apply_apply, Sum.elim_inl,
      Equiv.apply_eq_iff_eq, Sum.inl_ne_inr, if_false]
    erw [Equiv.symm_apply_apply, Sum.elim_inl]
  · simp only [Function.update_apply, Equiv.symm_apply_apply, Sum.elim_inr,
      Equiv.apply_eq_iff_eq, Sum.inr.injEq]
    erw [Equiv.symm_apply_apply, Sum.elim_inr, Function.update_apply]

end AxiomaticGW.GKM.GiventalKappaInsert
