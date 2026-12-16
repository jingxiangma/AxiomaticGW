/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalPrimitiveKappa

/-! # Inserting a kappa class at a distinguished vertex

Adding one copy of a positive kappa index inverts its supported removal
on a pointed presentation. The sum over vertices is intrinsic to the
unpointed stratum even when adding a decoration changes its symmetries.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalKappaInsert

open GiventalPrimitiveKappa (lower)
open TautologicalStratum (mk mk_eq_mk)

variable {S : Type} [Fintype S] (G : DecoratedStableGraph S)
    (v : Fin G.graph.vertexCount) (r : ℕ+)

/-- Insert one copy at the specified vertex, leaving every other decoration fixed. -/
def raise : DecoratedStableGraph S :=
  { G with kappaPower := Function.update G.kappaPower v (G.kappaPower v + Finsupp.single r 1) }

/-- The inserted index belongs to the support even if it was already present. -/
theorem support : r ∈ ((raise G v r).kappaPower v).support := by
  simp only [raise, Function.update_self, Finsupp.mem_support_iff, Finsupp.add_apply,
    Finsupp.single_eq_same]
  exact Nat.succ_ne_zero _

private theorem restore (x : ℕ+ →₀ ℕ) :
    { G with kappaPower :=
        Function.update (Function.update G.kappaPower v x) v (G.kappaPower v) } = G := by
  rw [Function.update_idem, Function.update_eq_self]

/-- Removing the inserted copy recovers the original graph. -/
theorem lower_raise : lower (raise G v r) v r = G := by
  simp only [lower, raise, Function.update_self, add_tsub_cancel_right]
  exact restore G v (G.kappaPower v + Finsupp.single r 1)

/-- A supported index can be removed and inserted back at its original vertex. -/
theorem raise_lower (hr : r ∈ (G.kappaPower v).support) : raise (lower G v r) v r = G := by
  have hm : Finsupp.single r 1 ≤ G.kappaPower v :=
    Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr))
  simp only [lower, raise, Function.update_self, tsub_add_cancel_of_le hm]
  exact restore G v (G.kappaPower v - Finsupp.single r 1)

/-- The total codimension increases by the index of the inserted class. -/
theorem codimension : (raise G v r).codimension = G.codimension + r.val := by
  have h := GiventalPrimitiveKappa.codimension (raise G v r) v r (support G v r)
  rw [lower_raise] at h
  exact h.symm

/-- An isomorphism carries the inserted copy to the corresponding vertex. -/
def raiseIso {G H : DecoratedStableGraph S} (φ : G.Iso H)
    (v : Fin G.graph.vertexCount) (r : ℕ+) :
    (raise G v r).Iso (raise H (φ.graphIso.vertexEquiv v) r) where
  graphIso := φ.graphIso
  kappaPower_comm := by
    intro (w : Fin G.graph.vertexCount) t
    have hk (u) : H.kappaPower (φ.graphIso.vertexEquiv u) = G.kappaPower u :=
      Finsupp.ext (φ.kappaPower_comm u)
    change (raise H (φ.graphIso.vertexEquiv v) r).kappaPower (φ.graphIso.vertexEquiv w) t =
      (raise G v r).kappaPower w t
    simp only [raise, Function.update_apply, Equiv.apply_eq_iff_eq, hk]
  legPsiPower_comm := φ.legPsiPower_comm
  halfEdgePsiPower_comm := φ.halfEdgePsiPower_comm

/-- Summing over all insertion sites descends to the graph isomorphism class
without choosing a vertex representative or dividing by a new symmetry order. -/
theorem sum_iso {G H : DecoratedStableGraph S} {g : ℕ} {M : Type*} [AddCommMonoid M]
    (φ : G.Iso H) (hg : G.graph.totalGenus = g) (hh : H.graph.totalGenus = g)
    (r : ℕ+) (z : TautologicalStratum g S → M) :
    (∑ v, z (mk (raise G v r) hg)) = ∑ w, z (mk (raise H w r) hh) := by
  apply Fintype.sum_equiv φ.graphIso.vertexEquiv
  intro w
  exact congrArg z (mk_eq_mk _ _ ⟨raiseIso φ w r⟩)

end AxiomaticGW.GKM.GiventalKappaInsert
