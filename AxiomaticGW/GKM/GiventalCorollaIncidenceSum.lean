/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalCorollaRefinement

/-! # The single incidence in a smooth-vertex pullback

The edgeless input allows exactly one edge in a common refinement. Contracting
to the prescribed boundary identifies the refinement with its underlying labelled
incidence. The entire outer sum therefore reduces to its one normalized contribution.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalCorollaIncidenceSum
open GiventalBoundaryContraction GiventalBoundaryLifts GiventalBoundaryType
open GiventalRefinementOrbits GiventalRefinementTransport GiventalRefinementEnumeration
open GiventalCorollaRefinement
variable {S : Type} [Fintype S]

private theorem boundary_mem (H : DecoratedStableGraph S) (B : OrderedBoundary S)
    (hg : B.graph.totalGenus = H.graph.totalGenus) :
    TautologicalStratum.mk (bare B.graph) hg ∈ candidates H := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨TautologicalStratum.mk (bare B.graph) hg, ?_, rfl⟩
  apply TautologicalStratum.mk_mem_boundedStrata
  rw [bare_codimension, B.edgeCount]
  omega

/-- If every admissible refinement has a single edge, the entire incidence sum
is the normalized numbered contribution at the prescribed labelled boundary. -/
theorem expansion_eq_numbered_of_single_edge (H : DecoratedStableGraph S)
    (B : OrderedBoundary S) (hg : B.graph.totalGenus = H.graph.totalGenus)
    (single : ∀ (G : DecoratedStableGraph S) (m : Maps G H), ContractsTo m →
      B.Contraction m.boundary → ∀ j, j = m.boundary.1) :
    expansion H B = numbered (bare B.graph) H B := by
  classical
  let target := TautologicalStratum.mk (bare B.graph) hg
  change (∑ x ∈ candidates H, coefficient x H B) = _
  rw [Finset.sum_eq_single target]
  · rfl
  · intro x hx hne
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    induction y using Quotient.inductionOn with
    | _ P =>
      change numbered (bare P.1.graph) H B = 0
      unfold numbered
      suffices hz : (∑ m : Maps (bare P.1.graph) H
          with ContractsTo m ∧ Nonempty (B.Contraction m.boundary), markedContribution m) = 0 by
        rw [hz, smul_zero]
      apply Finset.sum_eq_zero
      intro m hm
      obtain ⟨hc, ⟨b⟩⟩ := (Finset.mem_filter.mp hm).2
      have one := single _ m hc b
      exact (hne (Quotient.sound ⟨bareIso (orderedIso (G := bare P.1.graph) b one)⟩)).elim
  · exact fun ht ↦ (ht (boundary_mem H B hg)).elim

/-- An edgeless input has a single incidence, including its symmetry denominator. -/
theorem expansion_eq_numbered (H : DecoratedStableGraph S) (hH : H.graph.edgeCount = 0)
    (B : OrderedBoundary S) (hg : B.graph.totalGenus = H.graph.totalGenus) :
    expansion H B = numbered (bare B.graph) H B := by
  apply expansion_eq_numbered_of_single_edge H B hg
  intro G m _ _ j
  rcases m.cover j with hj | ⟨u, _⟩
  · exact hj
  · have hu := u.1.isLt
    omega

end AxiomaticGW.GKM.GiventalCorollaIncidenceSum
