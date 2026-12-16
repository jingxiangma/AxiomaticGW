/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalContractionOrbits

/-!
# Common refinements of a specified ordered boundary and an input stratum

The ordered boundary has a single edge in a labelled stable graph. Its normalization
type, its partition of old markings, the genus on each side and the ordered flags are
all held fixed when checking contractions. A qualifying quotient map on vertices is
unique. Both maps of a common refinement can therefore be selected in the same orbit sum.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalBoundaryType
open MulAction GiventalNodeOrbits GiventalBoundaryLifts GiventalBoundaryContraction
variable {S : Type} [Fintype S] {G H : DecoratedStableGraph S}

/-- A specified labelled one-edge graph, with the first branch of its gluing distinguished. -/
structure OrderedBoundary (S : Type) [Fintype S] where
  graph : StableGraphCode S
  edge : Fin graph.edgeCount
  first : Fin 2
  only : ∀ j : Fin graph.edgeCount, j = edge

namespace OrderedBoundary
variable (B : OrderedBoundary S)

theorem edgeCount : B.graph.edgeCount = 1 := by
  simpa only [Fintype.card_fin] using
    (Fintype.card_eq_one_iff.mpr ⟨B.edge, B.only⟩ : Fintype.card (Fin B.graph.edgeCount) = 1)

abbrev Vertex (B : OrderedBoundary S) := Fin B.graph.vertexCount

/-- The genus after contracting all edges apart from the specified boundary edge. -/
def genusOver (t : Flag G) (v : GiventalBoundaryContraction.Vertex G → B.Vertex)
    (w : B.Vertex) : ℕ :=
  let vs := Finset.univ.filter (fun x ↦ v x = w)
  let es := Finset.univ.filter (fun j ↦ j ≠ t.1 ∧ v (G.graph.endpoint j 0) = w)
  (∑ x ∈ vs, G.graph.genus x) + (es.card + 1 - vs.card)

/-- A contraction onto the given boundary preserves the labels, ordered flags and
the arithmetic genus of each entire connected normalization component. -/
structure Contraction (t : Flag G) where
  vertex : GiventalBoundaryContraction.Vertex G → B.Vertex
  onto : Function.Surjective vertex
  same : ∀ v w, G.graph.AwayPath t.1 v w ↔ vertex v = vertex w
  first : vertex (atFlag G t) = B.graph.endpoint B.edge B.first
  second : vertex (atFlag G (mate t)) = B.graph.endpoint B.edge (Equiv.swap 0 1 B.first)
  markings : ∀ s : S, vertex (G.graph.legVertex s) = B.graph.legVertex s
  genera : ∀ w, B.genusOver t vertex w = B.graph.genus w

/-- There is at most one boundary vertex assignment with a fixed ordering of the branches. -/
instance (t : Flag G) : Subsingleton (B.Contraction t) where
  allEq f g := by
    suffices h : f.vertex = g.vertex by cases f; cases g; congr
    funext v
    have anchor (i : Fin 2) : f.vertex (G.graph.endpoint t.1 i) =
        g.vertex (G.graph.endpoint t.1 i) := by
      by_cases h : i = t.2
      · subst i
        exact f.first.trans g.first.symm
      · have flip : ∀ a b : Fin 2, a ≠ b → a = Equiv.swap 0 1 b := by decide +kernel
        rw [flip _ _ h]
        exact f.second.trans g.second.symm
    rcases G.graph.reachable_from_branch t.1 v with h | h
    · exact ((f.same _ _).mp h).symm.trans ((anchor 0).trans ((g.same _ _).mp h))
    · exact ((f.same _ _).mp h).symm.trans ((anchor 1).trans ((g.same _ _).mp h))

private theorem path_renumber (a : Aut G) (e : Fin G.graph.edgeCount) (v w) :
    G.graph.AwayPath (a.graphIso.edgeEquiv e) (a.graphIso.vertexEquiv v)
      (a.graphIso.vertexEquiv w) ↔
      G.graph.AwayPath e v w := by
  refine ⟨fun h ↦ ?_, a.graphIso.awayPath_map e⟩
  simpa only [StableGraphCode.Iso.symm, Equiv.symm_apply_apply] using
    a.graphIso.symm.awayPath_map (a.graphIso.edgeEquiv e) h

private theorem same_ends {t : Flag G} (f : B.Contraction t) (j : Fin G.graph.edgeCount)
    (hj : j ≠ t.1) (i : Fin 2) : f.vertex (G.graph.endpoint j i) =
      f.vertex (G.graph.endpoint j 0) := by
  fin_cases i
  · rfl
  · exact (f.same _ _).mp (.single ⟨⟨j, hj⟩, Or.inr ⟨rfl, rfl⟩⟩)

private theorem genus_renumber {t : Flag G} (f : B.Contraction t) (a : Aut G) (w : B.Vertex) :
    B.genusOver (a • t) (f.vertex ∘ a.graphIso.vertexEquiv.symm) w = B.genusOver t f.vertex w := by
  let v := a.graphIso.vertexEquiv
  let e := a.graphIso.edgeEquiv
  have hv : Finset.univ.filter (fun x ↦ f.vertex (v.symm x) = w) =
      (Finset.univ.filter (fun x ↦ f.vertex x = w)).map v.toEmbedding := by
    ext x
    obtain ⟨y, rfl⟩ := v.surjective x
    change _ ↔ v.toEmbedding y ∈ _
    rw [Finset.mem_map']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
  have he : Finset.univ.filter (fun j ↦ j ≠ e t.1 ∧ f.vertex (v.symm (G.graph.endpoint j 0)) = w) =
      (Finset.univ.filter (fun j ↦ j ≠ t.1 ∧ f.vertex (G.graph.endpoint j 0) = w)).map
        e.toEmbedding := by
    ext x
    obtain ⟨j, rfl⟩ := e.surjective x
    change _ ↔ e.toEmbedding j ∈ _
    rw [Finset.mem_map']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, e.injective.eq_iff]
    apply and_congr_right
    intro hj
    let b := (a.graphIso.branchEquiv j).symm 0
    have h : v (G.graph.endpoint j b) = G.graph.endpoint (e j) 0 := by
      rw [show v (G.graph.endpoint j b) = _ from a.graphIso.endpoint_comm j b,
        Equiv.apply_symm_apply]
    rw [← h, v.symm_apply_apply, same_ends B f j hj b]
  change (∑ x ∈ Finset.univ.filter (fun x ↦ f.vertex (v.symm x) = w), G.graph.genus x) +
    ((Finset.univ.filter (fun j ↦ j ≠ e t.1 ∧ f.vertex (v.symm (G.graph.endpoint j 0)) = w)).card +
      1 - (Finset.univ.filter (fun x ↦ f.vertex (v.symm x) = w)).card) = _
  rw [hv, he, Finset.card_map, Finset.card_map, Finset.sum_map]
  simp only [v, Equiv.coe_toEmbedding, a.graphIso.genus_comm, genusOver]

/-- Existence of the vertex contraction is invariant under the source graph's actual
automorphisms. The target boundary graph and the order of its two flags stay fixed. -/
theorem eligible_smul (a : Aut G) (t : Flag G) :
    Nonempty (B.Contraction (a • t)) ↔ Nonempty (B.Contraction t) := by
  have forward (b : Aut G) (u : Flag G) (f : B.Contraction u) :
      Nonempty (B.Contraction (b • u)) := by
    refine ⟨{ vertex := f.vertex ∘ b.graphIso.vertexEquiv.symm
              onto := f.onto.comp b.graphIso.vertexEquiv.symm.surjective
              same := ?_, first := ?_, second := ?_, markings := ?_, genera := ?_ }⟩
    · intro x y
      obtain ⟨i, rfl⟩ := b.graphIso.vertexEquiv.surjective x
      obtain ⟨j, rfl⟩ := b.graphIso.vertexEquiv.surjective y
      exact (path_renumber b u.1 i j).trans <| by
        simp only [Function.comp_apply, Equiv.symm_apply_apply, f.same]
    · rw [GiventalContractionOrbits.atFlag_smul, Function.comp_apply, Equiv.symm_apply_apply,
        f.first]
    · rw [mate_smul, GiventalContractionOrbits.atFlag_smul, Function.comp_apply,
        Equiv.symm_apply_apply, f.second]
    · intro s
      rw [← b.graphIso.legVertex_comm s, Function.comp_apply, Equiv.symm_apply_apply, f.markings]
    · exact fun w ↦ (genus_renumber B f b w).trans (f.genera w)
  constructor
  · rintro ⟨f⟩
    simpa only [inv_smul_smul] using forward a⁻¹ (a • t) f
  · exact fun ⟨f⟩ ↦ forward a t f

end OrderedBoundary

open Classical in
/-- The complete orbit sum for a given refinement graph, input stratum and prescribed
ordered boundary incidence. Both contractions are tested with the original labels and
component genera. It is a combinatorial coefficient in a boundary pullback formula. -/
theorem commonRefinement_sum {M : Type*} [AddCommGroup M] [Module ℚ M]
    (G H : DecoratedStableGraph S) (B : OrderedBoundary S) (f : Maps G H → M)
    (hf : ∀ (p : Aut G × Aut H) x, f (p • x) = f x) :
    ((G.automorphismCount : ℚ) * (H.automorphismCount : ℚ))⁻¹ •
      (∑ m : Maps G H with ContractsTo m ∧ Nonempty (B.Contraction m.boundary), f m) =
      ∑ q : orbitRel.Quotient (Aut G × Aut H) (Maps G H) with
          ContractsTo q.out ∧ Nonempty (B.Contraction q.out.boundary),
        (Nat.card (projection q.out).range : ℚ)⁻¹ • f q.out := by
  classical
  let eligible (m : Maps G H) := ContractsTo m ∧ Nonempty (B.Contraction m.boundary)
  let w (m : Maps G H) := if eligible m then f m else 0
  have hinv (p : Aut G × Aut H) (m : Maps G H) : w (p • m) = w m := by
    have he : eligible (p • m) ↔ eligible m :=
      and_congr (GiventalContractionOrbits.contractsTo_smul p m) (B.eligible_smul p.1 m.boundary)
    simp only [w, he, hf]
  rw [Finset.sum_filter, Finset.sum_filter]
  change _ • (∑ m, w m) = _
  rw [normalized_sum G H w hinv]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : eligible q.out
  · exact (congrArg (_ • ·) (if_pos h)).trans (if_pos h).symm
  · rw [show w q.out = 0 from if_neg h, smul_zero, if_neg h]

end AxiomaticGW.GKM.GiventalBoundaryType
