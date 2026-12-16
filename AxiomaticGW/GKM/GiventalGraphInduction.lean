/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalDivisorStrata
import AxiomaticGW.Tautological.GraphBounds
import AxiomaticGW.Tautological.SeparatingCut

/-! # Induction on decorated strata

Cutting a node moves both cotangent exponents to new markings and lowers the
total codimension by one. Each cut graph itself has stable arity, so the
induction hypothesis applies on the actual source spaces of the gluing maps.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGraphInduction

open TautologicalStratum (mk mk_eq_mk)

/-- Vertex stability gives stable arity for each connected cut graph. -/
theorem stable {S : Type} [Fintype S] (G : StableGraphCode S) :
    StableArity G.totalGenus S := by
  have := G.vertexCount_pos
  have := G.vertexCount_add_two_le
  unfold StableArity
  omega

/-- Prove a statement on arbitrary decorated strata by checking corollas,
label transport and the two elementary gluings. No decomposition or choice
of representative is required from the caller. -/
theorem induction (M : ∀ (g : ℕ) (S : Type) [Fintype S],
    StableArity g S → TautologicalStratum g S → Prop)
    (corolla : ∀ g S [Fintype S] (s : StableArity g S) κ d, M g S s (.oneVertex g S s κ d))
    (relabel : ∀ g S T [Fintype S] [Fintype T] s t (e : S ≃ T) (x : TautologicalStratum g S),
      M g S s x → M g T t (x.relabel e))
    (loop : ∀ g S [Fintype S] (h : StableArity (g + 1) S)
      (x : TautologicalStratum g (Option (Option S))),
      M g (Option (Option S)) (StableArity.double_option_iff.mpr h) x →
        M (g + 1) S h x.nonseparating)
    (split : ∀ g l S T [Fintype S] [Fintype T] (s : StableArity g (Option S))
      (t : StableArity l (Option T)) (x : TautologicalStratum g (Option S))
      (y : TautologicalStratum l (Option T)), M g _ s x → M l _ t y →
        M (g + l) (S ⊕ T) (s.separating t) (x.separating y))
    (g : ℕ) (S : Type) [Fintype S] (s : StableArity g S) (x : TautologicalStratum g S) :
    M g S s x := by
  suffices ∀ n g S [Fintype S] (s : StableArity g S) (x : TautologicalStratum g S),
      x.codimension = n → M g S s x from this _ g S s x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l T _ t y hy
    by_cases he : y.edgeCount = 0
    · obtain ⟨κ, d, rfl⟩ := GiventalDivisorStrata.exists_oneVertex_of_edgeCount_zero t y he
      exact corolla l T t κ d
    revert hy he
    refine Quotient.inductionOn y ?_
    rintro ⟨G, hg⟩ hd he
    change G.codimension = n at hd
    change G.graph.edgeCount ≠ 0 at he
    change M l T t (mk G hg)
    let e : Fin G.graph.edgeCount := ⟨0, Nat.pos_of_ne_zero he⟩
    by_cases hc : G.graph.ConnectedAway e
    · let H := G.cutNonseparating e hc
      have hl : H.graph.totalGenus + 1 = l := (G.cutNonseparating_genus e hc).trans hg
      subst hl
      have hlt : H.codimension < n := (G.cutNonseparating_codimension e hc).trans hd |>.le
      have eq : (mk H rfl).nonseparating = mk G hg := mk_eq_mk _ _ ⟨G.reglueCut e hc⟩
      rw [← eq]
      exact loop _ T t _ (ih _ hlt _ _ (stable H.graph) (mk H rfl) rfl)
    · let Q := G.graph.bridgePartition e hc
      let L := G.cutSeparating Q 0
      let R := G.cutSeparating Q 1
      have hl : L.graph.totalGenus + R.graph.totalGenus = l :=
        (G.cutSeparating_totalGenus Q).symm.trans hg
      subst hl
      have h : L.codimension + R.codimension + 1 = n :=
        (G.cutSeparating_codimension Q).symm.trans hd
      have eq : ((mk L rfl).separating (mk R rfl)).relabel Q.labels = mk G hg :=
        mk_eq_mk _ _ ⟨G.normalizeSeparatingIso e hc⟩
      rw [← eq]
      exact relabel _ _ _ _ t Q.labels _ (split _ _ _ _ (stable L.graph) (stable R.graph) _ _
        (ih L.codimension (by omega) _ _ _ (mk L rfl) rfl)
        (ih R.codimension (by omega) _ _ _ (mk R rfl) rfl))

end AxiomaticGW.GKM.GiventalGraphInduction
