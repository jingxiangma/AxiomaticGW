/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Tautological.GraphEnumeration
import Mathlib.Data.Fin.Tuple.Sort

/-! # Size of the cubic graph frame on the once-marked genus-two curve

Stability bounds the number of vertices by three. Sorting the two endpoints
of each edge and then the list of edges removes redundant presentations.
The count is taken before imposing any component dimension bounds.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.MarkedCubicFrame

open TautologicalStratum StableGraphCode DecoratedStableGraph

private def key {v : ℕ} (x : Fin 2 → Fin v) : ℕ := v * (x 0).val + (x 1).val

private def ordered {v e : ℕ} (q : Fin e → Fin 2 → Fin v) : Prop :=
  (∀ j, q j 0 ≤ q j 1) ∧ (∀ i j, i ≤ j → key (q i) ≤ key (q j))

private instance {v e : ℕ} (q : Fin e → Fin 2 → Fin v) : Decidable (ordered q) := by
  unfold ordered
  infer_instance

private def shapes (v e : ℕ) :=
  let ends := (Finset.univ : Finset (Fin e → Fin 2 → Fin v)).filter ordered
  let legs := (Finset.univ : Finset (Fin 1 → Fin v))
  ((ends ×ˢ genusAssignments 2 v e ×ˢ legs).map
    ⟨fun t ↦ Candidate.mk t.2.2 t.1 t.2.1, by
      rintro ⟨p, g, l⟩ ⟨q, h, m⟩ r
      exact Prod.ext (congrArg Candidate.endpoint r)
        (Prod.ext (congrArg Candidate.genus r) (congrArg Candidate.legVertex r))⟩).filter
          (fun c ↦ c.Valid 2)

private def sector (v e : ℕ) :=
  let a := (decorations (Fin 1) v e 3 (3 - e)).filter (fun x ↦ e + decorationDegree x = 3)
  ((shapes v e).attach ×ˢ a).image fun t ↦
    let h := (Finset.mem_filter (p := fun c : Candidate (Fin 1) v e ↦ c.Valid 2)
      |>.mp t.1.property).2
    TautologicalStratum.mk (toDecoration t.1.val h t.2) (toDecoration_totalGenus t.1.val h t.2)

private def frame :=
  (Finset.range 4).biUnion fun e ↦ (Finset.range (min 3 (e + 1))).biUnion fun v ↦ sector (v + 1) e

set_option maxRecDepth 50000 in
private theorem frame_card : frame.card = 62 := by
  simp only [frame, sector, decorations_eq_standard, toDecoration_eq_mk]
  decide +kernel

private theorem orient (G : DecoratedStableGraph (Fin 1)) :
    ∃ H : DecoratedStableGraph (Fin 1), Nonempty (H.Iso G) ∧ ordered H.graph.endpoint := by
  let ends := G.graph.endpoint
  let k (j) := key (ends j ∘ Tuple.sort (ends j))
  let p := Tuple.sort k
  let b (j) := Tuple.sort (ends (p j))
  let q (j i) := ends (p j) (b j i)
  have connected : ∀ v w, Relation.ReflTransGen
      (fun x y ↦ ∃ e, (q e 0 = x ∧ q e 1 = y) ∨ (q e 1 = x ∧ q e 0 = y)) v w := by
    intro v w
    exact Relation.ReflTransGen.mono (by
      rintro x y ⟨j, hj⟩
      obtain ⟨e, rfl⟩ := p.surjective j
      have h : ∀ f : Equiv.Perm (Fin 2), f 0 = 0 ∧ f 1 = 1 ∨ f 0 = 1 ∧ f 1 = 0 := by
        decide +kernel
      refine ⟨e, ?_⟩
      rcases h (b e) with h | h
      · simpa only [q, h.1, h.2] using hj
      · simpa only [q, h.1, h.2] using Or.symm hj) v w (G.graph.connected v w)
  let Γ : StableGraphCode (Fin 1) := {
    G.graph with
    endpoint := q
    connected := connected
    stable := by
      intro v
      have h : Fintype.card {r : Fin G.graph.edgeCount × Fin 2 // q r.1 r.2 = v} =
          Fintype.card {r : Fin G.graph.edgeCount × Fin 2 // ends r.1 r.2 = v} :=
        Fintype.card_congr (Equiv.subtypeEquiv (p.prodShear b) (fun _ ↦ Iff.rfl))
      rw [h]
      exact G.graph.stable v }
  let H : DecoratedStableGraph (Fin 1) := {
    graph := Γ
    legPsiPower := G.legPsiPower
    kappaPower := G.kappaPower
    halfEdgePsiPower := fun j i ↦ G.halfEdgePsiPower (p j) (b j i) }
  refine ⟨H, ⟨{
    graphIso := ⟨Equiv.refl _, p, b, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
    kappaPower_comm := fun _ _ ↦ rfl
    legPsiPower_comm := fun _ ↦ rfl
    halfEdgePsiPower_comm := fun _ _ ↦ rfl }⟩, ?_, ?_⟩
  · exact fun j ↦ Tuple.monotone_sort (ends (p j)) (show (0 : Fin 2) ≤ 1 by decide)
  · exact fun _ _ hij ↦ Tuple.monotone_sort k hij

private theorem mem_sector (G : DecoratedStableGraph (Fin 1))
    (hg : G.graph.totalGenus = 2) (hd : G.codimension = 3) (ho : ordered G.graph.endpoint) :
    TautologicalStratum.mk G hg ∈ sector G.graph.vertexCount G.graph.edgeCount := by
  let c := Candidate.ofGraph G.graph
  have hc : c ∈ shapes G.graph.vertexCount G.graph.edgeCount := by
    refine Finset.mem_filter.mpr ⟨?_, Candidate.ofGraph_valid _ hg⟩
    refine Finset.mem_map.mpr ⟨(G.graph.endpoint, G.graph.genus, G.graph.legVertex), ?_, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩,
      Finset.mem_product.mpr ⟨(mem_genusAssignments ..).mpr hg, Finset.mem_univ _⟩⟩
  have h := toDecoration_codimension (Candidate.ofGraph G.graph)
    (Candidate.ofGraph_valid G.graph hg) (G.decorationVector 3)
  rw [toDecoration_decorationVector G hg hd.le, hd] at h
  refine Finset.mem_image.mpr ⟨(⟨c, hc⟩, G.decorationVector 3),
    Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_filter.mpr
      ⟨(mem_decorations ..).mpr (G.decorationVector_degree_le hg hd.le), h.symm⟩⟩, ?_⟩
  apply congrArg (Quotient.mk _)
  exact Subtype.ext (toDecoration_decorationVector G hg hd.le)

attribute [local irreducible] frame sector

/-- The normalized search bounds the number of formal cubic classes. -/
theorem cubic_bound :
    ((boundedStrata (Fin 1) 2 3).filter (fun x ↦ x.codimension = 3)).card ≤ 62 := by
  refine (Finset.card_le_card ?_).trans frame_card.le
  intro x hx
  have hd : x.codimension = 3 := (Finset.mem_filter.mp hx).2
  clear hx
  induction x using Quotient.inductionOn with
  | h x =>
    obtain ⟨G, hg⟩ := x
    change G.codimension = 3 at hd
    obtain ⟨H, ⟨φ⟩, ho⟩ := orient G
    have hh := φ.graphIso.totalGenus_eq.trans hg
    have hc := φ.codimension_eq.trans hd
    change TautologicalStratum.mk G hg ∈ frame
    rw [← mk_eq_mk hh hg ⟨φ⟩]
    have hs := H.graph.vertexCount_add_two_le
    rw [hh, Fintype.card_fin] at hs
    have hp := H.graph.vertexCount_pos
    have hv := H.graph.vertexCount_le_edgeCount_add_one
    have he : H.graph.edgeCount ∈ Finset.range 4 := Finset.mem_range.mpr
      (Nat.lt_succ_of_le (H.edgeCount_le_codimension.trans_eq hc))
    have h₁ : H.graph.vertexCount - 1 ∈ Finset.range (min 3 (H.graph.edgeCount + 1)) :=
      Finset.mem_range.mpr (by omega)
    have h₂ : TautologicalStratum.mk H hh ∈ sector (H.graph.vertexCount - 1 + 1)
        H.graph.edgeCount := by
      rw [Nat.sub_add_cancel hp]
      exact mem_sector H hh hc ho
    rw [frame]
    exact Finset.mem_biUnion.mpr ⟨_, he, Finset.mem_biUnion.mpr ⟨_, h₁, h₂⟩⟩

end AxiomaticGW.GKM.MarkedCubicFrame
