/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Tautological.NonseparatingGluing

/-! # Normalizing a decorated graph at a specified nonseparating edge

Replace the two branches of the selected edge by ordered external markings. Connectivity
of the complement is precisely the nonseparating condition. Regluing restores the original
graph, its original labels, and every cotangent and kappa decoration. -/

@[expose] public noncomputable section
namespace AxiomaticGW
namespace StableGraphCode
variable {S : Type} [Fintype S]

/-- Incidence of two vertices across an edge other than the selected edge. -/
def AwayAdj (G : StableGraphCode S) (e : Fin G.edgeCount) (x y : Fin G.vertexCount) : Prop :=
  ∃ j : {j // j ≠ e}, (G.endpoint j.val 0 = x ∧ G.endpoint j.val 1 = y) ∨
    (G.endpoint j.val 1 = x ∧ G.endpoint j.val 0 = y)

/-- A path whose edges all survive the cut at `e`. -/
abbrev AwayPath (G : StableGraphCode S) (e : Fin G.edgeCount) :=
  Relation.ReflTransGen (G.AwayAdj e)

/-- Every pair of vertices is joined by a path avoiding the selected edge. -/
def ConnectedAway (G : StableGraphCode S) (e : Fin G.edgeCount) : Prop :=
  ∀ v w, G.AwayPath e v w

/-- Permuting internal edges and their branches transports paths in the cut graph. -/
theorem Iso.awayPath_map {G H : StableGraphCode S} (φ : G.Iso H) (e : Fin G.edgeCount)
    {v w} (p : G.AwayPath e v w) :
    H.AwayPath (φ.edgeEquiv e) (φ.vertexEquiv v) (φ.vertexEquiv w) := by
  apply p.lift φ.vertexEquiv
  rintro x y ⟨j,hj⟩
  refine ⟨⟨φ.edgeEquiv j, φ.edgeEquiv.injective.ne j.property⟩, ?_⟩
  have perm (b : Equiv.Perm (Fin 2)) : (b 0 = 0 ∧ b 1 = 1) ∨ (b 0 = 1 ∧ b 1 = 0) := by
    have two : ∀ i j : Fin 2, i ≠ j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by decide
    exact two _ _ (b.injective.ne Fin.zero_ne_one)
  rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases perm (φ.branchEquiv j) with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ <;>
    simp only [φ.endpoint_comm, h₀, h₁, and_self, true_or, or_true]

/-- Whether the chosen edge is nonseparating depends only on the marked graph. -/
theorem Iso.connectedAway_iff {G H : StableGraphCode S} (φ : G.Iso H) (e : Fin G.edgeCount) :
    G.ConnectedAway e ↔ H.ConnectedAway (φ.edgeEquiv e) := by
  constructor
  · intro h v w
    obtain ⟨v,rfl⟩ := φ.vertexEquiv.surjective v
    obtain ⟨w,rfl⟩ := φ.vertexEquiv.surjective w
    exact φ.awayPath_map e (h v w)
  · intro h v w
    simpa only [Iso.symm, Equiv.symm_apply_apply] using
      φ.symm.awayPath_map (φ.edgeEquiv e) (h (φ.vertexEquiv v) (φ.vertexEquiv w))

variable {n : ℕ}

/-- Number the surviving edges first and the selected edge last. -/
def cutEdgeNumbering (e : Fin n) :
    Fin (Fintype.card {j // j ≠ e} + 1) ≃ Fin n :=
  finSuccEquivLast.trans ((Fintype.equivFin {j // j ≠ e}).symm.optionCongr.trans
    (Equiv.optionSubtypeNe e))

theorem cutEdgeNumbering_last (e : Fin n) :
    cutEdgeNumbering e (Fin.last _) = e := by
  simp only [cutEdgeNumbering, Equiv.trans_apply, finSuccEquivLast_last,
    Equiv.optionCongr_apply, Option.map_none, Equiv.optionSubtypeNe_none]

theorem cutEdgeNumbering_old (e : Fin n) (j : Fin (Fintype.card {j // j ≠ e})) :
    cutEdgeNumbering e j.castSucc = ((Fintype.equivFin {j // j ≠ e}).symm j).val := by
  simp only [cutEdgeNumbering, Equiv.trans_apply, finSuccEquivLast_castSucc,
    Equiv.optionCongr_apply, Option.map_some, Equiv.optionSubtypeNe_some]

/-- Transfer incidence or powers from the two ordered branches to the two node markings. -/
def cutMark {V : Type*} (old : S → V) (branch : Fin 2 → V) : Option (Option S) → V
  | none => branch 0
  | some none => branch 1
  | some (some s) => old s

/-- The stable underlying graph of the connected normalization at the marked edge. -/
def cutNonseparating (G : StableGraphCode S) (e : Fin G.edgeCount) (h : G.ConnectedAway e) :
    StableGraphCode (Option (Option S)) where
  vertexCount := G.vertexCount
  vertexCount_pos := G.vertexCount_pos
  edgeCount := Fintype.card {j // j ≠ e}
  genus := G.genus
  legVertex := cutMark G.legVertex (G.endpoint e)
  endpoint j := G.endpoint (cutEdgeNumbering e j.castSucc)
  connected v w := by
    apply Relation.ReflTransGen.mono _ v w (h v w)
    rintro x y ⟨j,hj⟩
    refine ⟨Fintype.equivFin _ j, ?_⟩
    simpa only [cutEdgeNumbering_old, Equiv.symm_apply_apply] using hj
  stable v := by
    let m := Fintype.card {j // j ≠ e}
    let flags := (nonseparatingFlagsEquiv S m).trans
      (Equiv.sumCongr (Equiv.refl S) ((cutEdgeNumbering e).prodCongr (Equiv.refl (Fin 2))))
    let vertex := Sum.elim G.legVertex (fun p : Fin G.edgeCount × Fin 2 ↦ G.endpoint p.1 p.2)
    let atCut := Sum.elim (cutMark G.legVertex (G.endpoint e))
      (fun p : Fin m × Fin 2 ↦ G.endpoint (cutEdgeNumbering e p.1.castSucc) p.2)
    have inc : ∀ x, atCut x = vertex (flags x) := by
      rintro ((_ | (_ | s)) | ⟨j,i⟩)
      · change G.endpoint e 0 = G.endpoint (cutEdgeNumbering e (Fin.last _)) 0
        rw [cutEdgeNumbering_last]
      · change G.endpoint e 1 = G.endpoint (cutEdgeNumbering e (Fin.last _)) 1
        rw [cutEdgeNumbering_last]
      · rfl
      · rfl
    let fiber := flags.subtypeEquiv (p := fun x ↦ atCut x = v)
      (q := fun x ↦ vertex x = v) (fun x ↦ by rw [inc x])
    have hc := Fintype.card_congr (Equiv.subtypeSum.symm.trans (fiber.trans Equiv.subtypeSum))
    rw [Fintype.card_sum, Fintype.card_sum] at hc
    change Fintype.card {s // cutMark G.legVertex (G.endpoint e) s = v} +
        Fintype.card {p : Fin m × Fin 2 // G.endpoint (cutEdgeNumbering e p.1.castSucc) p.2 = v} =
      Fintype.card {s // G.legVertex s = v} +
        Fintype.card {p : Fin G.edgeCount × Fin 2 // G.endpoint p.1 p.2 = v} at hc
    change 3 ≤ 2 * G.genus v + _ + _
    rw [Nat.add_assoc]
    erw [hc]
    rw [← Nat.add_assoc]
    exact G.stable v

/-- The edge appended by gluing a connected graph is nonseparating. -/
theorem connectedAway_glued (G : StableGraphCode (Option (Option S))) :
    G.nonseparating.ConnectedAway (Fin.last _) := by
  intro v w
  apply Relation.ReflTransGen.mono _ v w (G.connected v w)
  rintro x y ⟨j, hj⟩
  exact ⟨⟨j.castSucc, Fin.castSucc_ne_last j⟩, by
    rw [nonseparating_endpoint_castSucc, nonseparating_endpoint_castSucc]
    exact hj⟩

end StableGraphCode

namespace DecoratedStableGraph
variable {S : Type} [Fintype S]

/-- Normalize an arbitrary labelled decorated graph at the selected edge. Each
old half-edge keeps its power, including the two flags which become external. -/
def cutNonseparating (G : DecoratedStableGraph S) (e : Fin G.graph.edgeCount)
    (h : G.graph.ConnectedAway e) : DecoratedStableGraph (Option (Option S)) where
  graph := G.graph.cutNonseparating e h
  kappaPower := G.kappaPower
  legPsiPower := StableGraphCode.cutMark G.legPsiPower (G.halfEdgePsiPower e)
  halfEdgePsiPower j := G.halfEdgePsiPower (StableGraphCode.cutEdgeNumbering e j.castSucc)

/-- Regluing the cut graph restores the selected edge in its original orientation
and every decoration, up to the displayed permutation of edge numbers. -/
def reglueCut (G : DecoratedStableGraph S) (e : Fin G.graph.edgeCount)
    (h : G.graph.ConnectedAway e) : (G.cutNonseparating e h).nonseparating.Iso G where
  graphIso := {
    vertexEquiv := Equiv.refl _
    edgeEquiv := StableGraphCode.cutEdgeNumbering e
    branchEquiv := fun _ ↦ Equiv.refl _
    legVertex_comm := fun _ ↦ rfl
    genus_comm := fun _ ↦ rfl
    endpoint_comm := by
      intro j i
      cases j using Fin.lastCases with
      | last =>
        fin_cases i
        · exact ((G.cutNonseparating e h).graph.nonseparating_endpoint_last_zero).trans
            (congrArg (fun j ↦ G.graph.endpoint j 0) (StableGraphCode.cutEdgeNumbering_last e).symm)
        · exact ((G.cutNonseparating e h).graph.nonseparating_endpoint_last_one).trans
            (congrArg (fun j ↦ G.graph.endpoint j 1) (StableGraphCode.cutEdgeNumbering_last e).symm)
      | cast j => exact StableGraphCode.nonseparating_endpoint_castSucc _ _ _ }
  kappaPower_comm := fun _ _ ↦ rfl
  legPsiPower_comm := fun _ ↦ rfl
  halfEdgePsiPower_comm := by
    intro j i
    cases j using Fin.lastCases with
    | last =>
      fin_cases i
      · exact (congrArg (fun j ↦ G.halfEdgePsiPower j 0) (StableGraphCode.cutEdgeNumbering_last e))
          |>.trans (nonseparating_halfEdgePsi_last_zero (G.cutNonseparating e h)).symm
      · exact (congrArg (fun j ↦ G.halfEdgePsiPower j 1) (StableGraphCode.cutEdgeNumbering_last e))
          |>.trans (nonseparating_halfEdgePsi_last_one (G.cutNonseparating e h)).symm
    | cast j => exact (nonseparating_halfEdgePsi_castSucc (G.cutNonseparating e h) j i).symm

/-- Normalization lowers the arithmetic genus by one even if the two endpoints differ. -/
theorem cutNonseparating_genus (G : DecoratedStableGraph S) (e : Fin G.graph.edgeCount)
    (h : G.graph.ConnectedAway e) :
    (G.cutNonseparating e h).graph.totalGenus + 1 = G.graph.totalGenus :=
  (StableGraphCode.nonseparating_totalGenus _).symm.trans (G.reglueCut e h).graphIso.totalGenus_eq

/-- The two flags retain their cotangent degrees, so the only codimension lost is
the node itself. -/
theorem cutNonseparating_codimension (G : DecoratedStableGraph S) (e : Fin G.graph.edgeCount)
    (h : G.graph.ConnectedAway e) : (G.cutNonseparating e h).codimension + 1 = G.codimension :=
  (nonseparating_codimension _).symm.trans (G.reglueCut e h).codimension_eq

end DecoratedStableGraph
end AxiomaticGW
