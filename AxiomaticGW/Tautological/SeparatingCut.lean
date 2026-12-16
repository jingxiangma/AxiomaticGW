/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Tautological.NonseparatingCut
public import AxiomaticGW.Tautological.SeparatingGluing
public import AxiomaticGW.Tautological.Relabel

/-! # Normalization of a decorated stable graph at a bridge

The two branches of the chosen edge order the components of its complement.
Each branch becomes a new marking. The retained legs, edges and decorations
are indexed by their original labels and by their component. -/

@[expose] public noncomputable section
namespace AxiomaticGW
namespace StableGraphCode
variable {S : Type} [Fintype S]

/-- The components are numbered by the original ordered flags of the cut edge. -/
structure BridgePartition (G : StableGraphCode S) (e : Fin G.edgeCount) where
  /-- The component containing each vertex. -/
  side : Fin G.vertexCount → Fin 2
  /-- The selected flags lie on their respective components. -/
  cut_side : ∀ b, side (G.endpoint e b) = b
  /-- Every remaining edge lies wholly within one component. -/
  edge_side : ∀ j, j ≠ e → ∀ b, side (G.endpoint j b) = side (G.endpoint j 0)
  /-- Two vertices share a component precisely when a surviving path joins them. -/
  same : ∀ v w, G.AwayPath e v w ↔ side v = side w

/-- A surviving path can be traversed in reverse. -/
theorem awayPath_symm (G : StableGraphCode S) (e : Fin G.edgeCount)
    {v w} (p : G.AwayPath e v w) : G.AwayPath e w v := by
  induction p with
  | refl => exact .refl
  | tail _ adj ih =>
    apply ih.head
    obtain ⟨j, h | h⟩ := adj
    · exact ⟨j, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨j, Or.inl ⟨h.2, h.1⟩⟩

/-- In a connected graph each vertex is reachable from one of the two branches without
crossing the selected edge. This holds even for a nonseparating edge. -/
theorem reachable_from_branch (G : StableGraphCode S) (e : Fin G.edgeCount)
    (v : Fin G.vertexCount) :
    G.AwayPath e (G.endpoint e 0) v ∨ G.AwayPath e (G.endpoint e 1) v := by
  induction G.connected (G.endpoint e 0) v with
  | refl => exact Or.inl .refl
  | tail _ adj ih =>
    obtain ⟨j, hj⟩ := adj
    by_cases hje : j = e
    · subst j
      obtain h | h := hj
      · exact Or.inr (h.2 ▸ Relation.ReflTransGen.refl)
      · exact Or.inl (h.2 ▸ Relation.ReflTransGen.refl)
    · exact ih.imp (fun p ↦ p.tail ⟨⟨j, hje⟩, hj⟩) (fun p ↦ p.tail ⟨⟨j, hje⟩, hj⟩)

/-- Removing a separating edge of a connected graph leaves exactly its two
endpoint components, canonically ordered by the two flags. -/
def bridgePartition (G : StableGraphCode S) (e : Fin G.edgeCount) (h : ¬ G.ConnectedAway e) :
    G.BridgePartition e := by
  classical
  have disjoint : ¬ G.AwayPath e (G.endpoint e 0) (G.endpoint e 1) := by
    intro connects
    have all (v) : G.AwayPath e (G.endpoint e 0) v :=
      (reachable_from_branch G e v).elim id (fun p ↦ connects.trans p)
    exact h (fun v w ↦ (awayPath_symm G e (all v)).trans (all w))
  let side (v : Fin G.vertexCount) : Fin 2 := if G.AwayPath e (G.endpoint e 0) v then 0 else 1
  have invariant {v w} (p : G.AwayPath e v w) : side v = side w := by
    have iffPath : G.AwayPath e (G.endpoint e 0) v ↔ G.AwayPath e (G.endpoint e 0) w :=
      ⟨(·.trans p), (·.trans (awayPath_symm G e p))⟩
    simp only [side, iffPath]
  have fromSide (v) : G.AwayPath e (G.endpoint e (side v)) v := by
    by_cases hv : G.AwayPath e (G.endpoint e 0) v
    · simpa only [side, if_pos hv] using hv
    · simpa only [side, if_neg hv] using (reachable_from_branch G e v).resolve_left hv
  refine ⟨side, ?_, ?_, fun v w ↦ ⟨invariant, fun hvw ↦ ?_⟩⟩
  · intro b
    fin_cases b
    · exact if_pos (Relation.ReflTransGen.refl : G.AwayPath e (G.endpoint e 0) (G.endpoint e 0))
    · exact if_neg disjoint
  · intro j hj b
    fin_cases b
    · rfl
    · exact invariant (.single ⟨⟨j, hj⟩, Or.inr ⟨rfl, rfl⟩⟩)
  · have pv := awayPath_symm G e (fromSide v)
    rw [hvw] at pv
    exact pv.trans (fromSide w)

/-- A path partition exists exactly when deleting the selected edge disconnects the graph. -/
theorem bridgePartition_iff (G : StableGraphCode S) (e : Fin G.edgeCount) :
    Nonempty (G.BridgePartition e) ↔ ¬ G.ConnectedAway e := by
  refine ⟨fun ⟨P⟩ h ↦ ?_, fun h ↦ ⟨G.bridgePartition e h⟩⟩
  have he := (P.same (G.endpoint e 0) (G.endpoint e 1)).mp (h _ _)
  exact Fin.zero_ne_one ((P.cut_side 0).symm.trans (he.trans (P.cut_side 1)))

namespace BridgePartition
variable {G : StableGraphCode S} {e : Fin G.edgeCount} (P : G.BridgePartition e)
/-- Original vertices belonging to the selected component. -/
abbrev Vertex (b : Fin 2) := {v // P.side v = b}
/-- Original external labels whose vertices belong to the component. -/
abbrev Mark (b : Fin 2) := {s // P.side (G.legVertex s) = b}
/-- Surviving edges whose endpoints belong to the component. -/
abbrev Edge (b : Fin 2) := {j : {j : Fin G.edgeCount // j ≠ e} // P.side (G.endpoint j.val 0) = b}

/-- A finite vertex presentation for the component. -/
abbrev vertices (b : Fin 2) := Fintype.equivFin (P.Vertex b)
/-- A finite edge presentation for the component. -/
abbrev edges (b : Fin 2) := Fintype.equivFin (P.Edge b)

/-- Original vertex incident to a retained marking or to the newly exposed branch. -/
def atMark (b : Fin 2) : Option (P.Mark b) → P.Vertex b
  | none => ⟨G.endpoint e b, P.cut_side b⟩
  | some s => ⟨G.legVertex s.val, s.property⟩

/-- The endpoint of a retained edge as a vertex of its component. -/
def atEdge (b : Fin 2) (j : P.Edge b) (i : Fin 2) : P.Vertex b :=
  ⟨G.endpoint j.val.val i, (P.edge_side _ j.val.property i).trans j.property⟩

/-- Number the component vertex that supports a marking. -/
abbrev codeLeg (b : Fin 2) (s : Option (P.Mark b)) := P.vertices b (P.atMark b s)
/-- Endpoint map in the finite component presentation. -/
abbrev codeEdge (b : Fin 2) (j : Fin (Fintype.card (P.Edge b))) (i : Fin 2) :=
  P.vertices b (P.atEdge b ((P.edges b).symm j) i)

private theorem component_paths (b : Fin 2) {x y} (p : G.AwayPath e x y) (hx : P.side x = b) :
    ∀ hy : P.side y = b, Relation.ReflTransGen
      (fun v w ↦ ∃ j, (P.codeEdge b j 0 = v ∧ P.codeEdge b j 1 = w) ∨
        (P.codeEdge b j 1 = v ∧ P.codeEdge b j 0 = w))
      (P.vertices b ⟨x, hx⟩) (P.vertices b ⟨y, hy⟩) := by
  induction p with
  | refl => exact fun _ ↦ .refl
  | @tail z y p step ih =>
    intro hy
    have hz := ((P.same _ _).mp (.single step)).trans hy
    apply (ih hz).tail
    obtain ⟨j, hj⟩ := step
    rcases hj with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
    · let k : P.Edge b := ⟨j, (congrArg P.side h₀).trans hz⟩
      refine ⟨P.edges b k, Or.inl ⟨?_, ?_⟩⟩
      all_goals simp only [codeEdge, Equiv.symm_apply_apply]; apply congrArg (P.vertices b)
      · exact Subtype.ext h₀
      · exact Subtype.ext h₁
    · let k : P.Edge b := ⟨j, (congrArg P.side h₀).trans hy⟩
      refine ⟨P.edges b k, Or.inr ⟨?_, ?_⟩⟩
      all_goals simp only [codeEdge, Equiv.symm_apply_apply]; apply congrArg (P.vertices b)
      · exact Subtype.ext h₁
      · exact Subtype.ext h₀

private abbrev Flags (b : Fin 2) :=
  Option (P.Mark b) ⊕ Fin (Fintype.card (P.Edge b)) × Fin 2

private def oldFlag (b : Fin 2) : P.Flags b → S ⊕ Fin G.edgeCount × Fin 2
  | .inl none => .inr (e, b)
  | .inl (some s) => .inl s.val
  | .inr (j, i) => .inr (((P.edges b).symm j).val.val, i)

private theorem oldFlag_injective (b : Fin 2) : Function.Injective (P.oldFlag b) := by
  rintro ((_ | s) | ⟨j,i⟩) ((_ | t) | ⟨k,a⟩) h
  · rfl
  · cases h
  · exact (((P.edges b).symm k).val.property (congrArg Prod.fst (Sum.inr.inj h)).symm).elim
  · cases h
  · exact congrArg (fun s ↦ Sum.inl (some s)) (Subtype.ext (Sum.inl.inj h))
  · cases h
  · exact (((P.edges b).symm j).val.property (congrArg Prod.fst (Sum.inr.inj h))).elim
  · cases h
  · have hp : (((P.edges b).symm j).val.val, i) = (((P.edges b).symm k).val.val, a) := Sum.inr.inj h
    have hj : j = k := (P.edges b).symm.injective
      (Subtype.ext (Subtype.ext (congrArg Prod.fst hp)))
    have hi : i = a := congrArg (fun p : Fin G.edgeCount × Fin 2 ↦ p.2) hp
    exact congrArg Sum.inr (Prod.ext hj hi)

private abbrev originalInc :=
  Sum.elim G.legVertex (fun p : Fin G.edgeCount × Fin 2 ↦ G.endpoint p.1 p.2)
private abbrev cutInc (b : Fin 2) :=
  Sum.elim (P.codeLeg b) (fun p : Fin (Fintype.card (P.Edge b)) × Fin 2 ↦ P.codeEdge b p.1 p.2)

private theorem incidence (b : Fin 2) (f : P.Flags b) :
    ((P.vertices b).symm (P.cutInc b f)).val = originalInc (P.oldFlag b f) := by
  rcases f with (_ | s) | ⟨j,i⟩ <;> exact congrArg Subtype.val ((P.vertices b).symm_apply_apply _)

private theorem oldFlag_surj (b : Fin 2) (f : S ⊕ Fin G.edgeCount × Fin 2)
    (hf : P.side (originalInc f) = b) : ∃ z, P.oldFlag b z = f := by
  rcases f with s | ⟨j,i⟩
  · exact ⟨.inl (some ⟨s,hf⟩), rfl⟩
  · by_cases h : j = e
    · subst j
      have he : i = b := (P.cut_side i).symm.trans hf
      exact ⟨.inl none, congrArg (fun k ↦ Sum.inr (e,k)) he.symm⟩
    · let k : P.Edge b := ⟨⟨j,h⟩, (P.edge_side j h i).symm.trans hf⟩
      exact ⟨.inr (P.edges b k,i), by simp only [oldFlag, Equiv.symm_apply_apply]; rfl⟩

private theorem component_stable (b : Fin 2) (v : Fin (Fintype.card (P.Vertex b))) :
    3 ≤ 2 * G.genus ((P.vertices b).symm v).val +
      Fintype.card {s // P.codeLeg b s = v} +
      Fintype.card {p : Fin (Fintype.card (P.Edge b)) × Fin 2 // P.codeEdge b p.1 p.2 = v} := by
  let u := (P.vertices b).symm v
  have h (z : P.Flags b) : P.cutInc b z = v ↔ originalInc (P.oldFlag b z) = u.val := by
    rw [← P.incidence b z]
    exact ((Subtype.val_injective.comp (P.vertices b).symm.injective).eq_iff).symm
  let f : {z // P.cutInc b z = v} → {z // originalInc z = u.val} :=
    fun z ↦ ⟨P.oldFlag b z.val, (h z.val).mp z.property⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun x y hxy ↦ Subtype.ext (P.oldFlag_injective b (congrArg Subtype.val hxy))
    · rintro ⟨y,hy⟩
      obtain ⟨z,hz⟩ := P.oldFlag_surj b y ((congrArg P.side hy).trans u.property)
      exact ⟨⟨z,(h z).mpr (hz ▸ hy)⟩, Subtype.ext hz⟩
  have hc := Fintype.card_congr
    (Equiv.subtypeSum.symm.trans ((Equiv.ofBijective f hf).trans Equiv.subtypeSum))
  rw [Fintype.card_sum, Fintype.card_sum] at hc
  change Fintype.card {s // P.codeLeg b s = v} +
    Fintype.card {p : Fin (Fintype.card (P.Edge b)) × Fin 2 // P.codeEdge b p.1 p.2 = v} =
    Fintype.card {s // G.legVertex s = u.val} +
    Fintype.card {p : Fin G.edgeCount × Fin 2 // G.endpoint p.1 p.2 = u.val} at hc
  rw [Nat.add_assoc, hc, ← Nat.add_assoc]
  exact G.stable u.val

/-- The stable component on branch `b` of the separating normalization. -/
def component (b : Fin 2) : StableGraphCode (Option (P.Mark b)) where
  vertexCount := Fintype.card (P.Vertex b)
  edgeCount := Fintype.card (P.Edge b)
  vertexCount_pos := Fintype.card_pos_iff.mpr ⟨P.atMark b none⟩
  genus v := G.genus ((P.vertices b).symm v).val
  legVertex := P.codeLeg b
  endpoint := P.codeEdge b
  connected v w := by
    let x := (P.vertices b).symm v
    let y := (P.vertices b).symm w
    have h := component_paths P b ((P.same x.val y.val).mpr (x.property.trans y.property.symm))
      x.property y.property
    change Relation.ReflTransGen _ (P.vertices b x) (P.vertices b y) at h
    simpa only [x,y,Equiv.apply_symm_apply] using h
  stable := by exact component_stable P b

/-- An ordered binary partition presents a finite or infinite type as the sum of its fibers. -/
def sideEquiv {X : Type} (side : X → Fin 2) :
    {x // side x = 0} ⊕ {x // side x = 1} ≃ X where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun x := if h : side x = 0 then .inl ⟨x, h⟩ else .inr ⟨x, by omega⟩
  left_inv := by
    rintro (⟨x,h⟩ | ⟨x,h⟩)
    · simp only [Sum.elim_inl, dif_pos h]
    · simp only [Sum.elim_inr, dif_neg (show side x ≠ 0 by omega)]
  right_inv x := by dsimp only; split <;> rfl

/-- Removing the component tag restores each marking's original external label. -/
def labels : P.Mark 0 ⊕ P.Mark 1 ≃ S := sideEquiv (fun s ↦ P.side (G.legVertex s))

/-- Glued vertex numbers correspond to the original vertices, with local indices removed. -/
def vertexNumbering : Fin (Fintype.card (P.Vertex 0) + Fintype.card (P.Vertex 1)) ≃
    Fin G.vertexCount :=
  finSumFinEquiv.symm.trans (((P.vertices 0).symm.sumCongr (P.vertices 1).symm).trans
    (sideEquiv P.side))

/-- The first vertex block embeds by forgetting its component tag. -/
theorem vertex_left (v : Fin (Fintype.card (P.Vertex 0))) :
    P.vertexNumbering (finSumFinEquiv (.inl v)) = ((P.vertices 0).symm v).val := by
  simp only [vertexNumbering, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
    Sum.map_inl]; rfl

/-- The second vertex block embeds by forgetting its component tag. -/
theorem vertex_right (v : Fin (Fintype.card (P.Vertex 1))) :
    P.vertexNumbering (finSumFinEquiv (.inr v)) = ((P.vertices 1).symm v).val := by
  simp only [vertexNumbering, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
    Sum.map_inr]; rfl

/-- Local edge indices followed by the cut edge recover the original edge numbering. -/
def edgeNumbering : Fin (Fintype.card (P.Edge 0) + Fintype.card (P.Edge 1) + 1) ≃
    Fin G.edgeCount :=
  let old := finSumFinEquiv.symm.trans (((P.edges 0).symm.sumCongr (P.edges 1).symm).trans
    (sideEquiv (fun j : {j : Fin G.edgeCount // j ≠ e} ↦ P.side (G.endpoint j.val 0))))
  finSuccEquivLast.trans (old.optionCongr.trans (Equiv.optionSubtypeNe e))

theorem edge_last : P.edgeNumbering (Fin.last _) = e := by
  simp only [edgeNumbering, Equiv.trans_apply, finSuccEquivLast_last, Equiv.optionCongr_apply,
    Option.map_none, Equiv.optionSubtypeNe_none]

/-- The first surviving edge block embeds into the original edge numbering. -/
theorem edge_left (j : Fin (Fintype.card (P.Edge 0))) :
    P.edgeNumbering (finSumFinEquiv (.inl j)).castSucc = ((P.edges 0).symm j).val.val := by
  simp only [edgeNumbering, Equiv.trans_apply, finSuccEquivLast_castSucc, Equiv.optionCongr_apply,
    Option.map_some, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.optionSubtypeNe_some]; rfl

/-- The second surviving edge block embeds into the original edge numbering. -/
theorem edge_right (j : Fin (Fintype.card (P.Edge 1))) :
    P.edgeNumbering (finSumFinEquiv (.inr j)).castSucc = ((P.edges 1).symm j).val.val := by
  simp only [edgeNumbering, Equiv.trans_apply, finSuccEquivLast_castSucc, Equiv.optionCongr_apply,
    Option.map_some, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.optionSubtypeNe_some]; rfl

/-- The incidence comparison for the two reassembled components. -/
def reglueIso : ((P.component 0).separating (P.component 1)).Iso (G.relabel P.labels.symm) where
  vertexEquiv := P.vertexNumbering
  edgeEquiv := P.edgeNumbering
  branchEquiv := fun _ ↦ Equiv.refl _
  legVertex_comm := by
    rintro (s | t)
    · change P.vertexNumbering (finSumFinEquiv (.inl (P.vertices 0 (P.atMark 0 (some s))))) = _
      rw [P.vertex_left, Equiv.symm_apply_apply]; rfl
    · change P.vertexNumbering (finSumFinEquiv (.inr (P.vertices 1 (P.atMark 1 (some t))))) = _
      rw [P.vertex_right, Equiv.symm_apply_apply]; rfl
  genus_comm := by
    intro v
    obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective v
    rcases v with v | v
    · change G.genus (P.vertexNumbering (finSumFinEquiv (.inl v))) =
        Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv (.inl v)))
      rw [P.vertex_left, Equiv.symm_apply_apply]; rfl
    · change G.genus (P.vertexNumbering (finSumFinEquiv (.inr v))) =
        Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv (.inr v)))
      rw [P.vertex_right, Equiv.symm_apply_apply]; rfl
  endpoint_comm := by
    intro j i
    change P.vertexNumbering (separatingEndpoint _ _ j i) = G.endpoint (P.edgeNumbering j) i
    cases j using Fin.lastCases with
    | last =>
      fin_cases i
      · simp only [separatingEndpoint, Fin.lastCases_last]
        exact (P.vertex_left (P.vertices 0 (P.atMark 0 none))).trans
          ((congrArg Subtype.val ((P.vertices 0).symm_apply_apply (P.atMark 0 none))).trans
            (congrArg (fun k ↦ G.endpoint k 0) P.edge_last.symm))
      · simp only [separatingEndpoint, Fin.lastCases_last]
        exact (P.vertex_right (P.vertices 1 (P.atMark 1 none))).trans
          ((congrArg Subtype.val ((P.vertices 1).symm_apply_apply (P.atMark 1 none))).trans
            (congrArg (fun k ↦ G.endpoint k 1) P.edge_last.symm))
    | cast j =>
      obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
      rcases j with j | j
      · simp only [separatingEndpoint, Fin.lastCases_castSucc, Equiv.symm_apply_apply, Sum.elim_inl]
        let v := P.atEdge 0 ((P.edges 0).symm j) i
        exact (P.vertex_left (P.vertices 0 v)).trans
          ((congrArg Subtype.val ((P.vertices 0).symm_apply_apply v)).trans
            (congrArg (fun k ↦ G.endpoint k i) (P.edge_left j).symm))
      · simp only [separatingEndpoint, Fin.lastCases_castSucc, Equiv.symm_apply_apply, Sum.elim_inr]
        let v := P.atEdge 1 ((P.edges 1).symm j) i
        exact (P.vertex_right (P.vertices 1 v)).trans
          ((congrArg Subtype.val ((P.vertices 1).symm_apply_apply v)).trans
            (congrArg (fun k ↦ G.endpoint k i) (P.edge_right j).symm))

end BridgePartition
end StableGraphCode

namespace DecoratedStableGraph
open StableGraphCode
variable {S : Type} [Fintype S] (G : DecoratedStableGraph S) {e : Fin G.graph.edgeCount}
    (P : G.graph.BridgePartition e)

/-- The cut moves the designated half-edge power to the new external marking on each side. -/
def cutSeparating (b : Fin 2) : DecoratedStableGraph (Option (P.Mark b)) where
  graph := P.component b
  kappaPower v := G.kappaPower ((P.vertices b).symm v).val
  halfEdgePsiPower j := G.halfEdgePsiPower ((P.edges b).symm j).val.val
  legPsiPower := Option.elim' (G.halfEdgePsiPower e b) (fun s ↦ G.legPsiPower s.val)

/-- Restoring the separating edge recovers the original graph, including all kappa and
cotangent powers, with original external labels identified by the component partition. -/
def reglueSeparatingCut :
    ((G.cutSeparating P 0).separating (G.cutSeparating P 1)).Iso (G.relabel P.labels.symm) where
  graphIso := P.reglueIso
  legPsiPower_comm := by rintro (s | t) <;> rfl
  kappaPower_comm := by
    intro v k
    obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective v
    rcases v with v | v
    · change G.kappaPower (P.vertexNumbering (finSumFinEquiv (.inl v))) k =
        (Sum.elim (G.cutSeparating P 0).kappaPower (G.cutSeparating P 1).kappaPower
          (finSumFinEquiv.symm (finSumFinEquiv (.inl v)))) k
      rw [P.vertex_left, Equiv.symm_apply_apply]; rfl
    · change G.kappaPower (P.vertexNumbering (finSumFinEquiv (.inr v))) k =
        (Sum.elim (G.cutSeparating P 0).kappaPower (G.cutSeparating P 1).kappaPower
          (finSumFinEquiv.symm (finSumFinEquiv (.inr v)))) k
      rw [P.vertex_right, Equiv.symm_apply_apply]; rfl
  halfEdgePsiPower_comm := by
    intro j i
    change G.halfEdgePsiPower (P.edgeNumbering j) i = _
    cases j using Fin.lastCases with
    | last =>
      fin_cases i
      · exact (congrArg (fun j ↦ G.halfEdgePsiPower j 0) P.edge_last).trans
          (separating_halfEdgePsi_last_zero (G.cutSeparating P 0) (G.cutSeparating P 1)).symm
      · exact (congrArg (fun j ↦ G.halfEdgePsiPower j 1) P.edge_last).trans
          (separating_halfEdgePsi_last_one (G.cutSeparating P 0) (G.cutSeparating P 1)).symm
    | cast j =>
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
      rcases j with j | j
      · exact (congrArg (fun k ↦ G.halfEdgePsiPower k i) (P.edge_left j)).trans
          (separating_halfEdgePsi_left (G.cutSeparating P 0) (G.cutSeparating P 1) j i).symm
      · exact (congrArg (fun k ↦ G.halfEdgePsiPower k i) (P.edge_right j)).trans
          (separating_halfEdgePsi_right (G.cutSeparating P 0) (G.cutSeparating P 1) j i).symm

/-- Cut an arbitrary disconnecting edge and reglue on the original external label type. -/
def normalizeSeparatingIso (e : Fin G.graph.edgeCount) (h : ¬ G.graph.ConnectedAway e) :
    let Q := G.graph.bridgePartition e h
    (((G.cutSeparating Q 0).separating (G.cutSeparating Q 1)).relabel Q.labels).Iso G := by
  let Q := G.graph.bridgePartition e h
  let iso := (G.reglueSeparatingCut Q).relabel Q.labels
  simpa only [relabel_trans, Equiv.symm_trans_self, relabel_refl] using iso

/-- The two normalized components have total genera adding to the genus of the original graph. -/
theorem cutSeparating_totalGenus :
    G.graph.totalGenus = (G.cutSeparating P 0).graph.totalGenus +
      (G.cutSeparating P 1).graph.totalGenus := by
  have he := P.reglueIso.totalGenus_eq
  rw [StableGraphCode.separating_totalGenus, StableGraphCode.relabel_totalGenus] at he
  exact he.symm

/-- Cutting a separating edge lowers the total formal codimension by exactly one. -/
theorem cutSeparating_codimension :
    G.codimension = (G.cutSeparating P 0).codimension + (G.cutSeparating P 1).codimension + 1 := by
  have he := (G.reglueSeparatingCut P).codimension_eq
  rw [separating_codimension, relabel_codimension] at he
  exact he.symm

end DecoratedStableGraph
end AxiomaticGW
