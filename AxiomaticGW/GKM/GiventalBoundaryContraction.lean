/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalBoundaryLifts

/-!
# Contraction to the vertices of a prescribed input graph

Glue points in the same connected component of the edges contracted by a paired flag map.
The quotient is the input's vertex set exactly when the incidences of all retained flags
induce the same equivalence relation. This criterion gives the vertex map, even if the input
is edgeless. The external markings and genus at each contracted component can then be tested
against the supplied input graph.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalBoundaryContraction
open GiventalNodeOrbits GiventalBoundaryLifts
variable {S U : Type} [Fintype S] [Fintype U]
variable {G : DecoratedStableGraph S} {H : DecoratedStableGraph U}

abbrev Vertex (G : DecoratedStableGraph S) := Fin G.graph.vertexCount

/-- Incidence at a specified numbered flag. -/
abbrev atFlag (G : DecoratedStableGraph S) (t : Flag G) : Vertex G :=
  G.graph.endpoint t.1 t.2

theorem in_range_input (m : Maps G H) (t : Flag G) :
    t ∈ Set.range m.input ↔ t.1 ∈ Set.range m.inputEdges := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u.1, (m.input_edge u).symm⟩
  · rintro ⟨i, hi⟩
    by_cases hb : (m.input (i, 0)).2 = t.2
    · exact ⟨(i, 0), Prod.ext hi hb⟩
    · have flip : ∀ x y : Fin 2, x ≠ y → Equiv.swap 0 1 x = y := by decide +kernel
      exact ⟨mate (i, 0), (m.paired (i, 0)).trans (Prod.ext hi (flip _ _ hb))⟩

/-- Adjacency in a contracted vertex fibre uses precisely the edges omitted by the input. -/
def ContractedAdj (m : Maps G H) (v w : Vertex G) : Prop :=
  ∃ j : Fin G.graph.edgeCount, j ∉ Set.range m.inputEdges ∧
    ((G.graph.endpoint j 0 = v ∧ G.graph.endpoint j 1 = w) ∨
      (G.graph.endpoint j 1 = v ∧ G.graph.endpoint j 0 = w))

/-- The path relation of the omitted edges on the original vertex numbering. -/
abbrev Fiber (m : Maps G H) := Relation.ReflTransGen (ContractedAdj m)

theorem fiber_symm (m : Maps G H) {v w : Vertex G} (h : Fiber m v w) : Fiber m w v := by
  induction h with
  | refl => exact .refl
  | tail _ adj ih =>
    apply ih.head
    obtain ⟨j, hj, h | h⟩ := adj
    · exact ⟨j, hj, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨j, hj, Or.inl ⟨h.2, h.1⟩⟩

/-- The two extremities of the distinguished boundary edge, allowing a loop. -/
def AtBoundary (m : Maps G H) (v : Vertex G) : Prop :=
  v = G.graph.endpoint m.boundary.1 0 ∨ v = G.graph.endpoint m.boundary.1 1

/-- In a generic refinement the sole candidate for contraction is the boundary edge.
Thus its two endpoint vertices comprise the only possible nonsingleton fibre. -/
theorem fiber_iff (m : Maps G H) (v w : Vertex G) :
    Fiber m v w ↔ v = w ∨
      m.boundary.1 ∉ Set.range m.inputEdges ∧ AtBoundary m v ∧ AtBoundary m w := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ adj ih =>
      obtain ⟨j, hj, ends⟩ := adj
      have he := (m.jointCover j).resolve_right hj
      subst j
      have ends' : AtBoundary m _ ∧ AtBoundary m _ := ends.elim
        (fun h ↦ ⟨Or.inl h.1.symm, Or.inr h.2.symm⟩)
        (fun h ↦ ⟨Or.inr h.1.symm, Or.inl h.2.symm⟩)
      exact Or.inr ⟨hj, ih.elim (fun h ↦ h ▸ ends'.1) (fun h ↦ h.2.1), ends'.2⟩
  · rintro (rfl | ⟨he, hv, hw⟩)
    · exact .refl
    · rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
      · exact .refl
      · exact .single ⟨_, he, Or.inl ⟨rfl, rfl⟩⟩
      · exact .single ⟨_, he, Or.inr ⟨rfl, rfl⟩⟩
      · exact .refl

/-- The retained flags reach every component through just the omitted edges, whenever the
input has an edge. -/
theorem reaches_input (m : Maps G H) (base : Flag H) (v : Vertex G) :
    ∃ t : Flag H, Fiber m (atFlag G (m.input t)) v := by
  induction G.graph.connected (atFlag G (m.input base)) v with
  | refl => exact ⟨base, .refl⟩
  | tail _ adj ih =>
    obtain ⟨j, hj⟩ := adj
    by_cases he : j ∈ Set.range m.inputEdges
    · obtain h | h := hj
      · obtain ⟨t, ht⟩ := (in_range_input m (j, 1)).mpr he
        exact ⟨t, (ht ▸ h.2 ▸ Relation.ReflTransGen.refl)⟩
      · obtain ⟨t, ht⟩ := (in_range_input m (j, 0)).mpr he
        exact ⟨t, (ht ▸ h.2 ▸ Relation.ReflTransGen.refl)⟩
    · obtain ⟨t, ht⟩ := ih
      exact ⟨t, ht.tail ⟨j, he, hj⟩⟩

/-- Two retained flags lie over the same input vertex exactly when the omitted edges
connect their incident refinement vertices. -/
def Incidence (m : Maps G H) : Prop := ∀ t u : Flag H,
  Fiber m (atFlag G (m.input t)) (atFlag G (m.input u)) ↔ atFlag H t = atFlag H u

/-- The vertex map of a graph contraction, with specified flag incidence and connected fibres. -/
structure VertexMap (m : Maps G H) where
  toFun : Vertex G → Vertex H
  incident : ∀ t : Flag H, toFun (atFlag G (m.input t)) = atFlag H t
  same : ∀ v w : Vertex G, Fiber m v w ↔ toFun v = toFun w
  onto : Function.Surjective toFun

/-- The flag condition follows from every vertex contraction with the stated fibres. -/
theorem VertexMap.incidence {m : Maps G H} (f : VertexMap m) : Incidence m := by
  intro t u
  rw [f.same, f.incident, f.incident]

/-- Every vertex is incident to an internal flag of a connected graph having an edge. -/
theorem exists_flag_at (base : Flag H) (v : Vertex H) : ∃ t : Flag H, atFlag H t = v := by
  cases H.graph.connected (atFlag H base) v with
  | refl => exact ⟨base, rfl⟩
  | tail _ h =>
    obtain ⟨j, hj | hj⟩ := h
    · exact ⟨(j, 1), hj.2⟩
    · exact ⟨(j, 0), hj.2⟩

/-- A connected graph with no internal edges has just one vertex. -/
theorem edgeless_vertex_eq (he : ¬ Nonempty (Flag H)) (v w : Vertex H) : v = w := by
  cases H.graph.connected v w with
  | refl => rfl
  | tail _ adj => exact (he ⟨(adj.choose, 0)⟩).elim

/-- Construct the map on actual numbered vertices from the flag criterion. -/
def vertexMap (m : Maps G H) (hc : Incidence m) : VertexMap m := by
  classical
  by_cases he : Nonempty (Flag H)
  · let anchor (v : Vertex G) := (reaches_input m he.some v).choose
    have path (v : Vertex G) : Fiber m (atFlag G (m.input (anchor v))) v :=
      (reaches_input m he.some v).choose_spec
    let f (v : Vertex G) := atFlag H (anchor v)
    have incident (t : Flag H) : f (atFlag G (m.input t)) = atFlag H t :=
      (hc _ _).mp (path _)
    refine ⟨f, incident, fun v w ↦ ⟨?_, ?_⟩, ?_⟩
    · intro h
      exact (hc _ _).mp (((path v).trans h).trans (fiber_symm m (path w)))
    · intro h
      exact ((fiber_symm m (path v)).trans ((hc _ _).mpr h)).trans (path w)
    · intro v
      obtain ⟨t, rfl⟩ := exists_flag_at he.some v
      exact ⟨atFlag G (m.input t), incident t⟩
  · let zero : Vertex H := ⟨0, H.graph.vertexCount_pos⟩
    refine ⟨fun _ ↦ zero, fun t ↦ (he ⟨t⟩).elim, fun v w ↦ ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩, ?_⟩
    · induction G.graph.connected v w with
      | refl => exact .refl
      | tail _ adj ih =>
        obtain ⟨j, hj⟩ := adj
        apply ih.tail
        exact ⟨j, fun ⟨i, _⟩ ↦ he ⟨(i, 0)⟩, hj⟩
    · intro w
      exact ⟨⟨0, G.graph.vertexCount_pos⟩, edgeless_vertex_eq he zero w⟩

/-- The vertex map is unique, including in the edgeless target case. -/
instance (m : Maps G H) : Subsingleton (VertexMap m) where
  allEq f g := by
    suffices h : f.toFun = g.toFun by cases f; cases g; congr
    funext v
    by_cases he : Nonempty (Flag H)
    · obtain ⟨t, ht⟩ := reaches_input m he.some v
      exact ((f.same _ _).mp ht).symm.trans <|
        (f.incident t).trans ((g.incident t).symm.trans ((g.same _ _).mp ht))
    · exact edgeless_vertex_eq he _ _

theorem vertexMap_iff (m : Maps G H) : Nonempty (VertexMap m) ↔ Incidence m :=
  ⟨fun ⟨f⟩ ↦ f.incidence, fun hc ↦ ⟨vertexMap m hc⟩⟩

/-- Actual quotient of refinement vertices by the edges contracted by the input map. -/
def fiberSetoid (m : Maps G H) : Setoid (Vertex G) where
  r := Fiber m
  iseqv := ⟨fun _ ↦ .refl, fiber_symm m, fun p q ↦ p.trans q⟩

/-- The contracted quotient has precisely the vertices of the prescribed graph. -/
def quotientVertices (m : Maps G H) (hc : Incidence m) :
    Quotient (fiberSetoid m) ≃ Vertex H := by
  let f := vertexMap m hc
  let v : Quotient (fiberSetoid m) → Vertex H :=
    Quotient.lift f.toFun (fun x y p ↦ (f.same x y).mp p)
  refine Equiv.ofBijective v ⟨?_, ?_⟩
  · intro x y
    induction x using Quotient.inductionOn with | _ x =>
    induction y using Quotient.inductionOn with | _ y =>
    exact fun h ↦ Quotient.sound ((f.same x y).mpr h)
  · intro w
    obtain ⟨u, hu⟩ := f.onto w
    exact ⟨Quotient.mk _ u, hu⟩

namespace VertexMap
variable {m : Maps G H} (f : VertexMap m)

/-- Vertices of the refinement over an original input vertex. -/
def verticesOver (w : Vertex H) : Finset (Vertex G) :=
  Finset.univ.filter (fun v ↦ f.toFun v = w)

open Classical in
/-- Contracted edges lying over the indicated input vertex. -/
def edgesOver (w : Vertex H) : Finset (Fin G.graph.edgeCount) :=
  Finset.univ.filter (fun j ↦ j ∉ Set.range m.inputEdges ∧ f.toFun (G.graph.endpoint j 0) = w)

/-- The arithmetic genus of the connected contracted component, including its first
Betti number. -/
def arithmeticGenus (w : Vertex H) : ℕ :=
  (∑ v ∈ f.verticesOver w, G.graph.genus v) + ((f.edgesOver w).card + 1 - (f.verticesOver w).card)

theorem mem_verticesOver (w : Vertex H) (v : Vertex G) :
    v ∈ f.verticesOver w ↔ f.toFun v = w := by
  simp only [verticesOver, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_edgesOver (w : Vertex H) (j : Fin G.graph.edgeCount) :
    j ∈ f.edgesOver w ↔ j ∉ Set.range m.inputEdges ∧ f.toFun (G.graph.endpoint j 0) = w := by
  classical
  simp only [edgesOver, Finset.mem_filter, Finset.mem_univ, true_and]

theorem verticesOver_boundary (h : m.boundary.1 ∉ Set.range m.inputEdges) :
    f.verticesOver (f.toFun (G.graph.endpoint m.boundary.1 0)) =
      {G.graph.endpoint m.boundary.1 0, G.graph.endpoint m.boundary.1 1} := by
  ext v
  rw [mem_verticesOver, ← f.same, fiber_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · exact fun hv ↦ hv.elim Or.inl (fun p ↦ p.2.1)
  · exact fun hv ↦ Or.inr ⟨h, hv, Or.inl rfl⟩

open Classical in
/-- Only contraction of a loop raises the genus above the sum of the refinement's
vertex genera. Merging the two endpoints of a nonloop contributes zero to the Betti number. -/
theorem arithmeticGenus_eq (w : Vertex H) :
    f.arithmeticGenus w = (∑ v ∈ f.verticesOver w, G.graph.genus v) +
      if m.boundary.1 ∉ Set.range m.inputEdges ∧ f.toFun (G.graph.endpoint m.boundary.1 0) = w ∧
        G.graph.endpoint m.boundary.1 0 = G.graph.endpoint m.boundary.1 1 then 1 else 0 := by
  classical
  unfold arithmeticGenus
  congr 1
  let v := G.graph.endpoint m.boundary.1 0
  let u := G.graph.endpoint m.boundary.1 1
  change (f.edgesOver w).card + 1 - (f.verticesOver w).card =
    if m.boundary.1 ∉ Set.range m.inputEdges ∧ f.toFun v = w ∧ v = u then 1 else 0
  by_cases he : m.boundary.1 ∉ Set.range m.inputEdges ∧ f.toFun v = w
  · have edges : f.edgesOver w = {m.boundary.1} := by
      ext j
      rw [mem_edgesOver, Finset.mem_singleton]
      exact ⟨fun h ↦ (m.jointCover j).resolve_right h.1, fun h ↦ h ▸ he⟩
    have vertices : f.verticesOver w = {v, u} := he.2 ▸ f.verticesOver_boundary he.1
    rw [edges, vertices, Finset.card_singleton]
    by_cases hl : v = u
    · rw [if_pos ⟨he.1, he.2, hl⟩, hl, Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
        Finset.card_singleton]
    · rw [Finset.card_insert_of_notMem (mt Finset.mem_singleton.mp hl), Finset.card_singleton,
        if_neg (fun h ↦ hl h.2.2)]
  · have edges : f.edgesOver w = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have hh := (f.mem_edgesOver w j).mp hj
      have hj := (m.jointCover j).resolve_right hh.1
      subst j
      exact he hh
    obtain ⟨v, hv⟩ := f.onto w
    have positive : 0 < (f.verticesOver w).card :=
      Finset.card_pos.mpr ⟨v, (f.mem_verticesOver w v).mpr hv⟩
    rw [edges, Finset.card_empty, if_neg (fun h ↦ he ⟨h.1, h.2.1⟩)]
    omega

end VertexMap

section Labels
variable {H : DecoratedStableGraph S}

/-- A contraction to the specified labelled input graph preserves old markings and gives
each input vertex the arithmetic genus of its connected fibre. Flag incidence and fibre
connectedness are enforced by the vertex map itself. -/
def ContractsTo (m : Maps G H) : Prop :=
  ∃ f : VertexMap m, (∀ s : S, f.toFun (G.graph.legVertex s) = H.graph.legVertex s) ∧
    ∀ w : Vertex H, f.arithmeticGenus w = H.graph.genus w

/-- Test a candidate common refinement directly from flag incidence, the original
marking labels and the genera on the quotient vertices. -/
theorem contractsTo_iff (m : Maps G H) :
    ContractsTo m ↔ ∃ hc : Incidence m,
      (∀ s : S, (vertexMap m hc).toFun (G.graph.legVertex s) = H.graph.legVertex s) ∧
      ∀ w : Vertex H, (vertexMap m hc).arithmeticGenus w = H.graph.genus w := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.incidence, Subsingleton.elim f (vertexMap m f.incidence) ▸ hf⟩
  · rintro ⟨hc, hf⟩
    exact ⟨vertexMap m hc, hf⟩

/-- The paired flag injection identifies the two branches of each retained input edge. -/
def inputBranches (m : Maps G H) (i : Fin H.graph.edgeCount) : Equiv.Perm (Fin 2) := by
  let f (b : Fin 2) := (m.input (i, b)).2
  have hi : Function.Injective f := by
    intro b c h
    have eq := m.input.injective (Prod.ext
      ((m.input_edge (i, b)).trans (m.input_edge (i, c)).symm) h)
    exact congrArg Prod.snd eq
  exact Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩

/-- On the shared-edge locus the contraction to the input is an isomorphism of
underlying stable graphs. It preserves all genera, every original marking and the
branch permutation given by the actual paired flag injection. -/
def sharedGraphIso (m : Maps G H) (hm : ContractsTo m)
    (he : m.boundary.1 ∈ Set.range m.inputEdges) :
    H.graph.Iso G.graph := by
  classical
  let f := hm.choose
  have vf : Function.Injective f.toFun := by
    intro v w hvw
    exact ((fiber_iff m v w).mp ((f.same v w).mpr hvw)).elim id (fun h ↦ (h.1 he).elim)
  let vertices := Equiv.ofBijective f.toFun ⟨vf, f.onto⟩
  let edges := GiventalBoundaryPair.commonEdges m.inputEdges _ m.jointCover he
  have genus (v : Vertex G) : G.graph.genus v = H.graph.genus (f.toFun v) := by
    have hs : f.verticesOver (f.toFun v) = {v} := by
      ext w
      rw [VertexMap.mem_verticesOver, vf.eq_iff, Finset.mem_singleton]
    have ha := f.arithmeticGenus_eq (f.toFun v)
    rw [if_neg (fun h ↦ h.1 he), hs, Finset.sum_singleton, Nat.add_zero] at ha
    exact ha.symm.trans (hm.choose_spec.2 _)
  refine { vertexEquiv := vertices.symm, edgeEquiv := edges, branchEquiv := inputBranches m
           legVertex_comm := fun s ↦ vertices.symm_apply_eq.mpr (hm.choose_spec.1 s).symm
           endpoint_comm := ?_, genus_comm := ?_ }
  · intro i b
    apply vertices.symm_apply_eq.mpr
    have hi := (f.incident (i, b)).symm
    change H.graph.endpoint i b = f.toFun (G.graph.endpoint (m.input (i, b)).1 (m.input (i, b)).2)
      at hi
    rw [m.input_edge (i, b)] at hi
    exact hi
  · intro w
    have h := genus (vertices.symm w)
    change G.graph.genus (vertices.symm w) = H.graph.genus (vertices (vertices.symm w)) at h
    rwa [vertices.apply_symm_apply] at h

end Labels
end AxiomaticGW.GKM.GiventalBoundaryContraction
