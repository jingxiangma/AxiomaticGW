/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNestedRefinementMultiplicity

/-! # The whole nested rational-tail expansion from one incidence representative

Every admissible incidence graph has the same labelled edges and vertices. When the
outer tail has genus zero, its two refined vertices have genus zero as well. This
identifies all incidences in the finite search with a single isomorphism class.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNestedRefinement.Nested
open GiventalNodeOrbits GiventalBoundaryLifts GiventalBoundaryContraction GiventalBoundaryType
open GiventalRefinementOrbits GiventalRefinementEnumeration GiventalRefinementTransport
variable {S : Type} [Fintype S] {G H D : DecoratedStableGraph S} {B : OrderedBoundary S}
  (d : Nested H B) (m : Maps G H) (f : VertexMap m)
  (hf : ∀ s, f.toFun (G.graph.legVertex s) = H.graph.legVertex s) (k : B.Contraction m.boundary)

include hf k in
/-- After the outer rational tail splits, both resulting genera vanish. -/
theorem genera (gen : ∀ w, f.arithmeticGenus w = H.graph.genus w)
    (rat : H.graph.genus (atFlag H (mate d.outer)) = 0) (i : Fin 3) :
    G.graph.genus (d.anchor i) = if i = 0 then H.graph.genus (atFlag H d.outer) else 0 := by
  classical
  by_cases hi : i = 0
  · subst i
    rw [if_pos rfl]
    have singleton : f.verticesOver (atFlag H d.outer) = {d.anchor 0} := by
      ext v
      rw [f.mem_verticesOver, Finset.mem_singleton]
      obtain ⟨i, rfl⟩ := (d.vertices m f hf k).surjective v
      change f.toFun (G.graph.legVertex (d.label i)) = _ ↔ d.anchor i = d.anchor 0
      rw [hf, d.inputLeg, (d.anchor_injective m f hf k).eq_iff]
      split_ifs with eq
      · exact ⟨fun _ ↦ eq, fun _ ↦ rfl⟩
      · exact ⟨fun h ↦ (d.split h.symm).elim, fun h ↦ (eq h).elim⟩
    have diff : G.graph.endpoint m.boundary.1 0 ≠ G.graph.endpoint m.boundary.1 1 := by
      intro eq
      apply d.cut
      rw [← k.first, ← k.second]
      have ends (a b : Fin 2) : G.graph.endpoint m.boundary.1 a =
          G.graph.endpoint m.boundary.1 b := by
        fin_cases a <;> fin_cases b <;> first | rfl | exact eq | exact eq.symm
      exact congrArg k.vertex (ends _ _)
    have w := gen (atFlag H d.outer)
    rwa [f.arithmeticGenus_eq, singleton, Finset.sum_singleton, if_neg (fun h ↦ diff h.2.2),
      Nat.add_zero] at w
  · rw [if_neg hi]
    have v : d.anchor (G := G) i ∈ f.verticesOver (atFlag H (mate d.outer)) := by
      rw [f.mem_verticesOver, anchor, hf, d.inputLeg, if_neg hi]
    have h := Finset.single_le_sum (fun (v : Vertex G) _ ↦ Nat.zero_le (G.graph.genus v)) v
    have w := gen (atFlag H (mate d.outer))
    rw [f.arithmeticGenus_eq, rat] at w
    omega

private def edgeFlag (i : Fin 2) : Flag G := if i = 0 then m.input d.outer else m.boundary

private def edges : Fin 2 ≃ Fin G.graph.edgeCount :=
  Equiv.ofBijective (fun i ↦ (edgeFlag d m i).1) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨by
      have ne : (m.input d.outer).1 ≠ m.boundary.1 := fun eq ↦
        (d.counts m f hf k).1 ⟨_, (m.input_edge d.outer).symm.trans eq⟩
      intro i j eq
      fin_cases i <;> fin_cases j <;> first | rfl | exact (ne eq).elim | exact (ne eq.symm).elim,
      by simp only [Fintype.card_fin, (d.counts m f hf k).2.1]⟩)

private def branch (i b : Fin 2) := Equiv.swap 0 (edgeFlag d m i).2 b
private def profile (i b : Fin 2) : Fin 3 := if i = 0 then (if b = 0 then 0 else 1)
  else (if b = 0 then 1 else 2)

private theorem incidence (i b : Fin 2) :
    G.graph.endpoint (edges d m f hf k i) (branch d m i b) = d.anchor (profile i b) := by
  obtain ⟨a,c,l,r⟩ := d.endpoints m f hf k
  have flip : ∀ v : Fin 2, Equiv.swap 0 v 1 = Equiv.swap 0 1 v := by decide +kernel
  fin_cases i <;> fin_cases b
  · change G.graph.endpoint (m.input d.outer).1 (Equiv.swap 0 (m.input d.outer).2 0) = d.anchor 0
    rw [Equiv.swap_apply_left]
    exact a
  · change G.graph.endpoint (m.input d.outer).1 (Equiv.swap 0 (m.input d.outer).2 1) = d.anchor 1
    rw [flip]
    exact (congrArg (atFlag G) (m.paired d.outer)).symm.trans c
  · change G.graph.endpoint m.boundary.1 (Equiv.swap 0 m.boundary.2 0) = d.anchor 1
    rw [Equiv.swap_apply_left]
    exact l
  · change G.graph.endpoint m.boundary.1 (Equiv.swap 0 m.boundary.2 1) = d.anchor 2
    rw [flip]
    exact r

include hf k in
/-- Rationality, the partition of every old marking and the ordered incidences determine
the isomorphism class of the bare common refinement. -/
theorem incidenceIso (gen : ∀ w, f.arithmeticGenus w = H.graph.genus w)
    (rat : H.graph.genus (atFlag H (mate d.outer)) = 0)
    (n : Maps D H) (u : VertexMap n)
    (hu : ∀ s, u.toFun (D.graph.legVertex s) = H.graph.legVertex s)
    (l : B.Contraction n.boundary) (ugen : ∀ w, u.arithmeticGenus w = H.graph.genus w) :
    Nonempty (G.graph.Iso D.graph) := by
  constructor
  let vg := d.vertices m f hf k
  let vd := d.vertices n u hu l
  let eg := edges d m f hf k
  let ed := edges d n u hu l
  let orientG (i : Fin 2) := Equiv.swap (0 : Fin 2) (edgeFlag d m i).2
  let orientD (i : Fin 2) := Equiv.swap (0 : Fin 2) (edgeFlag d n i).2
  refine {
    vertexEquiv := vg.symm.trans vd
    edgeEquiv := eg.symm.trans ed
    branchEquiv := fun j ↦ (orientG (eg.symm j)).symm.trans (orientD (eg.symm j))
    legVertex_comm := ?_
    endpoint_comm := ?_
    genus_comm := ?_ }
  · intro s
    rw [d.legVertex m f hf k, d.legVertex n u hu l]
    exact congrArg vd (vg.symm_apply_apply (d.region s))
  · intro j b
    obtain ⟨i, rfl⟩ := eg.surjective j
    obtain ⟨a, rfl⟩ := (orientG i).surjective b
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    change vd (vg.symm (G.graph.endpoint (eg i) (branch d m i a))) =
      D.graph.endpoint (ed i) (branch d n i a)
    rw [incidence d m f hf k, incidence d n u hu l]
    exact congrArg vd (vg.symm_apply_apply _)
  · intro v
    obtain ⟨i, rfl⟩ := vg.surjective v
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (d.genera n u hu l ugen rat i).trans (d.genera m f hf k gen rat i).symm

include d in
/-- Any admissible bare reference graph computes the full finite-search expansion
for a nested rational input tail. No selection or uniqueness hypothesis on the
other graphs in the search is required. -/
theorem expansion_eq_numbered {Γ : StableGraphCode S} (m : Maps (bare Γ) H)
    (hc : ContractsTo m) (k : B.Contraction m.boundary)
    (rat : H.graph.genus (atFlag H (mate d.outer)) = 0) :
    expansion H B = numbered (bare Γ) H B := by
  classical
  let target := TautologicalStratum.mk (bare Γ) (totalGenus (G := bare Γ) (H := H) m hc)
  change (∑ x ∈ candidates H, coefficient x H B) = _
  rw [Finset.sum_eq_single target]
  · rfl
  · intro x hx hne
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    induction y using Quotient.inductionOn with
    | _ P =>
      change numbered (bare P.1.graph) H B = 0
      unfold numbered
      suffices hz : (∑ n : Maps (bare P.1.graph) H
          with ContractsTo n ∧ Nonempty (B.Contraction n.boundary), markedContribution n) = 0 by
        rw [hz, smul_zero]
      apply Finset.sum_eq_zero
      intro n hn
      obtain ⟨⟨u, hu, ug⟩, ⟨l⟩⟩ := (Finset.mem_filter.mp hn).2
      obtain ⟨f, hf, fg⟩ := hc
      obtain ⟨a⟩ := d.incidenceIso n u hu l ug rat m f hf k fg
      exact (hne (Quotient.sound ⟨bareIso a⟩)).elim
  · exact fun hn ↦ (hn (eligible_mem m hc)).elim

open GiventalRefinementPacket in
/-- A decorated input has exactly the transferred decoration of its unique
numbered path. Orbit normalization and the two-edge search both disappear. -/
theorem rawBasis_eq_collect {Γ : StableGraphCode S} (m : Maps (bare Γ) H)
    (f : VertexMap m) (hf : ∀ s, f.toFun (Γ.legVertex s) = H.graph.legVertex s)
    (gen : ∀ w, f.arithmeticGenus w = H.graph.genus w) (k : B.Contraction m.boundary)
    (rat : H.graph.genus (atFlag H (mate d.outer)) = 0) :
    rawBasis (TautologicalStratum.mk H rfl) B = collect m f := by
  rw [rawBasis, onStratum_mk, d.expansion_eq_numbered m ⟨f, hf, gen⟩ k rat]
  exact d.numbered_eq_collect m f hf k gen

open GiventalRefinementPacket in
/-- The full pullback of the undecorated outer rational divisor is a single
coefficient-one path with its inner edge marked in the prescribed order. -/
theorem rawBasis_bare {Γ Δ : StableGraphCode S} (d : Nested (bare Δ) B)
    (m : Maps (bare Γ) (bare Δ)) (hc : ContractsTo m) (k : B.Contraction m.boundary)
    (rat : Δ.genus (atFlag (bare Δ) (mate d.outer)) = 0) :
    rawBasis (TautologicalStratum.mk (bare Δ) rfl) B =
      Finsupp.single (term (bare Γ) m.boundary 0) 1 := by
  rw [rawBasis, onStratum_mk, d.expansion_eq_numbered m hc k rat]
  obtain ⟨f, hf, gen⟩ := hc
  exact d.numbered_bare m f hf gen k

end AxiomaticGW.GKM.GiventalNestedRefinement.Nested
