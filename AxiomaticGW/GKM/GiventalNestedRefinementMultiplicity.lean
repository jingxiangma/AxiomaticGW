/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNestedRefinement

/-! # Rigidity and multiplicity of the marked nested path

The four ordered pairs of adjacent vertices in the path are distinct. Hence the labelled
vertices determine every flag of the refined graph, every automorphism and both lifts.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNestedRefinement.Nested
open GiventalNodeOrbits GiventalBoundaryLifts GiventalBoundaryContraction GiventalBoundaryType
variable {S : Type} [Fintype S] {G H : DecoratedStableGraph S} {B : OrderedBoundary S}
  (d : Nested H B) (m : Maps G H) (f : VertexMap m)
  (hf : ∀ s, f.toFun (G.graph.legVertex s) = H.graph.legVertex s)
  (k : B.Contraction m.boundary)

private theorem mate_mate (z : Flag G) : mate (mate z) = z :=
  Prod.ext rfl (Equiv.swap_apply_self _ _ _)

private def flags (i : Fin 4) : Flag G :=
  ![m.input d.outer, m.input (mate d.outer), m.boundary, mate m.boundary] i

private def start : Fin 4 → Fin 3 := ![0, 1, 1, 2]
private def stop : Fin 4 → Fin 3 := ![1, 0, 2, 1]

include d hf k in
/-- A flag is fixed by its ordered pair of incident vertices, including the vertex
at its opposite branch. In particular no loop or parallel edge can contribute. -/
theorem flag_injective : Function.Injective (fun z : Flag G ↦ (atFlag G z, atFlag G (mate z))) := by
  obtain ⟨a,b,c,h⟩ := d.endpoints m f hf k
  have incid (i : Fin 4) : (atFlag G (flags d m i), atFlag G (mate (flags d m i))) =
      (d.anchor (start i), d.anchor (stop i)) := by
    fin_cases i
    · exact Prod.ext a ((congrArg (atFlag G) (m.paired d.outer)).symm.trans b)
    · refine Prod.ext b ?_
      change atFlag G (mate (m.input (mate d.outer))) = d.anchor 0
      rw [m.paired, mate_mate]
      exact a
    · exact Prod.ext c h
    · exact Prod.ext h ((congrArg (atFlag G) (mate_mate m.boundary)).trans c)
  have unique : Function.Injective (fun i : Fin 4 ↦ (start i, stop i)) := by decide +kernel
  have inj := d.anchor_injective m f hf k
  have index {i j} (p : (d.anchor (G := G) (start i), d.anchor (stop i)) =
      (d.anchor (start j), d.anchor (stop j))) : i = j :=
    unique (Prod.ext (inj (congrArg Prod.fst p)) (inj (congrArg Prod.snd p)))
  have eq_flags : Function.Injective (flags d m) := by
    intro i j eq
    apply index
    rw [← incid, ← incid, eq]
  have size : Fintype.card (Fin 4) = Fintype.card (Flag G) := by
    simp only [Fintype.card_fin, Fintype.card_prod, (d.counts m f hf k).2.1]
  have onto := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨eq_flags, size⟩).2
  intro u v eq
  obtain ⟨i, rfl⟩ := onto u
  obtain ⟨j, rfl⟩ := onto v
  exact congrArg (flags d m) (index ((incid i).symm.trans (eq.trans (incid j))))

include d hf k in
/-- Old labels fix every vertex of the source. The path incidence fixes all edges and
branches, so the decoration-preserving source automorphism group has order one. -/
theorem source_automorphismCount : G.automorphismCount = 1 := by
  rw [DecoratedStableGraph.automorphismCount_eq_card]
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨DecoratedStableGraph.Iso.refl G, fun a ↦ ?_⟩
  have vfix (v : Vertex G) : a.graphIso.vertexEquiv v = v := by
    obtain ⟨i, rfl⟩ := (d.vertices m f hf k).surjective v
    exact a.graphIso.legVertex_comm (d.label i)
  have zfix (z : Flag G) : a • z = z := by
    apply d.flag_injective m f hf k
    apply Prod.ext
    · exact (a.graphIso.endpoint_comm z.1 z.2).symm.trans (vfix _)
    · change atFlag G (mate (a • z)) = atFlag G (mate z)
      rw [mate_smul]
      exact (a.graphIso.endpoint_comm (mate z).1 (mate z).2).symm.trans (vfix _)
  apply DecoratedStableGraph.Iso.ext
  exact StableGraphCode.Iso.ext (Equiv.ext vfix)
    (Equiv.ext (fun j ↦ congrArg Prod.fst (zfix (j, 0))))
    (funext (fun j ↦ Equiv.ext (fun b ↦ congrArg Prod.snd (zfix (j, b)))))

include d hf k in
/-- For the same numbered source, even distinct choices of quotient vertex maps give
the identical ordered lift and input flag embedding. -/
theorem maps_unique (u : Maps G H) (fu : VertexMap u)
    (hu : ∀ s, fu.toFun (G.graph.legVertex s) = H.graph.legVertex s)
    (ku : B.Contraction u.boundary) : m = u := by
  obtain ⟨a,b,c,h⟩ := d.endpoints m f hf k
  obtain ⟨a',b',c',h'⟩ := d.endpoints u fu hu ku
  have base : m.input d.outer = u.input d.outer := by
    apply d.flag_injective m f hf k
    exact Prod.ext (a.trans a'.symm) ((congrArg (atFlag G) (m.paired d.outer)).symm.trans
      (b.trans (b'.symm.trans (congrArg (atFlag G) (u.paired d.outer)))))
  apply Maps.ext (d.flag_injective m f hf k (Prod.ext (c.trans c'.symm) (h.trans h'.symm)))
  ext z : 1
  have first : z.1 = d.outer.1 := d.only _
  by_cases e : z.2 = d.outer.2
  · rw [Prod.ext first e]
    exact base
  · have flip : ∀ (x y : Fin 2), x ≠ y → x = Equiv.swap 0 1 y := by decide +kernel
    rw [show z = mate d.outer from Prod.ext first (flip _ _ e), m.paired, u.paired, base]

open GiventalRefinementOrbits GiventalRefinementTransport
include d hf k in
/-- On an admissible numbered incidence graph the raw normalization cancels the input
stabilizer. The entire summand is exactly the transferred decoration on its unique lift. -/
theorem numbered_eq_collect (gen : ∀ w, f.arithmeticGenus w = H.graph.genus w) :
    (H.automorphismCount : ℚ) • numbered G H B = collect m f := by
  classical
  have good : (Finset.univ.filter (fun u : Maps G H ↦ ContractsTo u ∧
      Nonempty (B.Contraction u.boundary))) = {m} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨fu, hu, _⟩, ⟨ku⟩⟩
      exact (d.maps_unique m f hf k u fu hu ku).symm
    · rintro rfl
      exact ⟨⟨f, hf, gen⟩, ⟨k⟩⟩
  rw [numbered, good, Finset.sum_singleton, d.source_automorphismCount m f hf k,
    Nat.cast_one, one_mul, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr H.automorphismCount_pos.ne'), one_smul,
    markedContribution_eq m f]

open GiventalRefinementDecoration in
/-- On an undecorated divisor the unique transverse lift has coefficient one, with
no branch cotangent classes and no stabilizer denominator. -/
theorem numbered_bare {Γ : StableGraphCode S} (d : Nested (bare Γ) B)
    (m : Maps G (bare Γ)) (f : VertexMap m)
    (hf : ∀ s, f.toFun (G.graph.legVertex s) = Γ.legVertex s)
    (gen : ∀ w, f.arithmeticGenus w = Γ.genus w) (k : B.Contraction m.boundary) :
    ((bare Γ).automorphismCount : ℚ) • numbered G (bare Γ) B =
      Finsupp.single (term G m.boundary 0) 1 := by
  classical
  rw [d.numbered_eq_collect m f hf k gen, collect]
  have poly : polynomial m f = 1 := by
    rw [polynomial, transfer, excess, if_neg (d.counts m f hf k).1]
    simp only [monomial, bare, Pi.zero_apply, pow_zero, Finset.prod_const_one,
      Finsupp.prod_zero_index, mul_one]
  rw [poly]
  simp only [MvPolynomial.support_one, Finset.sum_singleton, MvPolynomial.coeff_one, if_true]

end AxiomaticGW.GKM.GiventalNestedRefinement.Nested
