/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalHandleTransverseExpansion

/-! # The ordered multiplicity of parallel handle refinements

On a two-edge parallel graph, fixing one oriented flag fixes the entire graph.
Consequently every orbit of marked outputs has the full graph automorphism
order. This also handles two unmarked components of equal genus. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalHandleParallel

open GiventalNodeOrbits GiventalRefinementOrbits GiventalRefinementTerms
open GiventalRefinementDecoration GiventalHandleTransverse
open GiventalBoundaryType GiventalRefinementTransport

variable {S : Type} [Fintype S]

private theorem perm_eq {n : ℕ} (hn : n = 2) (a b : Equiv.Perm (Fin n)) (i : Fin n)
    (h : a i = b i) : a = b := by
  subst n
  revert a b i
  decide +kernel

/-- On a parallel pair an automorphism is determined by the image of one flag. -/
theorem flag_injective (G : DecoratedStableGraph S) (he : G.graph.edgeCount = 2)
    (hp : ∀ j, Function.Bijective (G.graph.endpoint j)) (t : Flag G) :
    Function.Injective (fun a : G.Iso G ↦ flagIso a t) := by
  intro a b h
  have edge := perm_eq he a.graphIso.edgeEquiv b.graphIso.edgeEquiv t.1 (congrArg Prod.fst h)
  have branch := perm_eq rfl (a.graphIso.branchEquiv t.1) (b.graphIso.branchEquiv t.1) t.2
    (congrArg Prod.snd h)
  have vertex : a.graphIso.vertexEquiv = b.graphIso.vertexEquiv := by
    ext v
    obtain ⟨i, rfl⟩ := (hp t.1).surjective v
    rw [a.graphIso.endpoint_comm, b.graphIso.endpoint_comm, edge, branch]
  apply DecoratedStableGraph.Iso.ext
  apply StableGraphCode.Iso.ext vertex edge
  funext j
  apply Equiv.ext
  intro i
  apply (hp (b.graphIso.edgeEquiv j)).injective
  rw [← b.graphIso.endpoint_comm, ← vertex, a.graphIso.endpoint_comm, edge]

private theorem term_eq (Γ : StableGraphCode S) (t u : Flag (bare Γ)) :
    term (bare Γ) t 0 = term (bare Γ) u 0 ↔
      ∃ a : (bare Γ).Iso (bare Γ), flagIso a t = u := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Quotient.exact h
    exact ⟨⟨a.graphIso, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩, ha⟩
  · rintro ⟨a, rfl⟩
    exact Quotient.sound ⟨⟨a.graphIso, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩, rfl⟩

open Classical in
/-- Distinct cut flags yielding a given marked output are counted by the actual
automorphism group, including possible exchange of the two components. -/
theorem fibre_card (Γ : StableGraphCode S) (he : Γ.edgeCount = 2)
    (hp : ∀ j, Function.Bijective (Γ.endpoint j)) (t : Flag (bare Γ)) :
    (Finset.univ.filter fun u : Flag (bare Γ) ↦
      term (bare Γ) u 0 = term (bare Γ) t 0).card = (bare Γ).automorphismCount := by
  classical
  let G := bare Γ
  letI := DecoratedStableGraph.isoFintype G G
  let orbit := Finset.univ.filter (fun u : Flag G ↦ term G u 0 = term G t 0)
  let f (a : G.Iso G) : ↥orbit := ⟨flagIso a t,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((term_eq Γ t _).mpr ⟨a, rfl⟩).symm⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      exact flag_injective G he hp t (congrArg Subtype.val h)
    · intro u
      obtain ⟨a, ha⟩ := (term_eq Γ t u.val).mp (Finset.mem_filter.mp u.property).2.symm
      exact ⟨a, Subtype.ext ha⟩
  rw [← Fintype.card_coe orbit, DecoratedStableGraph.automorphismCount_eq_card]
  exact (Fintype.card_congr (Equiv.ofBijective f hf)).symm

open Classical in
/-- The weight in the full common-refinement expansion is two for each distinct
ordered marked parallel output, even when its unmarked vertices can be exchanged. -/
theorem rawWeight_parallel (Γ : StableGraphCode S) (he : Γ.edgeCount = 2)
    (hp : ∀ j, Function.Bijective (Γ.endpoint j)) :
    rawWeight Γ = ∑ z ∈ Finset.univ.image (fun t : Flag (bare Γ) ↦ term (bare Γ) t 0),
      Finsupp.single z (2 : ℚ) := by
  classical
  let G := bare Γ
  let f (t : Flag G) := term G t 0
  have hG : (G.automorphismCount : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr G.automorphismCount_pos.ne'
  rw [rawWeight]
  have maps : ∀ t ∈ (Finset.univ : Finset (Flag G)), f t ∈ Finset.univ.image f :=
    fun t ht ↦ Finset.mem_image_of_mem f ht
  rw [← Finset.sum_fiberwise_of_maps_to maps, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz
  have same : ∀ u ∈ Finset.univ.filter (fun u : Flag G ↦ f u = f t),
      (2 : ℕ) • Finsupp.single (term G u 0) (1 : ℚ) =
        (2 : ℕ) • Finsupp.single (f t) (1 : ℚ) := by
    intro u hu
    exact congrArg (fun z ↦ (2 : ℕ) • Finsupp.single z (1 : ℚ)) (Finset.mem_filter.mp hu).2
  rw [Finset.sum_congr rfl same, Finset.sum_const, fibre_card Γ he hp t,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hG, one_smul,
    ← Nat.cast_smul_eq_nsmul ℚ, Finsupp.smul_single]
  norm_num

open Classical in
/-- After raw-input normalization, each distinct ordered marked parallel output
has coefficient exactly two. This is independent of genus, markings and stabilizer size. -/
theorem raw_numbered (Γ Δ : StableGraphCode S) (B : OrderedBoundary S)
    (he : Γ.edgeCount = 2) (hv : Γ.vertexCount = 2) (hp : ∀ j, Function.Bijective (Γ.endpoint j))
    (dv : Δ.vertexCount = 1) (de : Δ.edgeCount = 1) (bv : B.graph.vertexCount = 1)
    (gd : Γ.totalGenus = Δ.totalGenus) (gb : Γ.totalGenus = B.graph.totalGenus) :
    ((bare Δ).automorphismCount : ℚ) • numbered (bare Γ) (bare Δ) B =
      ∑ z ∈ Finset.univ.image (fun t : Flag (bare Γ) ↦ term (bare Γ) t 0),
        Finsupp.single z (2 : ℚ) := by
  classical
  let G := bare Γ
  have hD : ((bare Δ).automorphismCount : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (bare Δ).automorphismCount_pos.ne'
  rw [GiventalHandleTransverse.numbered_bare Δ B ⟨he, Or.inr ⟨hv, hp⟩⟩ dv de bv gd gb,
    smul_smul]
  have cancel : ((bare Δ).automorphismCount : ℚ) *
      ((G.automorphismCount : ℚ) * ((bare Δ).automorphismCount : ℚ))⁻¹ =
      (G.automorphismCount : ℚ)⁻¹ := by field_simp
  rw [cancel]
  exact rawWeight_parallel Γ he hp

end AxiomaticGW.GKM.GiventalHandleParallel
