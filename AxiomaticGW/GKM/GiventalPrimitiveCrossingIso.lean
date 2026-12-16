/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalPrimitiveBridge

/-! # Transporting a distinguished color change

A decorated graph isomorphism transports the contribution of each chosen
edge separately. Reversing the two flags exchanges both the cotangent powers
and the colors. The complement omits exactly the transported edge, so no
cancellation of a possibly zero classical edge weight is needed.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalPrimitiveCrossingIso

open GiventalGraphAction (Factors jet_bounds)
open GiventalNovikovEdge (Coefficients)
open GiventalPrimitiveVariation (vertex leg edge complement edgeTerm)
open GiventalPrimitiveBridge (crossing bridge colors_at_edge Diagonal)

variable {B K ι W : Type*} [AddCancelCommMonoid B] [CommRing K]
    {D : EffectiveCurveMonoid B} {E N : ℕ} {β : B} (hb : β ∈ D.bounded E)
    (J : Factors N (Coefficients D K E) ι W)
    {S : Type} [Fintype S] {G H : DecoratedStableGraph S}
    (φ : G.Iso H) (hd : G.codimension ≤ N) (a : S → W)

include hd in
private theorem edge_iso (c : Fin H.graph.vertexCount → ι) (e : Fin G.graph.edgeCount) :
    edge J G (c ∘ φ.graphIso.vertexEquiv) e = edge J H c (φ.graphIso.edgeEquiv e) ∧
    ((c ∘ φ.graphIso.vertexEquiv) (G.graph.endpoint e 0) =
      (c ∘ φ.graphIso.vertexEquiv) (G.graph.endpoint e 1) ↔
      c (H.graph.endpoint (φ.graphIso.edgeEquiv e) 0) =
      c (H.graph.endpoint (φ.graphIso.edgeEquiv e) 1)) := by
  have cases : ∀ b : Fin 2 ≃ Fin 2, (b 0 = 0 ∧ b 1 = 1) ∨ (b 0 = 1 ∧ b 1 = 0) := by
    decide
  have h0 := φ.halfEdgePsiPower_comm e 0
  have h1 := φ.halfEdgePsiPower_comm e 1
  simp only [edge, Function.comp_apply, φ.graphIso.endpoint_comm]
  rcases cases (φ.graphIso.branchEquiv e) with ⟨b0, b1⟩ | ⟨b0, b1⟩
  · simp only [b0, b1] at h0 h1 ⊢
    rw [h0, h1]
    exact ⟨rfl, trivial⟩
  · simp only [b0, b1] at h0 h1 ⊢
    rw [h0, h1]
    exact ⟨J.swap _ _ (((jet_bounds G).2.2 e).trans hd) _ _, eq_comm⟩

include hd in
private theorem complement_iso (c : Fin H.graph.vertexCount → ι) (e : Fin G.graph.edgeCount) :
    complement J G (c ∘ φ.graphIso.vertexEquiv) a e =
      complement J H c a (φ.graphIso.edgeEquiv e) := by
  have hκ (v) : H.kappaPower (φ.graphIso.vertexEquiv v) = G.kappaPower v :=
    Finsupp.ext (φ.kappaPower_comm v)
  unfold complement
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · apply Fintype.prod_equiv φ.graphIso.vertexEquiv
    intro v
    simp only [vertex, Function.comp_apply, φ.graphIso.genus_comm, hκ]
  · refine Finset.prod_congr rfl fun s _ ↦ ?_
    simp only [leg, Function.comp_apply, φ.graphIso.legVertex_comm, φ.legPsiPower_comm]
  · apply Finset.prod_equiv φ.graphIso.edgeEquiv
    · intro k
      simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, Equiv.apply_eq_iff_eq]
    · intro k _
      rw [(edge_iso J φ hd c k).1]

variable [DecidableEq ι]

include hd in
/-- Transport a single colored crossing, including the test that the two
projectors differ. No other edge needs to be diagonal for this identity. -/
theorem crossing_iso (c : Fin H.graph.vertexCount → ι) (e : Fin G.graph.edgeCount) :
    crossing hb J G (c ∘ φ.graphIso.vertexEquiv) a e =
      crossing hb J H c a (φ.graphIso.edgeEquiv e) := by
  obtain ⟨hw, hc⟩ := edge_iso J φ hd c e
  simp only [crossing, hc, edgeTerm, complement_iso J φ hd a c e, hw]

include hd in
/-- The color sum attached to the distinguished edge is independent of its
graph representative and flag orientation, at any retained curve class. -/
theorem bridge_iso [Fintype ι] (hJ : Diagonal J) (e : Fin G.graph.edgeCount) :
    bridge hb J G a e = bridge hb J H a (φ.graphIso.edgeEquiv e) := by
  have hd' : H.codimension ≤ N := φ.codimension_eq ▸ hd
  rw [← colors_at_edge hb J G a hJ hd, ← colors_at_edge hb J H a hJ hd']
  symm
  apply Fintype.sum_equiv (Equiv.arrowCongr φ.graphIso.vertexEquiv.symm (Equiv.refl ι))
  intro c
  exact (crossing_iso hb J φ hd a c e).symm

end AxiomaticGW.GKM.GiventalPrimitiveCrossingIso
