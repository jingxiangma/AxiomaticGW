/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalSharedEdgeRealization

/-! # Regluing a decorated coincident separating edge

The ordered components obtained from a decorated separating divisor glue back
to the input, with the external labels written as the sum of its two parts.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalCoincidentRegluing
open GiventalBoundaryType GiventalBoundaryLifts GiventalNodeOrbits
open GiventalSharedEdgeExpansion GiventalSharedEdgeRealization
open GiventalRefinementTerms GiventalRefinementOrbits GiventalRefinementEnumeration
open GiventalCorollaSeparatingRealization
open GiventalRefinementSeparatingRealization
variable {S : Type} [Fintype S] (B : OrderedBoundary S) (h : left B ≠ right B)

/-- Reglue any decoration of the prescribed ordered incidence on its two
externally labelled parts. Branch zero of the glue goes to the prescribed first flag. -/
theorem reglue_decorated (u : Exponent B) :
    TautologicalStratum.mk ((decorate (bare B.graph) u).relabel (labels B h).symm)
      (genus_sum B h).symm =
      (side B h u B.first).separating (side B h u (Equiv.swap 0 1 B.first)) := by
  let D := decorate (bare B.graph) u
  let cor (b : Fin 2) := DecoratedStableGraph.oneVertex _ _ (factor_stable B h b)
    (D.kappaPower (B.graph.endpoint B.edge b)) (powers B u b)
  let L := cor B.first
  let R := cor (Equiv.swap 0 1 B.first)
  let flip := Equiv.swap 0 B.first
  let v : Fin 2 ≃ B.Vertex := flip.trans (endpointEquiv B h)
  have vL : v 0 = left B := congrArg (B.graph.endpoint B.edge) (Equiv.swap_apply_left ..)
  have vr (i : Fin 2) : Equiv.swap 0 i 1 = Equiv.swap 0 1 i := by decide +revert +kernel
  have vR : v 1 = right B := congrArg (B.graph.endpoint B.edge) (vr B.first)
  let e : Fin 1 ≃ Fin B.graph.edgeCount := {
    toFun := fun _ ↦ B.edge, invFun := fun _ ↦ 0,
    left_inv := fun _ ↦ Subsingleton.elim .., right_inv := fun j ↦ (B.only j).symm }
  symm
  apply Quotient.sound
  change (L.separating R).Isomorphic (D.relabel (labels B h).symm)
  refine ⟨{
    graphIso := { vertexEquiv := v, edgeEquiv := e, branchEquiv := fun _ ↦ flip,
                  legVertex_comm := ?_, endpoint_comm := ?_, genus_comm := ?_ }
    kappaPower_comm := ?_, legPsiPower_comm := ?_, halfEdgePsiPower_comm := ?_ }⟩
  · rintro (s | s)
    · exact vL.trans s.property.symm
    · exact vR.trans s.property.symm
  · intro j b
    obtain rfl : j = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ j 0
    fin_cases b <;> rfl
  · intro w
    change Fin 2 at w
    fin_cases w
    · exact congrArg B.graph.genus vL
    · exact congrArg B.graph.genus vR
  · intro w j
    change Fin 2 at w
    fin_cases w
    · exact congrArg (fun x ↦ D.kappaPower x j) vL
    · exact congrArg (fun x ↦ D.kappaPower x j) vR
  · rintro (s | s) <;> rfl
  · intro j b
    obtain rfl : j = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ j 0
    fin_cases b
    · exact congrArg (fun a ↦ u (.flag (B.edge, a))) (Equiv.swap_apply_left 0 B.first)
    · exact congrArg (fun a ↦ u (.flag (B.edge, a))) (vr B.first)

/-- Relabel an independently numbered input graph onto the two component
marking types, preserving all its submitted exponents under the identification. -/
theorem reglue_input (D : DecoratedStableGraph S) (i : D.graph.Iso B.graph) :
    let u := exponents B i
    TautologicalStratum.mk (D.relabel (labels B h).symm)
      (i.totalGenus_eq.trans (genus_sum B h).symm) =
      (side B h u B.first).separating (side B h u (Equiv.swap 0 1 B.first)) := by
  let u := exponents B i
  let E := decorate (bare B.graph) u
  dsimp only
  trans TautologicalStratum.mk (E.relabel (labels B h).symm) (genus_sum B h).symm
  · exact Quotient.sound ⟨(decorationIso B D i).relabel (labels B h).symm⟩
  · exact reglue_decorated B h u

/-- The input's original numbering specializes the regluing formula without
an independently supplied isomorphism. -/
theorem self_reglue (D : DecoratedStableGraph S) (t : Flag D) (one : ∀ j, j = t.1)
    (sep : left (⟨D.graph, t.1, t.2, one⟩ : OrderedBoundary S) ≠ right ⟨D.graph, t.1, t.2, one⟩) :
    let B : OrderedBoundary S := ⟨D.graph, t.1, t.2, one⟩
    let u := exponents (H := D) B (StableGraphCode.Iso.refl D.graph)
    TautologicalStratum.mk (D.relabel (labels B sep).symm) (genus_sum B sep).symm =
      (side B sep u B.first).separating (side B sep u (Equiv.swap 0 1 B.first)) :=
  reglue_input _ sep D (StableGraphCode.Iso.refl D.graph)

end AxiomaticGW.GKM.GiventalCoincidentRegluing
