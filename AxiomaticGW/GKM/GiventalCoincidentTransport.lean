/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalCoincidentSplit

/-! # Transporting a decorated self-boundary between numbered presentations -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalCoincidentSplit

open GiventalNodeOrbits GiventalBoundaryLifts GiventalBoundaryType GiventalRefinementOrbits
open GiventalRefinementEnumeration GiventalRefinementTransport
variable {S : Type} [Fintype S]

open GiventalRefinementTerms GiventalSharedEdgeExpansion

private theorem exponents_id (B : OrderedBoundary S) (H : DecoratedStableGraph S)
    (i : H.graph.Iso B.graph) :
    let H' := decorate (bare B.graph) (exponents (H := H) B i)
    exponents (H := H') B (StableGraphCode.Iso.refl B.graph) = exponents (H := H) B i := by
  have ident : symbol (bareIso (StableGraphCode.Iso.refl B.graph)) = id := by
    funext a
    cases a <;> rfl
  change Finsupp.mapDomain (symbol (bareIso (StableGraphCode.Iso.refl B.graph)))
    (indices (decorate (bare B.graph) (exponents (H := H) B i))) = _
  rw [ident, Finsupp.mapDomain_id, indices_decorate]

/-- Independent edge, branch, and vertex numbering in the two input files is
allowed. The given incidence isomorphism carries the submitted decorations
before the two ordered cotangent insertions are formed. -/
theorem rawBasis_self_iso (H : DecoratedStableGraph S) (B : OrderedBoundary S)
    (i : H.graph.Iso B.graph)
    (sep : B.graph.endpoint B.edge B.first ≠ B.graph.endpoint B.edge (Equiv.swap 0 1 B.first))
    (anchors : Anchored (bare B.graph)) :
    GiventalRefinementPacket.rawBasis (TautologicalStratum.mk H i.totalGenus_eq) B =
      signedExcess (H := H) B i (B.edge, B.first) := by
  let H' := decorate (bare B.graph) (exponents (H := H) B i)
  let t : Flag H' := (B.edge, B.first)
  have changeInput : TautologicalStratum.mk H i.totalGenus_eq =
      TautologicalStratum.mk H' rfl := Quotient.sound ⟨decorationIso B H i⟩
  refine (congrArg (fun x ↦ GiventalRefinementPacket.rawBasis x B) changeInput).trans ?_
  refine (rawBasis_self H' t B.only sep anchors).trans ?_
  change signedExcess (H := H') B (StableGraphCode.Iso.refl B.graph) t = _
  unfold signedExcess
  rw [exponents_id B H i]
  rfl

end AxiomaticGW.GKM.GiventalCoincidentSplit
