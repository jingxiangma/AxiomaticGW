/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalHandleTransverseMultiplicity
public import AxiomaticGW.GKM.GiventalSharedEdgeExpansion

/-! # Ordered self-pullback of a bare irreducible boundary in the formal graph module

The common-edge terms retain their signed cotangent excess. The remaining sum
runs over the two-loop and parallel incidences of the prescribed genus. Each
ordered cut flag contributes twice divided by the incidence automorphism order.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalHandleTransverse
open GiventalBoundaryLifts GiventalBoundaryContraction GiventalBoundaryType GiventalNodeOrbits
open GiventalRefinementTerms GiventalRefinementOrbits GiventalRefinementTransport
open GiventalRefinementEnumeration GiventalRefinementPacket GiventalSharedEdgeExpansion
variable {S : Type} [Fintype S] {G H : DecoratedStableGraph S}

private theorem no_contribution (mB : OrderedBoundary S)
    (he : H.graph.edgeCount = 1) (hv : H.graph.vertexCount = 1) (hb : mB.graph.vertexCount = 1)
    (eg : G.graph.edgeCount = 2) (hs : ¬ Shape G.graph) : numbered G H mB = 0 := by
  classical
  unfold numbered
  suffices hz : (∑ m : Maps G H with ContractsTo m ∧ Nonempty (mB.Contraction m.boundary),
      markedContribution m) = 0 by rw [hz, smul_zero]
  apply Finset.sum_eq_zero
  intro m hm
  obtain ⟨⟨f,_⟩,⟨b⟩⟩ := (Finset.mem_filter.mp hm).2
  exact (hs (shape m f b hv hb he (transverse_of_two m eg he))).elim

/-- The transverse weight of an entire bare incidence on the raw-input convention.
Distinct cut flags can give equal marked classes and are collected in the sum. -/
def rawWeight (Γ : StableGraphCode S) : MarkedClass S →₀ ℚ :=
  ((bare Γ).automorphismCount : ℚ)⁻¹ •
    ∑ t : Flag (bare Γ), (2 : ℕ) • Finsupp.single (term (bare Γ) t 0) (1 : ℚ)

attribute [local instance] StableGraphCode.isoFintype

open Classical in
/-- The full raw ordered-handle pullback for every genus and arity of a bare
one-loop divisor, as signed shared terms and normalized transverse incidences. -/
theorem rawBasis_bare (Γ : StableGraphCode S) (B : OrderedBoundary S)
    (hv : Γ.vertexCount = 1) (he : Γ.edgeCount = 1) (hb : B.graph.vertexCount = 1)
    (gb : B.graph.totalGenus = Γ.totalGenus) :
    rawBasis (TautologicalStratum.mk (bare Γ) rfl) B =
      (∑ i : Γ.Iso B.graph, signedExcess B (H := bare Γ) i (B.edge, B.first)) +
        ∑ y ∈ (candidates (bare Γ)).filter (fun y ↦ Shape y.out.1.graph),
          rawWeight y.out.1.graph := by
  classical
  rw [rawBasis_eq_shared_add_transverse B he gb, Finset.smul_sum]
  congr 1
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  have ec : y.edgeCount = y.out.1.graph.edgeCount := by
    conv_lhs => rw [← Quotient.out_eq y]
    rfl
  have cf : coefficient y (bare Γ) B = numbered (bare y.out.1.graph) (bare Γ) B := by
    conv_lhs => rw [← Quotient.out_eq y]
    rfl
  rw [ec, cf]
  by_cases hs : Shape y.out.1.graph
  · rw [if_pos hs, if_pos hs.1,
      numbered_bare (G := bare y.out.1.graph) Γ B hs hv he hb y.out.2 (y.out.2.trans gb.symm),
      rawWeight, smul_smul]
    congr 1
    have ha : ((bare Γ).automorphismCount : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (bare Γ).automorphismCount_pos.ne'
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  · rw [if_neg hs]
    split_ifs with eg
    · rw [no_contribution (G := bare y.out.1.graph) (H := bare Γ) B he hv hb eg hs, smul_zero]
    · rfl

end AxiomaticGW.GKM.GiventalHandleTransverse
