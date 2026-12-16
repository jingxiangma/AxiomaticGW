/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRefinementExternalPsi
public import AxiomaticGW.GKM.GiventalSeparatingExternalPsi

/-! # External powers in the separating common-refinement comparison

The discrepancy on a graph carrying external cotangents factors through the
discrepancy of the graph before multiplying those cotangents. This applies in
every genus and does not require a geometric realization of higher nodal products.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalMarkedExternalPsi
open GiventalRefinementPacket GiventalRefinementSeparatingRealization GiventalBoundaryType
open scoped TensorProduct
variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {S : Type} [Fintype S] (B : OrderedBoundary S) (h : left B ≠ right B)
    (s : StableArity B.graph.totalGenus S) (P : PsiClasses C)
    (Y : StrataRealization C B.graph.totalGenus S)
    (ZL : StrataRealization C (B.graph.genus (left B)) (Option (Mark B (left B))))
    (ZR : StrataRealization C (B.graph.genus (right B)) (Option (Mark B (right B))))
    (hY : Y.LegPsiCompatible P s) (hL : ZL.LegPsiCompatible P (factor_stable B h B.first))
    (hR : ZR.LegPsiCompatible P (factor_stable B h (Equiv.swap 0 1 B.first)))
attribute [local instance] strataRealizationModule

include hY hL hR in
/-- Both the geometric restriction and the orbit sum acquire the same two
component monomials. Their full discrepancy therefore factors in cohomology. -/
theorem separating_discrepancy_addLegPsi (x : TautologicalStratum B.graph.totalGenus S)
    (k : S → ℕ) :
    let L := realize B ZL ZR h
    geometricPullback B C h (Y.map (StrataModule.basis (x.addLegPsi k))) -
        L (extend K (rawBasis (x.addLegPsi k) B)) =
      (geometricPullback B C h (Y.map (StrataModule.basis x)) - L (extend K (rawBasis x B))) *
        (P.monomial _ _ (factor_stable B h B.first) (sidePowers B (left B) k) ⊗ₜ[K]
         P.monomial _ _ (factor_stable B h (Equiv.swap 0 1 B.first))
           (sidePowers B (right B) k)) := by
  dsimp only
  rw [Y.map_addLegPsi P s hY, map_mul, geometricPullback_monomial,
    GiventalRefinementExternalPsi.rawBasis_addLegPsi, extend_shift,
    realize_separating_shift B ZL ZR h P hL hR, sub_mul]

include hY hL hR in
/-- A geometric comparison on a single input stratum extends to every
monomial in its labelled external cotangent classes. -/
theorem separating_comparison_addLegPsi (x : TautologicalStratum B.graph.totalGenus S)
    (k : S → ℕ) (hx : geometricPullback B C h (Y.map (StrataModule.basis x)) =
      realize B ZL ZR h (extend K (rawBasis x B))) :
    geometricPullback B C h (Y.map (StrataModule.basis (x.addLegPsi k))) =
      realize B ZL ZR h (extend K (rawBasis (x.addLegPsi k) B)) := by
  apply sub_eq_zero.mp
  rw [separating_discrepancy_addLegPsi B h s P Y ZL ZR hY hL hR x k, hx, sub_self, zero_mul]

end AxiomaticGW.GKM.GiventalMarkedExternalPsi
