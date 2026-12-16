/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairClassDetection
public import AxiomaticGW.GKM.Fixtures.EllipticPairTopIntegral

/-! # Class equality at curve zero for two elliptic markings

Modulo the unit, the Hodge line and degree two, each of the two legs
cancels one of the translation and separating terms. The remaining
pieces are detected by the constant, linear and quadratic cotangent tests.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairClassicalComparison

open EquivariantCoefficients EllipticPairClassDetection
open EllipticPairVolumes (ellipticBoundary)
open GiventalEllipticTwoFrame (stable tail)
open GenusOnePsi (stableArity)
open BlowupQuantumIdempotents (Index)
open GiventalGraphAction (graphClass)
open ClassicalBernoulliLoop (certifiedJet)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (L : EllipticPairVolumes.Geometry G.forget G.sep G.irr G.psi)
    (H : HodgeCohFT.HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) stableArity).coeff 1 = G.psi.psi 1 _ stableArity 0)
    (R : EllipticPairTopVolumes.Operations G)

include L in
private theorem residual_bernoulli (A B : Index X → Coefficient) :
    residual G.irr (graphClass (certifiedJet X 2) 1 Z ![A, B]) = 0 := by
  have D := Realization.of_operations G
  have cut (n : ℕ) (hn : 1 < n) (z : C.H 1 (Fin 2)) (hz : z ∈ (C.H 1 (Fin 2)).degree n) :
      residual G.irr z = 0 := by
    rcases eq_or_lt_of_le (show 2 ≤ n from hn) with rfl | h
    · exact residual_top G.irr z hz
    · rw [C.eq_zero_of_dimension_lt 1 _ stable n z hz h, map_zero]
  have loop : residual G.irr (G.irr.push 0 _ stable 1) = 0 := by
    have h := residual_hodge G.irr
    rw [ellipticBoundary, map_smul] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  have bridge : Z.map (StrataModule.basis tail) = EllipticPairHodge.attach G.sep G.psi 0 0 1 := by
    rw [D.separating]
    simp only [EllipticPairHodge.attach, EllipticPairStabilization.rationalTail_eq,
      and_self, if_true]
    rfl
  rw [EllipticPairBernoulliDivisors.map_graph X 2 A B (by decide) Z _ cut]
  simp only [D.fundamental, D.kappa, D.cotangent, D.loop, bridge, residual_one,
    residual_kappa L, residual_psi L, loop, smul_zero, zero_add, add_zero, neg_smul,
    add_assoc, neg_add_cancel, add_neg_cancel]

include L hL R in
/-- For arbitrary ordered fixed-point states the curve-zero Bernoulli graph
equals the surface Hodge class. Only top-degree detection is required in
addition to the geometric operations and the one-marked Hodge identity. -/
theorem equality
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2, G.integration.integrate 1 _ stable z = 0 → z = 0)
    (v : Fin 2 → Index X → Coefficient) :
    graphClass (certifiedJet X 2) 1 Z v = (SurfaceHodgeCohFT.theory X H).omega 1 _ stable v := by
  have D := Realization.of_operations G
  have hv : ![v 0, v 1] = v := by funext t; fin_cases t <;> rfl
  refine eq_of_tests L detect _ _ ?_ (positive L Z X H hL D v 2 0 (by decide) (by decide))
    (single L Z X H hL D v 0) ?_
  · have graph := residual_bernoulli X G L (v 0) (v 1)
    have hodge := EllipticPairClassicalMoments.omega X L H hL (v 0) (v 1)
    rw [hv] at graph hodge
    rw [graph, hodge, map_sub, map_smul, map_smul, residual_one, residual_hodge,
      smul_zero, smul_zero, sub_zero]
  · have h := EllipticPairClassicalMoments.integral X L H hL (v 0) (v 1) 0 0
    rw [hv, show (![0, 0] : Fin 2 → ℕ) = (fun _ ↦ 0) by decide, G.psi.monomial_zero,
      mul_one] at h
    rw [EllipticPairTopIntegral.bernoulli G L R X v, h]
    rfl

end AxiomaticGW.GKM.EllipticPairClassicalComparison
