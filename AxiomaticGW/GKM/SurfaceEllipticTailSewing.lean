/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticTailGeometry
public import AxiomaticGW.GKM.GiventalEllipticTailPullback
public import AxiomaticGW.GKM.SurfaceEllipticTailCut

/-! # Comparing the elliptic tail pullback and the contracted graph sums

In the one-dimensional normalization the only new cotangent is at the
elliptic flag. The self-intersection of the separating boundary supplies
its negative sign. The four surviving terms agree before integration.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovGraphAction

open GiventalEllipticTailGeometry GiventalEllipticTailCoefficients
open GiventalEllipticTwoFrame GiventalNovikovEdge GiventalNovikovJet
open StableArity (zero_option_fin_two)

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    {g h : ι → NovikovSeries D K}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    {C : StableCurveCohomology K}
    {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (c : Certified D E n g h R T) (hn : 1 ≤ n) (β : B) (hb : β ∈ D.bounded E)
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V) (H : Operations G)

/-- Both component graph sums have the same rational symmetry coefficients. -/
local instance ellipticTailRat : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

include hn H

/-- Pull back the class on the two original labels to the elliptic component
and its rational tail, retaining the entire Novikov coefficient at the node. -/
theorem ellipticTail_pull (a : Fin 2 → ι → NovikovSeries D K) :
    pull C (graphClass c β hb 1 Z a) =
    separatingCut c β hb G.ellipticComponent G.rationalComponent
      (a ∘ (finSumFinEquiv : Fin 0 ⊕ Fin 2 ≃ Fin 2) ∘ Sum.inl)
      (a ∘ (finSumFinEquiv : Fin 0 ⊕ Fin 2 ≃ Fin 2) ∘ Sum.inr) := by
  let out := (coeffAtLinear (K := K) (D := D) (E := E) ⟨β, hb⟩).toAddMonoidHom
  change pull C ((factors c).graphClass out 1 Z a) = _
  rw [pull_eq G _ hn out _ (kappa_pull G H) (psi_pull G) (tail_pull G H)
    (irreducible_pull G H), ellipticTail_cut c hn β hb _ G.elliptic_component_one
      _ G.rational_component_one, fundamental_sewing, kappa_sewing c hn,
    psi_sewing c hn, loop_sewing c hn]
  rfl

/-- The same equality on the disjoint union of the original component labels,
with the elliptic factor first as in the separating gluing law. -/
theorem ellipticTail_separating (a : Fin 0 ⊕ Fin 2 → ι → NovikovSeries D K) :
    C.separating 1 0 _ _ handleStable zero_option_fin_two
      (graphClass c β hb 1 G.ellipticSplit a) =
    separatingCut c β hb G.ellipticComponent G.rationalComponent
      (a ∘ Sum.inl) (a ∘ Sum.inr) := by
  rw [graphClass, split_graph G, ← graphClass, ellipticTail_pull c hn β hb G H]
  let e : Fin 0 ⊕ Fin 2 ≃ Fin 2 := finSumFinEquiv
  apply congrArg₂ (separatingCut c β hb G.ellipticComponent G.rationalComponent)
  · exact funext fun t ↦ congrArg a (Equiv.symm_apply_apply e (.inl t))
  · exact funext fun t ↦ congrArg a (Equiv.symm_apply_apply e (.inr t))

end AxiomaticGW.GKM.GiventalNovikovGraphAction
