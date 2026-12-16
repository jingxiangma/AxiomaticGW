/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalFivePointTopFrameLabels

/-! # Weighted top-stratum sum on the five-pointed rational curve

The weights are raw intersection numbers. Any graph automorphism factors
remain part of the coefficient supplied to this sum.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalFivePointTopIntegral

open TautologicalStratum GiventalFivePointTopFrame

/-- The smooth, four-point decorated, and trivalent tree contributions.
Decorations on the three-point tail have zero weight. -/
def weight {A : Type*} [CommRing A] (f : TautologicalStratum 0 (Fin 5) → A) : A :=
  f (kappaGenerator 0 _ stable 2) + f (oneVertex 0 _ stable (Finsupp.single 1 2) 0) * 5 +
    (∑ i, f (kappaPsi i) * 3) + (∑ i, f (psiSq i)) + (∑ p, f (doublePsi p) * 2) +
    (∑ p, ∑ d, f (onMain p d)) + ∑ k, ∑ i, f (tree k i)

end AxiomaticGW.GKM.GiventalFivePointTopIntegral
