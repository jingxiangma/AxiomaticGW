/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicWindow
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticClassical
public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoComparison
public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubicFlags

/-! # The unmarked zero-curve class inside a positive primitive packet

For this coefficient only the constant metric and loop enter. Flatness
determines the translation, and there are no marked inputs to transform.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow

open EquivariantCoefficients Matrix GiventalNovikovClassical
open BlowupQuantumIdempotents (Index)
open GiventalNovikovJet (cubicLoop)

variable (X : SurfaceTarget)

local notation "L" => cubicLoop X.effective (seriesLoop X) (quadraticSeries X) (cubicSeries X)

/-- The complete classical part of the primitive order-three loop. -/
theorem loop_classical_three (n : ℕ) (hn : n ≤ 3) :
    (fun i j ↦ L n i j 0) = GiventalJet.matrixCoeff (ClassicalBernoulliLoop.matrix X) n := by
  rcases show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega with rfl | rfl | rfl | rfl
  · exact loop_classical X 0 (by decide)
  · exact loop_classical X 1 (by decide)
  · exact loop_classical_two X 2 (by decide)
  funext i j
  change cubicSeries X i j 0 = _
  rw [cubic_zero]
  by_cases h : i = j
  · subst j
    simp only [GiventalJet.matrixCoeff, ClassicalBernoulliLoop.matrix, diagonal_apply_eq,
      GenusTwoClassicalCubic.cubic_entry]
  · simp only [GiventalJet.matrixCoeff, ClassicalBernoulliLoop.matrix, diagonal_apply_ne _ h,
      map_zero]

local notation "S" => NovikovSeries X.effective Coefficient

/-- The original packet tensor at the zero curve is the entire tangent Hodge class.
This conclusion does not require a geometric identification of the positive part. -/
theorem imported_genusTwoHodge {E : ℕ} {g h u : Index X → S}
    {P Q η : Matrix (Index X) (Index X) S}
    {R : ℕ → Matrix (Index X) (Index X) S} {T : ℕ → Index X → S}
    (F : GiventalNovikovFrame.Certified X.effective E g P Q η u)
    (c : GiventalNovikovJet.Certified X.effective E 3 g h R T) (hb : 0 ∈ X.effective.bounded E)
    (hh : ∀ i, h i 0 = seriesInverseNorm X i 0)
    (hr : ∀ n ≤ 3, ∀ i j, R n i j 0 = L n i j 0)
    {C : StableCurveCohomology Coefficient}
    {Z : ∀ g V, [Fintype V] → StrataRealization C g V}
    {G : GiventalSmallSplits.Geometry Z} (B : UnmarkedGenusTwo.Geometry G)
    (a : Fin 0 → Index X → Coefficient) :
    F.flatTensor c 0 hb 2 (Z 2 (Fin 0)) a =
      (SurfaceHodgeCohFT.theory X B.geometry.chern).omega 2 _
        (GiventalGenusTwoHandle.stable (Fin 0)) a := by
  rw [F.flatTensor_apply, surfaceClass_zero]
  refine (graphClass_of_loop_agree X (GiventalGenusTwoHandle.stable (Fin 0))
    (show StableArity.dimension 2 (Fin 0) ≤ 3 by decide) _ (c.classical X.effective)
    (ClassicalBernoulliLoop.certifiedJet X 3) (ClassicalBernoulliLoop.certifiedJet X 3)
    ((funext hh).trans (euler_classical X))
    (fun n hn ↦ (funext fun i ↦ funext (hr n hn i)).trans (loop_classical_three X n hn)) _).trans ?_
  exact (congrArg (GiventalGraphAction.graphClass (ClassicalBernoulliLoop.certifiedJet X 3)
    2 (Z 2 (Fin 0))) (Subsingleton.elim _ a)).trans (UnmarkedGenusTwo.comparison X a B)

end AxiomaticGW.GKM.PrimitiveNovikovWindow
