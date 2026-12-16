/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveClassicalGraph
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticWindow

/-! # The classical graph of the quadratic primitive window

At zero curve degree the quadratic loop coefficient is half the square
of the classical linear diagonal. The flat-unit equation determines the
cubic translation, so the entire graph agrees through dimension two.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow

open EquivariantCoefficients EquivariantCalibrationReplay Matrix GiventalNovikovClassical
open BlowupQuantumIdempotents (Index)
open GiventalNovikovJet (quadraticLoop)

variable (X : SurfaceTarget)

/-- At curve degree zero the three loop coefficients are the corresponding
coefficients of the formal toric Bernoulli exponential. -/
theorem loop_classical_two (n : ℕ) (hn : n ≤ 2) :
    (fun i j ↦ quadraticLoop X.effective (seriesLoop X) (quadraticSeries X) n i j 0) =
      GiventalJet.matrixCoeff (ClassicalBernoulliLoop.matrix X) n := by
  rcases show n = 0 ∨ n = 1 ∨ n = 2 by omega with rfl | rfl | rfl
  · exact loop_classical X 0 (Nat.zero_le _)
  · exact loop_classical X 1 (le_refl _)
  · funext i j
    change quadraticSeries X i j 0 = _
    rw [quadratic_zero]
    by_cases h : i = j
    · subst j
      simp only [GiventalJet.matrixCoeff, ClassicalBernoulliLoop.matrix, diagonal_apply_eq,
        ClassicalBernoulliLoop.quadratic_entry]
    · simp only [GiventalJet.matrixCoeff, ClassicalBernoulliLoop.matrix, diagonal_apply_ne _ h,
        map_zero]

/-- The zero-curve coefficient of the quadratic packet in surface coordinates
is the Bernoulli graph for the constant terms of the marked inputs. -/
theorem surfaceClass_zero_eq_bernoulli_two {S : Type} [Fintype S] {g : ℕ}
    {C : StableCurveCohomology Coefficient} (st : StableArity g S)
    (hd : StableArity.dimension g S ≤ 2) (Z : StrataRealization C g S)
    (a : S → Index X → NovikovSeries X.effective Coefficient) :
    (frame X).surfaceClass (certified_two X) 0
        (by rw [bounded_frame]; exact Finset.mem_insert_self ..) g Z a =
      GiventalGraphAction.graphClass
        (ClassicalBernoulliLoop.certifiedJet X (StableArity.dimension g S)) g Z
        (fun s ↦ (request X).restrictions *ᵥ fun j ↦ a s j 0) := by
  rw [surfaceClass_zero, forward_classical]
  exact graphClass_of_loop_agree X st hd Z ((certified_two X).classical X.effective)
    (ClassicalBernoulliLoop.certifiedJet X 2) _ (euler_classical X) (loop_classical_two X) _

end AxiomaticGW.GKM.PrimitiveNovikovWindow
