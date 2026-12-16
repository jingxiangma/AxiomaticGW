/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicConnection

/-! # Freedom of the primitive cubic diagonal

The equation following the quadratic loop fixes every off-diagonal
coefficient. At each primitive curve it allows independent changes on
the diagonal. Thus a separate observation of those entries suffices
for uniqueness, without any transport assumption at order four.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicDiagonal

open EquivariantCoefficients Matrix PrimitiveCubicConnection
open BlowupQuantumIdempotents (Index Direction)
open PrimitiveQuadraticLoop (Mat quadratic)
open PrimitiveCubicLoop (cubic)

variable (X : SurfaceTarget)

/-- A diagonal modification with zero classical part and independently
specified coefficients in every primitive direction. -/
def shift (s : Direction X → Index X → Coefficient) : Mat X :=
  diagonal fun i ↦ TrivSqZeroExt.inr fun d ↦ s d i

/-- The spectrum is simple, so the commutator fixes every entry
between distinct projectors. -/
theorem off_diagonal (Y : Mat X) (hY : ClassicalPart X 3 Y)
    (hQ : Equation X (quadratic X) Y) (d : Direction X) (i j : Index X) (hij : i ≠ j) :
    variation X d Y i j = variation X d (cubic X) i j := by
  have h₂ : ClassicalPart X 2 (quadratic X) := by
    intro k l
    simp only [PrimitiveQuadraticLoop.quadratic_constant, ClassicalBernoulliLoop.quadratic_entry]
  have h := (equation_iff X 2 _ _ h₂ hY).mp hQ d i j
  have hc := (equation_iff X 2 _ _ h₂ (cubic_classical X)).mp (cubic_equation X) d i j
  exact mul_left_cancel₀ (SemisimpleCalibration.gap_ne_zero X d i j hij)
    (h.trans hc.symm)

/-- The whole freedom in the cubic coefficient consists of diagonal
shifts, and every such shift preserves both prescribed data. -/
theorem solutions_iff (Y : Mat X) :
    ClassicalPart X 3 Y ∧ Equation X (quadratic X) Y ↔
      ∃ s, Y = cubic X + shift X s := by
  constructor
  · rintro ⟨hY, hQ⟩
    refine ⟨fun d i ↦ variation X d Y i i - variation X d (cubic X) i i, ?_⟩
    funext i j
    rw [Matrix.add_apply, shift]
    by_cases hij : i = j
    · subst j
      rw [diagonal_apply_eq]
      apply TrivSqZeroExt.ext
      · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inr, add_zero, hY, cubic_classical X]
      funext d
      rw [TrivSqZeroExt.snd_add, Pi.add_apply, TrivSqZeroExt.snd_inr, variation, variation,
        add_sub_cancel]
    rw [diagonal_apply_ne _ hij, add_zero]
    exact TrivSqZeroExt.ext ((hY i j).trans (cubic_classical X i j).symm)
      (funext fun d ↦ off_diagonal X Y hY hQ d i j hij)
  rintro ⟨s, rfl⟩
  constructor
  · intro i j
    simp only [Matrix.add_apply, TrivSqZeroExt.fst_add, shift, diagonal_apply,
      apply_ite TrivSqZeroExt.fst, TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_zero,
      ite_self, add_zero]
    exact cubic_classical X i j
  have hs : U X * shift X s = shift X s * U X := (commute_diagonal _ _).eq
  rw [Equation, Matrix.mul_add, Matrix.add_mul, hs, add_sub_add_right_eq_sub]
  exact cubic_equation X

/-- A determination of the primitive diagonal replaces the equation
at the next order in the uniqueness argument. -/
theorem eq_of_diagonal (Y : Mat X) (hY : ClassicalPart X 3 Y)
    (hQ : Equation X (quadratic X) Y)
    (hdiag : ∀ d i, variation X d Y i i = variation X d (cubic X) i i) :
    Y = cubic X := by
  funext i j
  apply TrivSqZeroExt.ext ((hY i j).trans (cubic_classical X i j).symm)
  funext d
  by_cases hij : i = j
  · subst j
    exact hdiag d i
  exact off_diagonal X Y hY hQ d i j hij

end AxiomaticGW.GKM.PrimitiveCubicDiagonal
