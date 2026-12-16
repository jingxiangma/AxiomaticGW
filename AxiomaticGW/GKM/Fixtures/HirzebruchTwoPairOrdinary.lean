/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairGW
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairTrace

/-! # Ordinary two-marked primaries on the exceptional double

The independent genus-one evaluator computes each ordered pair of primary
insertions at the full exceptional double. Specialization is applied to the
integral of the class, so the fundamental term may survive in cohomology.
-/

@[expose] public section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairStabilization (stable)
open SmallQuantumGeneratorComparison (state)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D₁" => SurfaceTarget.effective X
local notation "M" => Matrix (Fin 4) (Fin 4) (NovikovSeries D₁ Coefficient)
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)

/-- The two labels remain in their original order, both with power zero. -/
def primaryQuery (j l : Fin 4) : SurfaceQuery X :=
  ⟨1, β, [⟨state X j, 0⟩, ⟨state X l, 0⟩]⟩

/-- Kernel evaluation of the sixteen ordinary queries at twice the exceptional class. -/
theorem primary_ordinary (j l : Fin 4) :
    SurfaceGenusOne.queryValue? (primaryQuery j l) = some 0 := by
  fin_cases j <;> fin_cases l <;> decide +kernel

/-- A vanishing full equivariant integral gives the same answer as reconstruction. -/
theorem primary_specializes (j l : Fin 4) {v : Coefficient} (hv : v = 0) :
    Specializes v 0 ∧ SurfaceGenusOne.queryValue? (primaryQuery j l) = some 0 := by
  refine ⟨?_, primary_ordinary j l⟩
  rw [hv]
  simpa only [map_zero] using specializes_of_eq_polynomial 0 rfl

variable {g h u : Fin 4 → NovikovSeries D₁ Coefficient}
    {P Q η : M} {R : ℕ → M} {T : ℕ → Fin 4 → NovikovSeries D₁ Coefficient}
    (f : GiventalNovikovFrame.Certified D₁ 2 g P Q η u)
    (jet : GiventalNovikovJet.Certified D₁ 2 2 g h R T)
    {C : StableCurveCohomology Coefficient} (Z : StrataRealization C 1 (Fin 2))
    (I : StableCurveIntegration C)

/-- The specialization and ordinary query proofs use the very same ordered
basis pair and the primary class of the submitted packet at curve (2, 0). -/
theorem primary_result (j l : Fin 4)
    (h : I.integrate 1 _ stable
      (f.flatTensor jet β double_mem 1 Z ![Pi.single j 1, Pi.single l 1]) = 0) :
    Specializes (I.integrate 1 _ stable
      (f.flatTensor jet β double_mem 1 Z ![Pi.single j 1, Pi.single l 1])) 0 ∧
      SurfaceGenusOne.queryValue? (primaryQuery j l) = some 0 :=
  primary_specializes j l h

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked
