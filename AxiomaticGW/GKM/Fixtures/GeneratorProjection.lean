/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.OrdinarySmallQuantumGenerators
public import AxiomaticGW.GKM.GiventalNovikovClassical
public import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Algebra.Rat

/-! # Projection to one effective surface generator

Only the two ordered splittings with a zero summand contribute at a
generator. Its coefficient paired with the constant coefficient therefore
multiplies as a dual number even in a larger anticanonical energy window.
This keeps the full curve tuple, including the energy-two ruling of F₁.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GeneratorProjection

open SmallQuantumGeneratorComparison (generator)
open GiventalNovikovEdge (Coefficients rationalAlgebra)
open GiventalNovikovGraphAction (coeffAt coeffAt_project)
open GiventalNovikovClassical (augmentation)

variable (X : SurfaceTarget) (K : Type*) [CommRing K] (d : Fin (X.blowups + 1))

/-- The selected coordinate of the generator distinguishes it from zero. -/
theorem nonzero : generator X d ≠ 0 := by
  intro h
  simpa only [generator, Pi.single_eq_same, Pi.zero_apply, one_ne_zero] using congrFun h d

/-- Extract exactly the zero class and the chosen generator before truncation. -/
def extract : NovikovSeries X.effective K →+* DualNumber K where
  toFun f := ⟨f 0, f (generator X d)⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := TrivSqZeroExt.ext (NovikovSeries.coeff_C_zero X.effective 1)
    (NovikovSeries.coeff_C_ne X.effective (nonzero X d) 1)
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · exact map_mul (augmentation X.effective) f g
    · change NovikovSeries.coeff X.effective (generator X d) (f * g) =
        f 0 * g (generator X d) + f (generator X d) * g 0
      rw [NovikovSeries.coeff_mul, ← X.splittings_eq,
        OrdinarySmallQuantumGenerators.ordered_splittings, Finset.sum_insert,
        Finset.sum_singleton]
      · rfl
      · exact fun h ↦ nonzero X d (congrArg Prod.snd (Finset.mem_singleton.mp h))

/-- The scalar coordinate is evaluation at the zero curve. -/
theorem fst_extract (f : NovikovSeries X.effective K) : (extract X K d f).fst = f 0 := rfl

/-- The infinitesimal coordinate is evaluation at the full generator. -/
theorem snd_extract (f : NovikovSeries X.effective K) :
    (extract X K d f).snd = f (generator X d) := rfl

/-- Constant insertions have no moving part before the change of frame. -/
theorem extract_C (x : K) :
    extract X K d (NovikovSeries.C X.effective x) = TrivSqZeroExt.inl x :=
  TrivSqZeroExt.ext (NovikovSeries.coeff_C_zero X.effective x)
    (NovikovSeries.coeff_C_ne X.effective (nonzero X d) x)

variable {E : ℕ} (hb : generator X d ∈ X.effective.bounded E)

/-- The constant coefficient is retained for every anticanonical bound. -/
theorem zero_mem_window : 0 ∈ X.effective.bounded E :=
  (X.effective.mem_bounded _ _).mpr (by rw [map_zero]; exact Nat.zero_le _)

include hb in
/-- Projection from any quotient retaining the chosen generator. -/
def project : Coefficients X.effective K E →+* DualNumber K :=
  Ideal.Quotient.lift _ (extract X K d) fun _ hf ↦
    TrivSqZeroExt.ext (hf 0 (zero_mem_window X)) (hf _ hb)

/-- Projection commutes with passing to a finite energy quotient. -/
theorem project_mk (f : NovikovSeries X.effective K) :
    project X K d hb (GiventalNovikovEdge.project X.effective E f) = extract X K d f := rfl

/-- The first coordinate recovers the actual constant coefficient. -/
theorem fst_project (x : Coefficients X.effective K E) :
    (project X K d hb x).fst = coeffAt ⟨0, zero_mem_window X⟩ x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (coeffAt_project ⟨0, zero_mem_window X⟩ f).symm

/-- The second coordinate recovers the actual retained curve coefficient. -/
theorem snd_project (x : Coefficients X.effective K E) :
    (project X K d hb x).snd = coeffAt ⟨generator X d, hb⟩ x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (coeffAt_project ⟨generator X d, hb⟩ f).symm

variable [Algebra ℚ K]
/-- Rational scalars on the finite energy quotient used by the projection. -/
local instance : Algebra ℚ (Coefficients X.effective K E) := rationalAlgebra X.effective K E

/-- The rational weights of graph symmetries and translations are preserved. -/
theorem project_rational (q : ℚ) :
    project X K d hb (algebraMap ℚ (Coefficients X.effective K E) q) =
      algebraMap ℚ (DualNumber K) q :=
  (project X K d hb).map_rat_algebraMap q

end AxiomaticGW.GKM.GeneratorProjection
