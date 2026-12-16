/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNodeBasisTransport
public import AxiomaticGW.GKM.GiventalNodeFactorization
public import AxiomaticGW.GKM.GiventalNovikovNodeTensor
public import AxiomaticGW.GKM.GiventalSurfaceInverseMetric

/-! # Separating graph weights in the submitted surface basis

A pair of decorated graph orbits with one distinguished flag each gives a
bilinear observable on the retained Novikov states. Its contraction agrees in
the idempotent and submitted bases before extracting any curve coefficient.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified
open Matrix GiventalGraphAction GiventalNodeFactorization GiventalNovikovEdge
  GiventalNovikovGraphAction GiventalNovikovNodeTensor

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n l r : ℕ}
    {g h u : ι → NovikovSeries D K} {P Q η : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    {S U : Type} [Fintype S] [Fintype U]

/-- Use the projected rational coefficients when transporting the two flag weights. -/
local instance separatingWeightsAlgebra : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

/-- The graph weight as a linear functional of the state at the separating flag. -/
private def flagWeight (c : GiventalNovikovJet.Certified D E n g h R T)
    (x : TautologicalStratum l (Option S)) (a : S → ι → NovikovSeries D K) :
    (ι → Coefficients D K E) →ₗ[Coefficients D K E] Coefficients D K E := by
  classical
  exact ((quotientFactors c).stratumTensor (quotientLeg D E g h R) (fun _ _ _ ↦ rfl) x).toLinearMap
    (Option.elim' 0 (fun s j ↦ project D E (a s j))) none

private theorem flagWeight_apply (c : GiventalNovikovJet.Certified D E n g h R T)
    (x : TautologicalStratum l (Option S)) (a : S → ι → NovikovSeries D K)
    (v : ι → Coefficients D K E) (ins : Option S → ι → NovikovSeries D K)
    (hv : ∀ i, v i = project D E (ins none i)) (ha : ∀ s, a s = ins (some s)) :
    flagWeight c x a v = (factors c).stratumCoefficient x ins := by
  classical
  rw [flagWeight, MultilinearMap.toLinearMap_apply, Factors.stratumTensor_apply,
    ← stratumCoefficient_project]
  apply congrArg ((quotientFactors c).stratumCoefficient x)
  funext t i
  cases t with
  | none => rw [Function.update_self, hv]
  | some s => rw [Function.update_of_ne (Option.some_ne_none s), Option.elim'_some, ha]

private theorem flagWeight_single (c : GiventalNovikovJet.Certified D E n g h R T)
    (x : TautologicalStratum l (Option S)) (a : S → ι → NovikovSeries D K) (i : ι) :
    flagWeight c x a (Pi.single i 1) = (factors c).stratumCoefficient x (insertFlag i a) := by
  refine flagWeight_apply c x a _ _ ?_ (fun _ ↦ rfl)
  intro j
  by_cases eq : j = i <;>
    simp only [insertFlag, Option.elim'_none, Pi.single_apply, eq, ↓reduceIte, map_zero, map_one]

private theorem flagWeight_column (c : GiventalNovikovJet.Certified D E n g h R T)
    (x : TautologicalStratum l (Option S)) (a : S → ι → NovikovSeries D K) (j : ι) :
    flagWeight c x (fun s ↦ P *ᵥ a s) (P.map (project D E) *ᵥ Pi.single j 1) =
      (factors c).stratumCoefficient x (fun s ↦ P *ᵥ insertFlag j a s) := by
  refine flagWeight_apply c x _ _ _ ?_ (fun _ ↦ rfl)
  intro i
  simp only [insertFlag, Option.elim'_none, Matrix.mulVec_single_one, col_apply, Matrix.map_apply]

/-- For a pair of graph orbits, contracting matching idempotents equals inserting
the two submitted basis states against the full inverse surface metric. -/
theorem separating_basis_weight (frame : Certified D E g P Q η u)
    (c : GiventalNovikovJet.Certified D E n g h R T)
    (x : TautologicalStratum l (Option S)) (y : TautologicalStratum r (Option U))
    (a : S → ι → NovikovSeries D K) (b : U → ι → NovikovSeries D K) :
    (∑ i, project D E (h i) *
      ((factors c).stratumCoefficient x (insertFlag i (fun s ↦ P *ᵥ a s)) *
       (factors c).stratumCoefficient y (insertFlag i (fun t ↦ P *ᵥ b t)))) =
      ∑ j, ∑ k, frame.surfaceInverseMetric c j k *
        ((factors c).stratumCoefficient x (fun s ↦ P *ᵥ insertFlag j a s) *
         (factors c).stratumCoefficient y (fun t ↦ P *ᵥ insertFlag k b t)) := by
  let tensor := (LinearMap.mul (Coefficients D K E) (Coefficients D K E)).compl₁₂
    (flagWeight c x (fun s ↦ P *ᵥ a s)) (flagWeight c y (fun t ↦ P *ᵥ b t))
  simpa only [tensor, LinearMap.compl₁₂_apply, LinearMap.mul_apply', flagWeight_single,
    flagWeight_column, surfaceInverseMetric] using
    GiventalNodeBasisTransport.contract (P.map (project D E))
      (Q.map (project D E)) (inverse_of_coeffs frame.forwardInverse)
      (fun i ↦ project D E (h i)) tensor

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
