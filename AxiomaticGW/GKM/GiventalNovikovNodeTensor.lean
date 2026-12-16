/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGraphNode
public import AxiomaticGW.GKM.GiventalGraphTensor
public import AxiomaticGW.GKM.GiventalNovikovGraphAction

/-! # The two node insertions over the finite-energy Novikov ring

Fixing all old marked states in a graph coefficient leaves a bilinear form over the
retained Novikov ring on the two ordered branch states. Evaluation on projected series
recovers the certified graph coefficient at every codimension cutoff.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovNodeTensor
open GiventalGraphAction GiventalGraphNode GiventalNovikovJet GiventalNovikovEdge
  GiventalNovikovGraphAction

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E N genus : ℕ}
    {g h : ι → NovikovSeries D K} {R : ℕ → Matrix ι ι (NovikovSeries D K)}
    {T : ℕ → ι → NovikovSeries D K} {S : Type} [Fintype S]

local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

/-- The inverse leg acts linearly on states over the retained Novikov ring. -/
def quotientLeg (D : EffectiveCurveMonoid B) (E : ℕ) (g h : ι → NovikovSeries D K)
    (R : ℕ → Matrix ι ι (NovikovSeries D K)) (p : ℕ) (i : ι) :
    (ι → Coefficients D K E) →ₗ[Coefficients D K E] Coefficients D K E :=
  ∑ j, inverseLeg D E g h R p i j • LinearMap.proj j

/-- Certified graph factors evaluated directly on finite-energy states at the markings. -/
def quotientFactors (c : Certified D E N g h R T) :
    Factors N (Coefficients D K E) ι (ι → Coefficients D K E) where
  vertex := (factors c).vertex
  leg p i w := quotientLeg D E g h R p i w
  edge := (factors c).edge
  swap := (factors c).swap

/-- The graph coefficient descends to the energy quotient in every marked state. -/
theorem stratumCoefficient_project (c : Certified D E N g h R T)
    (x : TautologicalStratum genus S) (a : S → ι → NovikovSeries D K) :
    (quotientFactors c).stratumCoefficient x (fun s j ↦ project D E (a s j)) =
      (factors c).stratumCoefficient x a := by
  induction x using Quotient.inductionOn with
  | h G =>
    change (if G.1.codimension ≤ N then _ else 0) = if G.1.codimension ≤ N then _ else 0
    split
    · simp only [Factors.coefficient, Factors.colored, quotientFactors, quotientLeg,
        LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
        GiventalNovikovGraphAction.factors]
    · rfl

/-- The restriction of a multilinear form to its two ordered node slots with old states fixed. -/
def branchTensor {A X Y : Type*} [CommRing A] [AddCommMonoid X] [Module A X]
    [AddCommMonoid Y] [Module A Y] {S : Type}
    (m : MultilinearMap A (fun _ : Option (Option S) ↦ X) Y)
    (a : S → X) : X →ₗ[A] X →ₗ[A] Y := by
  classical
  have hl (l r x : X) : Function.update (nodeInputs a l r) none x = nodeInputs a x r := by
    funext i
    rcases i with _ | (_ | s) <;> simp [nodeInputs]
  have hr (l r x : X) :
      Function.update (nodeInputs a l r) (some none) x = nodeInputs a l x := by
    funext i
    rcases i with _ | (_ | s) <;> simp [nodeInputs]
  exact LinearMap.mk₂ A (fun l r ↦ m (nodeInputs a l r))
    (fun x y r ↦ by simpa only [hl] using m.map_update_add (nodeInputs a x r) none x y)
    (fun t x r ↦ by simpa only [hl] using m.map_update_smul (nodeInputs a x r) none t x)
    (fun l x y ↦ by simpa only [hr] using m.map_update_add (nodeInputs a l x) (some none) x y)
    (fun t l x ↦ by simpa only [hr] using m.map_update_smul (nodeInputs a l x) (some none) t x)

/-- The certified graph coefficient as a bilinear form in its two node states. -/
def nodeTensor (c : Certified D E N g h R T) (x : TautologicalStratum genus (Option (Option S)))
    (a : S → ι → NovikovSeries D K) :
    (ι → Coefficients D K E) →ₗ[Coefficients D K E]
      (ι → Coefficients D K E) →ₗ[Coefficients D K E] Coefficients D K E :=
  branchTensor ((quotientFactors c).stratumTensor (quotientLeg D E g h R) (fun _ _ _ ↦ rfl) x)
    (fun s j ↦ project D E (a s j))

/-- Evaluation on projected branch states gives the original Novikov graph coefficient. -/
theorem nodeTensor_project (c : Certified D E N g h R T)
    (x : TautologicalStratum genus (Option (Option S))) (a : S → ι → NovikovSeries D K)
    (l r : ι → NovikovSeries D K) :
    nodeTensor c x a (fun j ↦ project D E (l j)) (fun j ↦ project D E (r j)) =
      (factors c).stratumCoefficient x (nodeInputs a l r) := by
  change (quotientFactors c).stratumTensor _ _ x _ = _
  rw [Factors.stratumTensor_apply]
  convert stratumCoefficient_project c x (nodeInputs a l r) using 2
  funext i
  rcases i with _ | (_ | s) <;> rfl

end AxiomaticGW.GKM.GiventalNovikovNodeTensor
