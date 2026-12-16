/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.EllipticPairIteration
public import AxiomaticGW.GKM.Fixtures.EllipticPairRecursion
public import AxiomaticGW.GW.Descendants.PrimitiveMarkings

/-! # Descendant–ancestor comparison for a two-marked elliptic cover

The class identity uses the stabilized primary fan, the classical Hodge
theory and the exact raised two-point columns. The stable-map interpretation
separately states the geometric comparisons for those three inputs.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairHodge

open EquivariantCoefficients EllipticPairStabilization EllipticPairVolumes
open EquivariantCalibrationReplay (request)
open BlowupQuantumIdempotents (Index Direction)
open HodgeCohFT (HodgeChernPolynomial)
open PrimitiveEllipticAllPowers (column)
open Matrix

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I)
    (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)
    (H : HodgeChernPolynomial C) (L : Geometry U F N P)
    (d : Direction X) (j l : Index X) (a b : ℕ)

open SmallQuantumGeneratorComparison (generator)
open PrimitiveEllipticAllPowers (toric calibration_of_localization)
open EquivariantCalibrationReplay (tables)
open EllipticPairIteration (calibrated iterate)

include L in
/-- The full two-labelled fan equals the sum of the primitive ancestor
and the two possible single-tail contributions at all powers. -/
theorem descendant :
    classValue X U F P H d j l a b =
      calibrated P (classValue X U F P H d j l 0 0)
        (firstTail X H d j l) (secondTail X H d j l) a b :=
  iterate P (classValue X U F P H d j l) _ _ (step_first X U F N P H L d j l)
    (step_second X U F N P H L d j l 0) a b

variable {Ω : GromovWittenTheory Coefficient (Index X → Coefficient) X.Curve X.effective C}
    {M : StableMapDescendants Ω} {V : UnstableDescendantConventions M I}
    {G : StableMapIntersection V} {T : StableMapStabilization G}

private theorem replace_left {α : Type} (u v x : α) :
    Function.update (![u, v] : Fin 2 → α) 0 x = ![x, v] := by
  funext i
  fin_cases i <;> rfl

private theorem replace_right {α : Type} (u v x : α) :
    Function.update (![u, v] : Fin 2 → α) 1 x = ![u, x] := by
  funext i
  fin_cases i <;> rfl

include L in
/-- Stable-map interpretation. The localization hypotheses concern the
primary class and only those genus-zero columns consumed by the two powers.
The ordinary or equivariant descendant number is never an input. -/
theorem geometric (K : RationalTailIntersection G T P)
    (hprimary : Ω.omega 1 (Fin 2) stable (generator X d) ![Pi.single j 1, Pi.single l 1] =
      classValue X U F P H d j l 0 0)
    (hzero : ∀ u v, Ω.omega 1 (Fin 2) stable 0 ![u, v] =
      (SurfaceHodgeCohFT.theory X H).omega 1 (Fin 2) stable
        ![(request X).restrictions *ᵥ u, (request X).restrictions *ᵥ v])
    (hmetric : ∀ i u, Ω.pairing.form (Pi.single i 1) u = ((tables X).metric *ᵥ u) i)
    (hleft : ∀ k < a, ∀ i, V.invariant 0 (Fin 2) (generator X d) ![0, k]
      ![Pi.single i 1, Pi.single j 1] = toric X d k i j)
    (hright : ∀ k < b, ∀ i, V.invariant 0 (Fin 2) (generator X d) ![0, k]
      ![Pi.single i 1, Pi.single l 1] = toric X d k i l) :
    M.invariant I 1 (Fin 2) stable (generator X d) ![a, b] ![Pi.single j 1, Pi.single l 1] =
      I.integrate 1 (Fin 2) stable (classValue X U F P H d j l a b) := by
  rw [descendant X U F N P H L d j l a b,
    K.descendant_primitive_markings (PrimitiveElliptic.tail_splittings d),
    Fin.sum_univ_two, ← add_assoc, Ω.ancestorInvariant_apply, hprimary,
    calibrated, map_add, map_add, map_sum, map_sum]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, replace_left, replace_right]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [Ω.ancestorInvariant_apply, hzero, calibration_of_localization X d V k j hmetric
      (hleft k (Finset.mem_range.mp hk)), mulVec_single_one, add_comm k, ← Nat.sub_sub]
    rfl
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Ω.ancestorInvariant_apply, hzero, calibration_of_localization X d V k l hmetric
      (hright k (Finset.mem_range.mp hk)), mulVec_single_one, add_comm k, ← Nat.sub_sub]
    rfl

end AxiomaticGW.GKM.EllipticPairHodge
