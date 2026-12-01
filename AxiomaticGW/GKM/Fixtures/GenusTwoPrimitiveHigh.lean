/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalAncestors
public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticAllPowers

/-! # Four rational tails suffice for every high primitive genus-two descendant

At cotangent power at least five the positive-degree main ancestor vanishes by
dimension. The five possible zero-class ancestors reduce to four, since the
primary tangent Hodge term is proportional to the square of the top Hodge class.
The remaining two-point columns are computed from the actual primitive fan.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GenusTwoPrimitiveHigh
open EquivariantCoefficients EquivariantCalibrationReplay PrimitiveEllipticAllPowers
open BlowupQuantumIdempotents (Index Direction)
open SmallQuantumGeneratorComparison (generator)
open Matrix

variable (X : SurfaceTarget) (d : Direction X)

/-- At power m+5 the four residual ancestors have powers 4,3,2,1. -/
def value (m : ℕ) (j : Index X) : Coefficient :=
  ∑ k ∈ Finset.Ico m (m+4), GenusTwoClassicalAncestors.value X
    ((request X).restrictions *ᵥ column X d k j) (m+4-k)

/-- The four surviving contractions use just the explicitly listed fan walls. -/
theorem value_edges (m : ℕ) (j : Index X) :
    value X d m j = ∑ k ∈ Finset.Ico m (m+4),
      PrimitiveCalibrationPowers.localization X d 0 k
        (fun i ↦ (request X).euler i * GenusTwoClassicalAncestors.weight X i (m+4-k))
        ((request X).restrictions.col j) := by
  unfold value GenusTwoClassicalAncestors.value
  exact Finset.sum_congr rfl fun k _ ↦ contraction X d k j _

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {P : PsiClasses C}
    {Ω : GromovWittenTheory Coefficient (Index X → Coefficient) X.Curve X.effective C}
    {M : StableMapDescendants Ω} {U : UnstableDescendantConventions M I}
    {G : StableMapIntersection U} {T : StableMapStabilization G}

/-- The geometric identification uses zero-class Hodge degrees, the metric, and
virtual localization for four adjacent genus-zero columns in the original class.
The fifth column drops out before requiring its localization formula. -/
theorem geometric (K : RationalTailIntersection G T P) (m : ℕ) (j : Index X)
    (hmetric : ∀ i a, Ω.pairing.form (Pi.single i 1) a = ((tables X).metric *ᵥ a) i)
    (hloc : ∀ k ∈ Finset.Ico m (m + 4), ∀ i, U.invariant 0 (Fin 2) (generator X d)
      ![0, k] ![Pi.single i 1, Pi.single j 1] = toric X d k i j)
    (hzero : ∀ (s : Fin 5) a,
      Ω.ancestorInvariant P I 2 (Fin 1) (GenusTwoLocalizationClass.stable 1) 0
          (fun _ ↦ s.val) (fun _ ↦ a) =
        GenusTwoClassicalAncestors.value X ((request X).restrictions *ᵥ a) s.val) :
    M.invariant I 2 (Fin 1) (GenusTwoLocalizationClass.stable 1) (generator X d)
      (fun _ ↦ m+5) (fun _ ↦ Pi.single j 1) = value X d m j := by
  let h := GenusTwoLocalizationClass.stable 1
  have hdim : StableArity.dimension 2 (Fin 1) = 4 := by decide
  have hv := RationalTailIntersection.one_marking_ancestor_vanish Ω P I h
    (generator X d) (m+5) (Pi.single j 1) (by rw [hdim]; omega)
  rw [K.descendant_primitive_one_marking_bounded (PrimitiveElliptic.tail_splittings d) h,
    hv, zero_add, hdim]
  simp only [Nat.reduceAdd, Nat.add_sub_cancel]
  rw [show m+5 = (m+4)+1 by omega, Finset.sum_Ico_succ_top (by omega : m ≤ m+4)]
  have hz : m+4+1-1-(m+4) = 0 := by omega
  have hprim (a : Index X → Coefficient) :
      Ω.ancestorInvariant P I 2 (Fin 1) h 0 (fun _ ↦ 0) (fun _ ↦ a) = 0 :=
    (hzero 0 a).trans (GenusTwoClassicalAncestors.value_zero X _)
  rw [hz, hprim, add_zero, value]
  apply Finset.sum_congr rfl
  intro k hk
  have bounds := Finset.mem_Ico.mp hk
  let s : Fin 5 := ⟨m+4-k, by omega⟩
  have hs : m+4+1-1-k = s.val := by dsimp only [s]; omega
  rw [hs, hzero, calibration_of_localization X d U k j hmetric (hloc k hk)]

end AxiomaticGW.GKM.GenusTwoPrimitiveHigh
