/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoPrimitiveHigh
public import AxiomaticGW.GW.Descendants.TopCotangent

/-! # The primitive one-marked genus-two descendant at power four

The main ancestor meets the top cotangent class. Its scalar coefficient contains
the variation of the inverse projector norm as well as the marking. The rational
tail has three nonzero classical moments, of powers three, two, and one. -/

@[expose] public noncomputable section

namespace AxiomaticGW.GKM.GenusTwoPrimitiveQuartic
open EquivariantCoefficients EquivariantCalibrationReplay PrimitiveEllipticAllPowers
open BlowupQuantumIdempotents (Index Direction)
open SmallQuantumGeneratorComparison (generator)
open Matrix

variable (X : SurfaceTarget) (d : Direction X)

/-- Primitive coefficient of the genus-two topological one-marked correlator. -/
def topological (a : Index X → Coefficient) : Coefficient :=
  ∑ i, ((request X).euler i * PrimitiveElliptic.moving X d a i +
    2 * (request X).euler i * PrimitiveElliptic.moving X d (Pi.single i 1) i * a i)

/-- The positive ancestor and three successive genus-zero rational-tail columns. -/
def value (j : Index X) : Coefficient :=
  topological X d ((request X).restrictions.col j) / 1152 +
    ∑ k ∈ Finset.range 3, GenusTwoClassicalAncestors.value X
      ((request X).restrictions *ᵥ column X d k j) (3-k)

theorem value_edges (j : Index X) :
    value X d j = topological X d ((request X).restrictions.col j) / 1152 +
      ∑ k ∈ Finset.range 3, PrimitiveCalibrationPowers.localization X d 0 k
        (fun i ↦ (request X).euler i * GenusTwoClassicalAncestors.weight X i (3-k))
        ((request X).restrictions.col j) := by
  unfold value GenusTwoClassicalAncestors.value
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ contraction X d k j _

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {P : PsiClasses C}
    {Ω : GromovWittenTheory Coefficient (Index X → Coefficient) X.Curve X.effective C}
    {M : StableMapDescendants Ω} {U : UnstableDescendantConventions M I}
    {G : StableMapIntersection U} {T : StableMapStabilization G}

/-- The main ancestor uses only the scalar projection of the positive class.
The lower rational-tail moments are determined by the degree-zero comparison. -/
theorem geometric (K : RationalTailIntersection G T P) (Z : ConnectedDegreeZero C) (j : Index X)
    (hscalar : Z.scalar 2 (Fin 1) (GenusTwoLocalizationClass.stable 1)
        (Ω.omega 2 (Fin 1) (GenusTwoLocalizationClass.stable 1) (generator X d)
          (fun _ ↦ Pi.single j 1)) = topological X d ((request X).restrictions.col j))
    (hpsi : I.integrate 2 (Fin 1) (GenusTwoLocalizationClass.stable 1)
        (P.monomial 2 (Fin 1) (GenusTwoLocalizationClass.stable 1) (fun _ ↦ 4)) = 1 / 1152)
    (hmetric : ∀ i a, Ω.pairing.form (Pi.single i 1) a = ((tables X).metric *ᵥ a) i)
    (hloc : ∀ k ∈ Finset.range 3, ∀ i, U.invariant 0 (Fin 2) (generator X d)
      ![0, k] ![Pi.single i 1, Pi.single j 1] = toric X d k i j)
    (hzero : ∀ (s : Fin 4) a,
      Ω.ancestorInvariant P I 2 (Fin 1) (GenusTwoLocalizationClass.stable 1) 0
          (fun _ ↦ s.val) (fun _ ↦ a) =
        GenusTwoClassicalAncestors.value X ((request X).restrictions *ᵥ a) s.val) :
    M.invariant I 2 (Fin 1) (GenusTwoLocalizationClass.stable 1) (generator X d)
      (fun _ ↦ 4) (fun _ ↦ Pi.single j 1) = value X d j := by
  let h := GenusTwoLocalizationClass.stable 1
  have hm : Ω.ancestorInvariant P I 2 (Fin 1) h (generator X d)
      (fun _ ↦ 4) (fun _ ↦ Pi.single j 1) =
        topological X d ((request X).restrictions.col j) / 1152 := by
    rw [Ω.ancestorInvariant_apply, I.integrate_mul_top_monomial Z h P _ _ (by decide +kernel),
      hscalar, hpsi, one_div, div_eq_mul_inv]
  rw [K.descendant_primitive_one_marking (PrimitiveElliptic.tail_splittings d) h 4, hm, value,
    Finset.sum_range_succ]
  have hz (a : Index X → Coefficient) : Ω.ancestorInvariant P I 2 (Fin 1) h 0
      (fun _ ↦ 0) (fun _ ↦ a) = 0 := (hzero 0 a).trans (GenusTwoClassicalAncestors.value_zero X _)
  simp only [Nat.reduceSub, hz, add_zero, add_right_inj]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  let s : Fin 4 := ⟨3-k, by omega⟩
  exact (hzero s _).trans (by rw [calibration_of_localization X d U k j hmetric (hloc k hk)])

end AxiomaticGW.GKM.GenusTwoPrimitiveQuartic
