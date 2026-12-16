/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoPrimitivePairWalls
public import AxiomaticGW.GKM.Fixtures.GenusTwoPrimitivePairTopAncestor
public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalPairGeometry

/-! # Stable-map meaning of the primitive two-marked genus-two calculation

The positive ancestor is recovered from the primitive metric and cubic tensors.
Every degree-zero correction uses the same constant-map class, with the unaltered
marking and the calibrated state evaluated at the same fixed point.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GenusTwoPrimitivePair
open GenusTwoPrimitiveQuartic GenusTwoLocalizationClass GenusTwoClassicalPairGeometry
open EquivariantCoefficients EquivariantCalibrationReplay FirstOrderFixedPoints Matrix
open BlowupQuantumIdempotents (Index Direction)
open SmallQuantumGeneratorComparison (generator)
open PrimitiveEllipticAllPowers (toric column)
open GenusTwoPrimitivePairTopAncestor (powers moment)

variable (X : SurfaceTarget)

private theorem moment_eq (r : Fin 6) :
    moment r = GenusTwoPairHodgeMoments.coefficient r.val (5 - r.val) := by
  revert r
  decide +kernel

/-- Differentiation in the primitive Novikov direction accounts for the variation of
each marking and of the inverse projector norm. -/
theorem model_topological (d : Direction X) (A : Fin 2 → Index X → Coefficient) :
    ((model X).omega 2 _ (stable 2) (fun s ↦ flat (A s))).snd d =
      topological X d (A 0) (A 1) := by
  rw [model, FirstOrderTFT.omega]
  simp only [Fin.prod_univ_two, pow_two, ← mul_assoc,
    norm_mul_inverseNorm _ _ _ (euler_ne X), one_mul, TrivSqZeroExt.snd_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hflat (s : Fin 2) : constPart (flat (D := Direction X) (A s)) = A s := rfl
  simp only [inverseNorm, spectrum, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul,
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk,
    Pi.add_apply, Pi.zero_apply, zero_add, op_smul_eq_smul, Pi.smul_apply, smul_eq_mul,
    PrimitiveElliptic.moving, hflat, flat]
  ring

variable {CQ : StableCurveCohomology ℚ} {PQ : PsiClasses CQ} {IQ : StableCurveIntegration CQ}
    {D : HodgeClasses CQ} {C : StableCurveCohomology Coefficient} {P : PsiClasses C}
    {I : StableCurveIntegration C}
    (Ω : GromovWittenTheory Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (B : MarkedBaseChange PQ IQ P I 2) (R : CurveGeometry PQ IQ D)
    (hclass : RealizesClass X B Ω D)

include R hclass in
/-- All degree-zero two-marked ancestors equal the finite tangent-weight contraction. -/
theorem classical_ancestor (a : Fin 2 → Index X → Coefficient) (p : Fin 2 → ℕ) :
    Ω.ancestorInvariant P I 2 (Fin 2) (stable 2) 0 p a = classicalValue X (p 0) (p 1)
      ((request X).restrictions *ᵥ a 0) ((request X).restrictions *ᵥ a 1) := by
  rw [GenusTwoClassicalPairGeometry.ancestor X B Ω R hclass]
  simp only [GenusTwoPairHodgeMoments.reduced_eq_weight, classicalValue, weight]

variable {M : StableMapDescendants Ω} {U : UnstableDescendantConventions M I}
    {G : StableMapIntersection U} {T : StableMapStabilization G}

include R hclass in
/-- For each generator and ordered pair of basis states the numerical two-marked
formula computes the actual descendant under the geometric class and localization inputs. -/
theorem geometric (Z : ConnectedDegreeZero C) (H : MatchesCurveResolved X Ω Z)
    (K : RationalTailIntersection G T P) (d : Direction X) (a b : Index X) (r : Fin 6)
    (hloc : ∀ s k, k < powers r s → ∀ i, U.invariant 0 (Fin 2) (generator X d)
      ![0, k] ![Pi.single i 1, Pi.single (![a, b] s) 1] = toric X d k i (![a, b] s)) :
    M.invariant I 2 (Fin 2) (stable 2) (generator X d) (powers r)
      (fun s ↦ Pi.single (![a, b] s) 1) = value X d a b r := by
  have hell := GenusTwoHodgeGeometricVertex.elliptic_integral PQ R.elliptic R.volume
  rw [GenusTwoPrimitivePairTopAncestor.descendant PQ IQ R.dvv R.volume hell X P I Ω Z H
    B.rational B.psi B.trace K d ![a, b] r hloc, model_topological]
  simp only [Fin.sum_univ_two, classical_ancestor X Ω B R hclass, value, powers, moment_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.mulVec_single_one]

end AxiomaticGW.GKM.GenusTwoPrimitivePair
