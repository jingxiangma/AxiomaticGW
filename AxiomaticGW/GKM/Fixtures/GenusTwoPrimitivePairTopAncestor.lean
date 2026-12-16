/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoPrimitiveTruncation
public import AxiomaticGW.GKM.Fixtures.GenusTwoQuarticNormalization
public import AxiomaticGW.GW.Descendants.PrimitiveMarkings
-- DVV sorts the labelled powers by insertion sort during kernel reduction.
import all Mathlib.Data.List.Sort

/-! # Top cotangent ancestors with two marked points in primitive curve degree

On the two-marked genus-two space the two cotangent powers exhaust the dimension
when their sum is five. The scalar part of the curve-resolved CohFT then supplies
the entire ancestor class pairing. DVV determines the three symmetric moments.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GenusTwoPrimitivePairTopAncestor
open PointTarget.DVVCalculation GenusTwoLocalizationClass EquivariantCoefficients
open GenusTwoPrimitiveQuartic EquivariantCalibrationReplay FirstOrderFixedPoints
open SmallQuantumGeneratorComparison (generator)
open BlowupQuantumIdempotents (Index Direction)
open Matrix

/-- The six ordered distributions of the top cotangent degree. -/
def powers (r : Fin 6) : Fin 2 → ℕ := ![r.val, 5 - r.val]

/-- The rational point-target integral for this ordered distribution. -/
def moment (r : Fin 6) : ℚ := ![1 / 1152, 1 / 384, 29 / 5760, 29 / 5760, 1 / 384, 1 / 1152] r

private def sorted (r : Fin 6) : List ℕ :=
  [max r.val (5 - r.val), min r.val (5 - r.val)]

private theorem dimension (r : Fin 6) : ∑ i, powers r i = StableArity.dimension 2 (Fin 2) := by
  revert r
  decide +kernel

set_option maxRecDepth 65536 in
private theorem rows (r : Fin 6) : RationalTerms.collect (expand 4 2 (sorted r)) =
    RationalTerms.term (moment r) 0 := by
  fin_cases r <;> decide +kernel

/-- Under the rational point-target DVV recursion each top integral follows from the
three-point volume and the elliptic one-point normalization. -/
theorem rational_integral {CQ : StableCurveCohomology ℚ} (P : PsiClasses CQ)
    (I : StableCurveIntegration CQ) (dvv : PointTarget.DVVRecursion P I)
    (vol : I.integrate 0 (Option Bool) PsiBoundaryExpansion.tailStable 1 = 1)
    (one : I.integrate 1 (Fin 1) PointTarget.genusOne_one_stable
      (P.psi 1 _ PointTarget.genusOne_one_stable 0) = 1 / 24) (r : Fin 6) :
    I.integrate 2 (Fin 2) (stable 2) (P.monomial 2 _ (stable 2) (powers r)) = moment r := by
  have zero := initial_zero P I (by decide : Fintype.card (Option Bool) = 3)
    PsiBoundaryExpansion.tailStable vol
  have h := expand_value P I dvv zero (initial_one P I one) 4 2 (sorted r)
  have hp := (by decide +kernel : ∀ i : Fin 6,
    Finset.univ.val.map (powers i) = (sorted i : Multiset ℕ)) r
  rw [← RationalTerms.eval_collect, rows, RationalTerms.eval_term, Multiset.map_zero,
    Multiset.prod_zero, Algebra.algebraMap_self_apply, mul_one,
    value_of_powers P I 2 (powers r) hp, PointTarget.intersectionNumber_of_stable P I _ _
      (stable 2)] at h
  exact h.symm

variable {CQ : StableCurveCohomology ℚ} (PQ : PsiClasses CQ)
    (IQ : StableCurveIntegration CQ) (dvv : PointTarget.DVVRecursion PQ IQ)
    (vol : IQ.integrate 0 (Option Bool) PsiBoundaryExpansion.tailStable 1 = 1)
    (one : IQ.integrate 1 (Fin 1) PointTarget.genusOne_one_stable
      (PQ.psi 1 _ PointTarget.genusOne_one_stable 0) = 1 / 24)
    (X : SurfaceTarget) {C : StableCurveCohomology Coefficient} (P : PsiClasses C)
    (I : StableCurveIntegration C)
    (Ω : GromovWittenTheory Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (Z : ConnectedDegreeZero C) (H : MatchesCurveResolved X Ω Z)
    (f : CQ.H 2 (Fin 2) →+* C.H 2 (Fin 2))
    (hpsi : ∀ i, f (PQ.psi 2 _ (stable 2) i) = P.psi 2 _ (stable 2) i)
    (htrace : ∀ v, I.integrate 2 _ (stable 2) (f v) =
      (IQ.integrate 2 _ (stable 2) v : Coefficient))

include dvv vol one H hpsi htrace in
/-- The geometric ancestor in each primitive curve class and at arbitrary toric insertions.
The map on rational curve classes preserves the two cotangent lines and integration. -/
theorem ancestor (d : Direction X) (a : Fin 2 → Index X → Coefficient) (r : Fin 6) :
    Ω.ancestorInvariant P I 2 _ (stable 2) (generator X d) (powers r) a =
      ((model X).omega 2 _ (stable 2)
        (fun s ↦ flat ((request X).restrictions *ᵥ a s))).snd d * (moment r : Coefficient) := by
  have hm : f (PQ.monomial 2 _ (stable 2) (powers r)) = P.monomial 2 _ (stable 2) (powers r) := by
    simp only [PsiClasses.monomial, map_prod, map_pow, hpsi]
  have hs := model_extracts_primitive X Ω Z H 2 (Fin 2) (stable 2) d a
  rw [scalar_of_native X _ _ (model_matches X)] at hs
  rw [Ω.ancestorInvariant_apply, I.integrate_mul_top_monomial Z _ P _ _ (dimension r), hs,
    ← hm, htrace, rational_integral PQ IQ dvv vol one]

open PrimitiveEllipticAllPowers (toric column calibration_of_localization)

include dvv vol one H hpsi htrace in
/-- The two-marked stable-map descendant uses the top ancestor and five degree-zero
tail terms. Each term retains the other marking and its power. -/
theorem descendant {M : StableMapDescendants Ω} {U : UnstableDescendantConventions M I}
    {G : StableMapIntersection U} {T : StableMapStabilization G}
    (K : RationalTailIntersection G T P) (d : Direction X) (j : Fin 2 → Index X) (r : Fin 6)
    (hloc : ∀ s k, k < powers r s → ∀ i, U.invariant 0 (Fin 2) (generator X d)
      ![0, k] ![Pi.single i 1, Pi.single (j s) 1] = toric X d k i (j s)) :
    M.invariant I 2 (Fin 2) (stable 2) (generator X d) (powers r) (fun s ↦ Pi.single (j s) 1) =
      ((model X).omega 2 _ (stable 2)
        (fun s ↦ flat ((request X).restrictions.col (j s)))).snd d * (moment r : Coefficient) +
      ∑ s, ∑ k ∈ Finset.range (powers r s), Ω.ancestorInvariant P I 2 (Fin 2) (stable 2) 0
        (Function.update (powers r) s (powers r s - (k + 1)))
        (Function.update (fun t ↦ Pi.single (j t) 1) s (column X d k (j s))) := by
  rw [K.descendant_primitive_markings (PrimitiveElliptic.tail_splittings d) (stable 2)]
  rw [ancestor PQ IQ dvv vol one X P I Ω Z H f hpsi htrace]
  simp only [Matrix.mulVec_single_one]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro k hk
  rw [calibration_of_localization X d U k (j s) (H.pair_apply X Ω Z)
    (hloc s k (Finset.mem_range.mp hk))]

end AxiomaticGW.GKM.GenusTwoPrimitivePairTopAncestor
