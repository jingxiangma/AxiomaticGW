/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticCalibration
public import AxiomaticGW.GKM.Fixtures.OrdinarySmallQuantumGenerators
public import AxiomaticGW.GW.Descendants.PrimitiveOneMarking

/-! # Comparing the primitive elliptic graph with stable-map descendants

At one marking and one cotangent power the only positive tail exhausts the
primitive class. Its attaching state is the raised genus-zero primary two-point
column. Class-level geometric comparison is required for the two main curve
classes, together with the rational-tail intersection laws.
-/

@[expose] public section
namespace AxiomaticGW.GKM.PrimitiveElliptic
open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration Matrix
open BlowupQuantumIdempotents (Index Direction)
open SmallQuantumGeneratorComparison (generator)
open GenusOnePsi (stableArity)
noncomputable section

variable {X : SurfaceTarget} (d : Direction X)
variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (F : ForgetfulPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)

/-- After fixing the linear diagonal, the only primitive elliptic class on the
one-marked space is the degree-zero trace of the moving marking. -/
theorem calibrated_class (a : Index X → Coefficient)
    (hk : P.kappa F 1 (Fin 1) stableArity 1 = P.psi 1 (Fin 1) stableArity 0)
    (hp : P.psi 1 (Fin 1) stableArity 0 =
      (1 / 24 : Coefficient) • N.push 0 (Fin 1) stableArity 1) :
    classValue X d F N P 0 a = (∑ i, moving X d a i) • 1 := by
  rw [classValue_eq X d F N P 0 a hk hp, primary_eq]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_div, zero_smul, add_zero]

/-- The two original full admcycles rows determine the primitive graph in cohomology. -/
theorem class_of_admcycles (a : Index X → Coefficient)
    (A : ∀ g S, [Fintype S] → StrataRealization C g S) (S : SeparatingPushforward C I)
    (hbase : (A 1 (Fin 1)).LegPsiCompatible P stableArity)
    (hfund : (A 1 (Fin 1)).map (StrataModule.basis
      (TautologicalStratum.fundamental 1 (Fin 1) stableArity)) = 1)
    (hnew : (A 1 (Option (Fin 1))).LegPsiCompatible P stableArity.option)
    (hvol : (A 1 (Option (Fin 1))).map (StrataModule.basis
      (TautologicalStratum.fundamental 1 (Option (Fin 1)) stableArity.option)) = 1)
    (hk : (A 1 (Fin 1)).KappaForgetfulCompatible (A 1 (Option (Fin 1))) F stableArity 1)
    (hn : GenusOnePsi.loopExpression.Compatible A S N)
    (hrows : ∀ i, (A 1 (Fin 1)).map
      (RelationCertificate.interpret GenusOnePsi.columns (GenusOnePsi.rows i)) = 0) :
    classValue X d F N P 0 a = (∑ i, moving X d a i) • 1 := by
  obtain ⟨hk', hp⟩ := GenusOnePsi.realized_divisors A F S N P hbase hfund hnew hvol hk hn hrows
  apply calibrated_class d F N P a hk'
  change P.psi 1 (Fin 1) stableArity 0 = (algebraMap ℚ Coefficient (1 / 24)) •
    N.push 0 (Fin 1) stableArity 1 at hp
  simpa only [map_div₀, map_one, map_ofNat] using hp

/-- The cotangent ancestor integrates the TFT trace alone. -/
theorem ancestor_one (a : Index X → Coefficient)
    (hk : P.kappa F 1 (Fin 1) stableArity 1 = P.psi 1 (Fin 1) stableArity 0)
    (hp : P.psi 1 (Fin 1) stableArity 0 =
      (1 / 24 : Coefficient) • N.push 0 (Fin 1) stableArity 1)
    (vol : I.integrate 0 (Option (Option (Fin 1)))
      (StableArity.double_option_iff.mpr stableArity) 1 = 1) :
    I.integrate 1 (Fin 1) stableArity
      (classValue X d F N P 0 a * P.psi 1 (Fin 1) stableArity 0) =
        (∑ i, moving X d a i) / 24 := by
  rw [calibrated_class d F N P a hk hp, smul_mul_assoc, one_mul, hp, map_smul, map_smul,
    N.integrate_push, vol]
  simp only [smul_eq_mul, mul_one, div_eq_mul_inv, one_mul]

/-- Ancestor plus contracted tail, with both factors coming from the one-marked graph. -/
theorem graph_descendant (j : Index X)
    (hk : P.kappa F 1 (Fin 1) stableArity 1 = P.psi 1 (Fin 1) stableArity 0)
    (hp : P.psi 1 (Fin 1) stableArity 0 =
      (1 / 24 : Coefficient) • N.push 0 (Fin 1) stableArity 1)
    (vol : I.integrate 0 (Option (Option (Fin 1)))
      (StableArity.double_option_iff.mpr stableArity) 1 = 1) :
    I.integrate 1 (Fin 1) stableArity (classValue X d F N P 0 ((request X).restrictions.col j) *
        P.psi 1 (Fin 1) stableArity 0) +
      I.integrate 1 (Fin 1) stableArity
        (EllipticClassicalDiagonal.classValue X F N P (EllipticClassicalDiagonal.diagonal X)
          ((request X).restrictions *ᵥ (raised X 0 d).col j)) = descendant X d j := by
  rw [ancestor_one d F N P _ hk hp vol,
    (EllipticClassicalReplay.degrees_of_graph X F N P _ hk hp vol).1, descendant]

/-- A positive rational tail exhausts each of the six full curve generators. -/
theorem tail_splittings :
    X.effective.positiveTailSplittings (generator X d) = {(0, generator X d)} := by
  classical
  have hn : generator X d ≠ 0 := by
    intro h
    have hpos := energy_pos X d
    rw [energy_correct, h, map_zero] at hpos
    exact (Nat.lt_irrefl 0) hpos
  rw [EffectiveCurveMonoid.positiveTailSplittings, ← X.splittings_eq,
    OrdinarySmallQuantumGenerators.ordered_splittings]
  simp only [Finset.filter_insert, hn, ne_eq, not_false_eq_true, if_true,
    Finset.filter_singleton, not_true_eq_false, if_false, Finset.insert_empty]

variable {Ω : GromovWittenTheory Coefficient (Index X → Coefficient) X.Curve X.effective C}
    {M : StableMapDescendants Ω} {U : UnstableDescendantConventions M I}
    {G : StableMapIntersection U} {T : StableMapStabilization G}

/-- Primitive virtual cotangent comparison has a single two-marked tail, at any of the
six generators, including those of energy two and three. -/
theorem descendant_to_ancestor (K : RationalTailIntersection G T P) (a : Index X → Coefficient) :
    M.invariant I 1 (Fin 1) stableArity (generator X d) 1 (fun _ ↦ a) =
      Ω.ancestorInvariant P I 1 (Fin 1) stableArity (generator X d) 1 (fun _ ↦ a) +
      Ω.ancestorInvariant P I 1 (Fin 1) stableArity 0 0
        (fun _ ↦ U.calibrationCoefficient 1 (generator X d) a) := by
  have h := K.descendant_primitive_one_marking (tail_splittings d) stableArity 1 a
  simpa only [Finset.sum_range_one, Nat.sub_self, Nat.zero_sub, Nat.zero_add, Pi.zero_def,
    Pi.one_def] using h

/-- A geometric application uses the two actual one-marked class identifications
and the primary two-point source column. No value of the requested descendant
or descendant-to-ancestor equation is taken as an input. -/
theorem geometric_descendant (K : RationalTailIntersection G T P) (j : Index X)
    (hk : P.kappa F 1 (Fin 1) stableArity 1 = P.psi 1 (Fin 1) stableArity 0)
    (hp : P.psi 1 (Fin 1) stableArity 0 =
      (1 / 24 : Coefficient) • N.push 0 (Fin 1) stableArity 1)
    (vol : I.integrate 0 (Option (Option (Fin 1)))
      (StableArity.double_option_iff.mpr stableArity) 1 = 1)
    (hmetric : ∀ i a, Ω.pairing.form (Pi.single i 1) a = ((tables X).metric *ᵥ a) i)
    (htwo : ∀ i, U.invariant 0 (Fin 2) (generator X d) ![0, 0]
      ![Pi.single i 1, Pi.single j 1] = paired X 0 d i j)
    (hprimitive : Ω.omega 1 (Fin 1) stableArity (generator X d) (fun _ ↦ Pi.single j 1) =
      classValue X d F N P 0 ((request X).restrictions.col j))
    (hclassical : ∀ a, Ω.omega 1 (Fin 1) stableArity 0 (fun _ ↦ a) =
      EllipticClassicalDiagonal.classValue X F N P (EllipticClassicalDiagonal.diagonal X)
        ((request X).restrictions *ᵥ a)) :
    M.invariant I 1 (Fin 1) stableArity (generator X d) 1 (fun _ ↦ Pi.single j 1) =
      descendant X d j := by
  have hr : U.calibrationCoefficient 1 (generator X d) (Pi.single j 1) = (raised X 0 d).col j := by
    apply Ω.pairing.toDual.injective
    apply (Pi.basisFun Coefficient (Index X)).ext
    intro i
    rw [Pi.basisFun_apply, Ω.pairing.toDual_apply, Ω.pairing.toDual_apply,
      Ω.pairing.isSymm.eq _ (Pi.single i 1), Ω.pairing.isSymm.eq _ (Pi.single i 1),
      U.calibrationCoefficient_pairing, htwo, hmetric]
    exact (congrFun (congrFun (lower_raised X 0 d) i) j).symm
  rw [descendant_to_ancestor d P K, hr, Ω.ancestorInvariant_apply, Ω.ancestorInvariant_apply,
    hprimitive, hclassical, Pi.zero_def (ι := Fin 1) (M := fun _ ↦ ℕ),
    PsiClasses.monomial_zero, mul_one]
  have hm : P.monomial 1 (Fin 1) stableArity 1 = P.psi 1 (Fin 1) stableArity 0 := by
    simp only [PsiClasses.monomial, Fin.prod_univ_one, Pi.one_apply, pow_one]
  rw [hm, graph_descendant d F N P j hk hp vol]

end
end AxiomaticGW.GKM.PrimitiveElliptic
